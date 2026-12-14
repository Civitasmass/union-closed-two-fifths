/-
Copyright (c) 2026 Jing Qian. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import C6V4.LowEntropy
public import C6V4.Amplify
public import C6V4.CertCover

/-!
# Main Theorem Assembly (`C6V4.Main`)

Combines:
1. `low_entropy_site_bound_v4` on `e_site μ i ∈ [0, 10^-10]`,
2. `all_bands_v4_sound` across all 64 bands covering `[10^-10, 0.674]`,
3. `e_site_le_upper` (`e_site μ i ≤ binEnt s_v4 ≤ 0.674`),
4. `two_stage_sum_S_le` (global two-stage word accounting), and
5. `union_closed_of_word_ineq` (tensor-power amplification)

to prove `union_closed_two_fifths_exact` (`C_6 ≥ 3556098190011 / 8890000000000`)
and `union_closed_two_fifths` (`C_6 ≥ 2 / 5`).
-/

@[expose] public section

open scoped BigOperators

namespace C6V4

/-- Site entropy upper bound from coordinate omission probability `m_i ≥ s_v4 > 1/2`. -/
lemma e_site_le_upper {n : ℕ} (μ : FinDist (Word n)) (i : Fin n)
    (hm : s_v4 ≤ (μ.map (fun w => w i)).p false) :
    e_site μ i ≤ (674000000000 : ℝ) / (TICKS_V4 : ℝ) := by
  have h1 : e_site μ i ≤ μ.H (fun w => w i) :=
    FinDist.Hcond_le_H μ (fun w => w i) (FinDist.prefMask i.val)
  have h2 : μ.H (fun w => w i) = binEnt ((μ.map (fun w => w i)).p false) :=
    FinDist.ent_bool (μ.map (fun w => w i))
  have hs_mem : s_v4 ∈ Set.Icc (1 / 2 : ℝ) 1 := by
    constructor <;> norm_num [s_v4]
  have hm_mem : (μ.map (fun w => w i)).p false ∈ Set.Icc (1 / 2 : ℝ) 1 := by
    refine ⟨le_trans (by norm_num [s_v4]) hm, (μ.map (fun w => w i)).le_one false⟩
  have h3 : binEnt ((μ.map (fun w => w i)).p false) ≤ binEnt s_v4 :=
    binEnt_antitoneOn_half hs_mem hm_mem hm
  have h4 : (674 : ℝ) / 1000 = (674000000000 : ℝ) / (TICKS_V4 : ℝ) := by
    norm_num [TICKS_V4]
  linarith [binEnt_s_v4_le]

/-- Universal site-level entropy score lower bound for all `i : Fin n`. -/
theorem site_bound_v4 {n : ℕ} (μ : FinDist (Word n)) (i : Fin n)
    (hm : s_v4 ≤ (μ.map (fun w => w i)).p false) :
    delta_v4 * e_site μ i ≤ S_site_v4 μ i := by
  by_cases hlow : e_site μ i ≤ (1 : ℝ) / 10000000000
  · exact low_entropy_site_bound_v4 μ i hm hlow
  · have hlo : (100 : ℝ) / (TICKS_V4 : ℝ) ≤ e_site μ i := by
      have heq : (100 : ℝ) / (TICKS_V4 : ℝ) = (1 : ℝ) / 10000000000 := by
        norm_num [TICKS_V4]
      rw [heq]
      exact le_of_not_ge hlow
    have hhi : e_site μ i ≤ (674000000000 : ℝ) / (TICKS_V4 : ℝ) :=
      e_site_le_upper μ i hm
    exact all_bands_v4_sound μ i hm hlo hhi

/-- Global two-stage word entropy inequality for every binary word law with omission `≥ s_v4`. -/
theorem word_entropy_bound_v4 (n : ℕ) (μ : FinDist (Word n))
    (hm : ∀ i : Fin n, s_v4 ≤ (μ.map (fun w => w i)).p false) :
    (1 + b_v4 + delta_v4) * μ.ent ≤
      (1 - alpha_v4) * (stage1Dist μ).H (crossUnion 0) +
      alpha_v4 * (stage2Dist μ).H (crossUnion 0) +
      b_v4 * (pairUnion (μ.prod μ)).ent := by
  have hsum : ∑ i : Fin n, delta_v4 * e_site μ i ≤ ∑ i : Fin n, S_site_v4 μ i :=
    Finset.sum_le_sum fun i _ => site_bound_v4 μ i (hm i)
  rw [← Finset.mul_sum, sum_e_site μ] at hsum
  linarith [two_stage_sum_S_le μ]

/-- **Theorem 1.1 (Exact Union-Closed Sets Lower Bound).** -/
theorem union_closed_two_fifths_exact
    {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (hclosed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hne : ∃ A ∈ F, A.Nonempty) :
    ∃ x : α, (3556098190011 : ℝ) / 8890000000000 * (F.card : ℝ) ≤
      ((F.filter (fun A => x ∈ A)).card : ℝ) :=
  union_closed_of_word_ineq word_entropy_bound_v4 F hclosed hne

/-- **Corollary (`C_6 ≥ 2/5`).** -/
theorem union_closed_two_fifths
    {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (hclosed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hne : ∃ A ∈ F, A.Nonempty) :
    ∃ x : α, (2 : ℝ) / 5 * (F.card : ℝ) ≤ ((F.filter (fun A => x ∈ A)).card : ℝ) := by
  rcases union_closed_two_fifths_exact F hclosed hne with ⟨x, hx⟩
  refine ⟨x, ?_⟩
  have hF : (0 : ℝ) ≤ (F.card : ℝ) := Nat.cast_nonneg F.card
  have hlt : (2 : ℝ) / 5 ≤ (3556098190011 : ℝ) / 8890000000000 := by norm_num
  exact le_trans (mul_le_mul_of_nonneg_right hlt hF) hx

end C6V4
