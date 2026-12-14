/-
Copyright (c) 2026 Jing Qian. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import C6V4.TwoStage

/-!
# Tensor-Power Amplification to Union-Closed Families (`C6V4.Amplify`)

Deduces the union-closed frequency bound `C_6 ≥ 3556098190011 / 8890000000000 > 2/5`
from the global word entropy inequality
`(1 + b_v4 + delta_v4) H(X) ≤ (1 - alpha_v4) H(U) + alpha_v4 H(V) + b_v4 H(Z)`
via `N`-fold product families `S^N ∪ {0}` with an empty-set mixing coin `a`.
-/

@[expose] public section

open scoped BigOperators

namespace C6V4

/-- Exact frequency threshold `C_* = (1 - s_v4) (1 + b_v4 + delta_v4) / (1 + b_v4)`. -/
noncomputable def C_star_v4 : ℝ := (3556098190011 : ℝ) / 8890000000000

lemma C_star_v4_eq :
    C_star_v4 = (1 - s_v4) * (1 + b_v4 + delta_v4) / (1 + b_v4) := by
  norm_num [C_star_v4, s_v4, b_v4, delta_v4]

lemma two_fifths_lt_C_star_v4 : (2 : ℝ) / 5 < C_star_v4 := by
  norm_num [C_star_v4]

/-- Support preservation under `pairUnion (μ.prod μ)`: if `μ` is supported on a `bitOr`-closed set `T`,
then `pairUnion (μ.prod μ)` is supported on `T`. -/
lemma pairUnion_supp_of_closed {n : ℕ} (μ : FinDist (Word n)) (T : Finset (Word n))
    (hT_closed : ∀ u ∈ T, ∀ v ∈ T, bitOr u v ∈ T)
    (hμ_supp : ∀ w, w ∉ T → μ.p w = 0) :
    ∀ w, w ∉ T → (pairUnion (μ.prod μ)).p w = 0 := by
  intro w hw
  change (∑ p : Word n × Word n, if bitOr p.1 p.2 = w then (μ.prod μ).p p else 0) = 0
  refine Finset.sum_eq_zero fun p _ => ?_
  split_ifs with heq
  · by_cases h1 : p.1 ∈ T
    · by_cases h2 : p.2 ∈ T
      · exact absurd (heq ▸ hT_closed p.1 h1 p.2 h2) hw
      · simp [FinDist.prod, hμ_supp p.2 h2]
    · simp [FinDist.prod, hμ_supp p.1 h1]
  · rfl

/-- Support preservation under `pairResamp`: if `R` is supported on `T × T`,
then `pairResamp R` is supported on `T × T × T × T`. -/
lemma pairResamp_supp_of_pair {n : ℕ} (R : FinDist (Word n × Word n)) (T : Finset (Word n))
    (hR : ∀ p : Word n × Word n, (p.1 ∉ T ∨ p.2 ∉ T) → R.p p = 0) :
    ∀ ω : Quad n, (ω.1 ∉ T ∨ ω.2.1 ∉ T ∨ ω.2.2.1 ∉ T ∨ ω.2.2.2 ∉ T) → (pairResamp R).p ω = 0 := by
  intro ω hω
  change (let z := bitOr ω.1 ω.2.1; if z = bitOr ω.2.2.1 ω.2.2.2 ∧ 0 < (pairUnion R).p z then
    R.p (ω.1, ω.2.1) * R.p (ω.2.2.1, ω.2.2.2) / (pairUnion R).p z else 0) = 0
  dsimp only
  split_ifs with h1
  · rcases hω with h | h | h | h
    · rw [hR (ω.1, ω.2.1) (Or.inl h)]; simp
    · rw [hR (ω.1, ω.2.1) (Or.inr h)]; simp
    · rw [hR (ω.2.2.1, ω.2.2.2) (Or.inl h)]; simp
    · rw [hR (ω.2.2.1, ω.2.2.2) (Or.inr h)]; simp
  · rfl

/-- Support preservation of `crossUnion 0` under `pairResamp R`. -/
lemma pairResamp_crossUnion_supp {n : ℕ} (R : FinDist (Word n × Word n)) (T : Finset (Word n))
    (hT_closed : ∀ u ∈ T, ∀ v ∈ T, bitOr u v ∈ T)
    (hR : ∀ p : Word n × Word n, (p.1 ∉ T ∨ p.2 ∉ T) → R.p p = 0) :
    ∀ w, w ∉ T → ((pairResamp R).map (crossUnion 0)).p w = 0 := by
  intro w hw
  change (∑ ω : Quad n, if bitOr ω.1 ω.2.2.1 = w then (pairResamp R).p ω else 0) = 0
  refine Finset.sum_eq_zero fun ω _ => ?_
  split_ifs with heq
  · by_cases h1 : ω.1 ∈ T
    · by_cases h3 : ω.2.2.1 ∈ T
      · exact absurd (heq ▸ hT_closed ω.1 h1 ω.2.2.1 h3) hw
      · exact pairResamp_supp_of_pair R T hR ω (Or.inr (Or.inr (Or.inl h3)))
    · exact pairResamp_supp_of_pair R T hR ω (Or.inl h1)
  · rfl

/-- Support preservation of `selectedPair μ`. -/
lemma selectedPair_supp {n : ℕ} (μ : FinDist (Word n)) (T : Finset (Word n))
    (hμ_supp : ∀ w, w ∉ T → μ.p w = 0) :
    ∀ p : Word n × Word n, (p.1 ∉ T ∨ p.2 ∉ T) → (selectedPair μ).p p = 0 := by
  intro p hp
  have hprod : ∀ q : Word n × Word n, (q.1 ∉ T ∨ q.2 ∉ T) → (μ.prod μ).p q = 0 := by
    intro q hq; rcases hq with h | h <;> simp [FinDist.prod, hμ_supp _ h]
  unfold selectedPair stage1Dist
  change (∑ ω : Quad n, if (ω.1, ω.2.2.1) = p then (pairResamp (μ.prod μ)).p ω else 0) = 0
  refine Finset.sum_eq_zero fun ω _ => ?_
  split_ifs with heq
  · rcases Prod.mk.inj heq with ⟨h1, h3⟩
    rcases hp with h | h
    · exact pairResamp_supp_of_pair (μ.prod μ) T hprod ω (Or.inl (h1.symm ▸ h))
    · exact pairResamp_supp_of_pair (μ.prod μ) T hprod ω (Or.inr (Or.inr (Or.inl (h3.symm ▸ h))))
  · rfl

/-- Helper: coin mixture distribution on `Bool × Word m`: coin `true` (prob `a`) draws uniformly from `SN`,
coin `false` (prob `1 - a`) returns `zeroW`. -/
noncomputable def coinMixDist {m : ℕ} (SN : Finset (Word m)) (zeroW : Word m) (a : ℝ)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hSN_pos : (0 : ℝ) < (SN.card : ℝ)) :
    FinDist (Bool × Word m) where
  p := fun x =>
    if x.1 then (if x.2 ∈ SN then a / (SN.card : ℝ) else 0)
    else (if x.2 = zeroW then 1 - a else 0)
  nonneg := fun ⟨b, w⟩ => by
    cases b <;> dsimp only
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs; linarith; exact le_rfl
    · simp only [↓reduceIte]
      split_ifs; exact div_nonneg ha0 hSN_pos.le; exact le_rfl
  sum_eq_one := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    have hT : (∑ w : Word m, if w ∈ SN then a / (SN.card : ℝ) else 0) = a := by
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      field_simp [hSN_pos.ne']
    have hF : (∑ w : Word m, if w = zeroW then 1 - a else 0) = 1 - a := by simp
    rw [hT, hF]; ring

lemma coinMixDist_snd_p {m : ℕ} (SN : Finset (Word m)) (zeroW : Word m) (a : ℝ)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hSN_pos : (0 : ℝ) < (SN.card : ℝ)) (w : Word m) :
    ((coinMixDist SN zeroW a ha0 ha1 hSN_pos).map Prod.snd).p w =
      (if w ∈ SN then a / (SN.card : ℝ) else 0) + (if w = zeroW then 1 - a else 0) := by
  change (∑ x : Bool × Word m, if x.2 = w then (coinMixDist SN zeroW a ha0 ha1 hSN_pos).p x else 0) = _
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [coinMixDist, ↓reduceIte, Bool.false_eq_true]
  have h1 : (∑ w' : Word m, if w' = w then (if w' ∈ SN then a / (SN.card : ℝ) else 0) else 0) =
      if w ∈ SN then a / (SN.card : ℝ) else 0 := by simp
  have h2 : (∑ w' : Word m, if w' = w then (if w' = zeroW then 1 - a else 0) else 0) =
      if w = zeroW then 1 - a else 0 := by simp
  rw [h1, h2]

lemma coinMixDist_snd_ent_ge {m : ℕ} (SN : Finset (Word m)) (zeroW : Word m) (a : ℝ)
    (ha_pos : 0 < a) (ha1 : a ≤ 1) (hSN_pos : (0 : ℝ) < (SN.card : ℝ)) :
    a * Real.log (SN.card : ℝ) ≤ ((coinMixDist SN zeroW a ha_pos.le ha1 hSN_pos).map Prod.snd).ent := by
  set ν := coinMixDist SN zeroW a ha_pos.le ha1 hSN_pos
  have h1 : ν.Hcond Prod.snd Prod.fst ≤ (ν.map Prod.snd).ent := by
    change ν.Hcond Prod.snd Prod.fst ≤ ν.H Prod.snd
    exact FinDist.Hcond_le_H ν Prod.snd Prod.fst
  rw [FinDist.Hcond_eq_sum_condDist, Fintype.sum_bool] at h1
  have hmargT : (ν.map Prod.fst).p true = a := by
    change (∑ x : Bool × Word m, if x.1 = true then ν.p x else 0) = a
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [ν, coinMixDist, ↓reduceIte, Bool.false_eq_true, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    field_simp [hSN_pos.ne']
  have hmargT_pos : 0 < (ν.map Prod.fst).p true := by rw [hmargT]; exact ha_pos
  have hcondT : (FinDist.condDist ν Prod.snd Prod.fst true hmargT_pos).ent = Real.log (SN.card : ℝ) := by
    unfold FinDist.ent
    have hp_val : ∀ w : Word m,
        (FinDist.condDist ν Prod.snd Prod.fst true hmargT_pos).p w =
          if w ∈ SN then (1 : ℝ) / (SN.card : ℝ) else 0 := by
      intro w
      simp only [FinDist.condDist, hmargT]
      have hnum : (ν.map (fun x => (x.2, x.1))).p (w, true) =
          if w ∈ SN then a / (SN.card : ℝ) else 0 := by
        change (∑ x : Bool × Word m, if (x.2, x.1) = (w, true) then ν.p x else 0) = _
        rw [Fintype.sum_prod_type, Fintype.sum_bool]
        simp only [Prod.mk.injEq, and_true, Bool.false_eq_true, and_false, ↓reduceIte,
          Finset.sum_const_zero, add_zero, ν, coinMixDist]
        simp
      rw [hnum]
      split_ifs
      · field_simp [ha_pos.ne', hSN_pos.ne']
      · simp
    have hterm : ∀ w : Word m,
        Real.negMulLog ((FinDist.condDist ν Prod.snd Prod.fst true hmargT_pos).p w) =
          if w ∈ SN then Real.log (SN.card : ℝ) / (SN.card : ℝ) else 0 := fun w => by
      rw [hp_val w]; split_ifs
      · rw [Real.negMulLog, one_div, Real.log_inv]; ring
      · simp
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    field_simp [hSN_pos.ne']
  have hF_nn : 0 ≤ (if h : 0 < (ν.map Prod.fst).p false then
      (ν.map Prod.fst).p false * (FinDist.condDist ν Prod.snd Prod.fst false h).ent else 0) := by
    split_ifs with h
    · exact mul_nonneg h.le (FinDist.ent_nonneg _)
    · exact le_rfl
  simp only [hmargT, hcondT] at h1
  simp only [ha_pos, ↓reduceDIte] at h1
  linarith

/-- **Tensor-power amplification theorem**:
If the `v4` word entropy inequality holds for all binary word laws with coordinate omission `≥ s_v4`,
then every finite union-closed family with a nonempty set has an element of frequency `≥ C_star_v4`. -/
theorem union_closed_of_word_ineq
    (hword : ∀ (n : ℕ) (μ : FinDist (Word n)),
      (∀ i : Fin n, s_v4 ≤ (μ.map (fun w => w i)).p false) →
      (1 + b_v4 + delta_v4) * μ.ent ≤
        (1 - alpha_v4) * (stage1Dist μ).H (crossUnion 0) +
        alpha_v4 * (stage2Dist μ).H (crossUnion 0) +
        b_v4 * (pairUnion (μ.prod μ)).ent)
    {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (hclosed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hne : ∃ A ∈ F, A.Nonempty) :
    ∃ x : α, C_star_v4 * (F.card : ℝ) ≤ ((F.filter (fun A => x ∈ A)).card : ℝ) := by
  by_cases hcard : F.card ≤ 1
  · rcases hne with ⟨A, hAF, x, hxA⟩
    refine ⟨x, ?_⟩
    have hmem : A ∈ F.filter (fun B => x ∈ B) := Finset.mem_filter.mpr ⟨hAF, hxA⟩
    have h1 : 1 ≤ (F.filter (fun B => x ∈ B)).card := Finset.card_pos.mpr ⟨A, hmem⟩
    have hF1 : (F.card : ℝ) ≤ 1 := by exact_mod_cast hcard
    have hfilt1 : (1 : ℝ) ≤ ((F.filter (fun B => x ∈ B)).card : ℝ) := by exact_mod_cast h1
    have hC1 : C_star_v4 ≤ 1 := by norm_num [C_star_v4]
    nlinarith
  · have hcard2 : 2 ≤ F.card := by omega
    by_contra hno
    push Not at hno
    -- Ground universe `U` of elements appearing in `F`.
    let U : Finset α := F.biUnion id
    have hUne : U.Nonempty := by
      rcases hne with ⟨A, hAF, x, hxA⟩
      exact ⟨x, Finset.mem_biUnion.mpr ⟨A, hAF, hxA⟩⟩
    let n : ℕ := Fintype.card {x // x ∈ U}
    let e : Fin n ≃ {x // x ∈ U} := (Fintype.equivFin {x // x ∈ U}).symm
    let enc : Finset α → Word n := fun A i => decide ((e i).val ∈ A)
    have henc_inj : Set.InjOn enc (F : Set (Finset α)) := by
      intro A hA B hB hab
      ext x
      constructor
      · intro hxA
        have hxU : x ∈ U := Finset.mem_biUnion.mpr ⟨A, hA, hxA⟩
        let i : Fin n := e.symm ⟨x, hxU⟩
        have hEq : enc A i = enc B i := congrFun hab i
        simp only [enc, i, Equiv.apply_symm_apply, decide_eq_decide] at hEq
        exact hEq.mp hxA
      · intro hxB
        have hxU : x ∈ U := Finset.mem_biUnion.mpr ⟨B, hB, hxB⟩
        let i : Fin n := e.symm ⟨x, hxU⟩
        have hEq : enc A i = enc B i := congrFun hab i
        simp only [enc, i, Equiv.apply_symm_apply, decide_eq_decide] at hEq
        exact hEq.mpr hxB
    have henc_union : ∀ A B : Finset α, bitOr (enc A) (enc B) = enc (A ∪ B) := by
      intro A B; funext i; simp [bitOr, enc, Finset.mem_union]
    let S : Finset (Word n) := F.image enc
    have hS_card : S.card = F.card := Finset.card_image_of_injOn henc_inj
    have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (by omega)
    have hS_closed : ∀ w₁ ∈ S, ∀ w₂ ∈ S, bitOr w₁ w₂ ∈ S := by
      intro w₁ hw₁ w₂ hw₂
      rcases Finset.mem_image.mp hw₁ with ⟨A, hA, rfl⟩
      rcases Finset.mem_image.mp hw₂ with ⟨B, hB, rfl⟩
      rw [henc_union]
      exact Finset.mem_image.mpr ⟨A ∪ B, hclosed A hA B hB, rfl⟩
    -- Maximum coordinate frequency `p < C_star_v4`.
    let freq : α → ℝ := fun x => ((F.filter (fun A => x ∈ A)).card : ℝ) / (F.card : ℝ)
    let p : ℝ := U.sup' hUne freq
    have hp_lt : p < C_star_v4 := by
      rw [Finset.sup'_lt_iff]
      intro x _
      dsimp only [freq]
      rw [div_lt_iff₀ (by exact_mod_cast (by omega : 0 < F.card))]
      exact hno x
    have hp_nn : 0 ≤ p := by
      rcases hUne with ⟨x₀, hx₀⟩
      exact le_trans (by dsimp only [freq]; positivity) (Finset.le_sup' freq hx₀)
    have hfreq_le : ∀ i : Fin n,
        ((S.filter (fun w => w i = true)).card : ℝ) / (S.card : ℝ) ≤ p := by
      intro i
      let x : α := (e i).val
      have hxU : x ∈ U := (e i).property
      have htrue_set : S.filter (fun w => w i = true) = (F.filter (fun A => x ∈ A)).image enc := by
        ext w
        simp only [S, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨A, hAF, rfl⟩, hwi⟩
          refine ⟨A, ⟨hAF, ?_⟩, rfl⟩
          simpa [enc, x] using hwi
        · rintro ⟨A, ⟨hAF, hxA⟩, rfl⟩
          refine ⟨⟨A, hAF, rfl⟩, ?_⟩
          simpa [enc, x] using hxA
      have htrue_card : (S.filter (fun w => w i = true)).card = (F.filter (fun A => x ∈ A)).card := by
        rw [htrue_set]
        exact Finset.card_image_of_injOn (henc_inj.mono (by intro A hA; exact (Finset.mem_filter.mp hA).1))
      rw [htrue_card, hS_card]
      exact Finset.le_sup' freq hxU
    -- Choose mixing probability `a ∈ (a_lo, 1]` with `a * p ≤ 1 - s_v4`.
    set a_lo : ℝ := (1 + b_v4) / (1 + b_v4 + delta_v4)
    have ha_lo_pos : 0 < a_lo := by norm_num [a_lo, b_v4, delta_v4]
    have ha_lo_lt1 : a_lo < 1 := by norm_num [a_lo, b_v4, delta_v4]
    have h1ms_pos : 0 < 1 - s_v4 := by norm_num [s_v4]
    have hex_a : ∃ a : ℝ, a_lo < a ∧ a ≤ 1 ∧ a * p ≤ 1 - s_v4 := by
      by_cases hp0 : p = 0
      · exact ⟨1, ha_lo_lt1, le_rfl, by rw [hp0, mul_zero]; exact h1ms_pos.le⟩
      · have hp_pos : 0 < p := lt_of_le_of_ne hp_nn (Ne.symm hp0)
        have ha_hi : a_lo < (1 - s_v4) / p := by
          rw [lt_div_iff₀ hp_pos]
          have hC : C_star_v4 = (1 - s_v4) / a_lo := by
            rw [C_star_v4_eq]; dsimp only [a_lo]
            have hne1 : (1 + b_v4 : ℝ) ≠ 0 := by norm_num [b_v4]
            have hne2 : (1 + b_v4 + delta_v4 : ℝ) ≠ 0 := by norm_num [b_v4, delta_v4]
            field_simp [hne1, hne2]
          rw [hC, lt_div_iff₀ ha_lo_pos] at hp_lt
          linarith
        refine ⟨min 1 ((a_lo + (1 - s_v4) / p) / 2), lt_min ha_lo_lt1 (by linarith), min_le_left _ _, ?_⟩
        have hle : min 1 ((a_lo + (1 - s_v4) / p) / 2) ≤ (1 - s_v4) / p :=
          (min_le_right _ _).trans (by linarith)
        exact (le_div_iff₀ hp_pos).mp hle
    rcases hex_a with ⟨a, ha_gt, ha_le1, hap⟩
    have ha_pos : 0 < a := ha_lo_pos.trans ha_gt
    -- Choose `N ≥ 1` large enough to contradict `(1 + b + δ) a N log M₀ ≤ (1 + b) (log 2 + N log M₀)`.
    have hgap_pos : 0 < ((1 + b_v4 + delta_v4) * a - (1 + b_v4)) * Real.log (S.card : ℝ) := by
      have h1 : 0 < (1 + b_v4 + delta_v4) * a - (1 + b_v4) := by
        have hden : 0 < 1 + b_v4 + delta_v4 := by norm_num [b_v4, delta_v4]
        have := (div_lt_iff₀ hden).mp ha_gt
        linarith
      have h2 : 0 < Real.log (S.card : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < S.card))
      exact mul_pos h1 h2
    obtain ⟨N, hN_gt⟩ := exists_nat_gt (((1 + b_v4) * Real.log 2) / (((1 + b_v4 + delta_v4) * a - (1 + b_v4)) * Real.log (S.card : ℝ)))
    -- Build the `N`-fold product family `S_N ⊆ Word (N * n)` and `T_N = insert 0 S_N`.
    let unpack : Word (N * n) → (Fin N → Word n) := fun w r i => w (finProdFinEquiv (r, i))
    let pack : (Fin N → Word n) → Word (N * n) := fun f k => f (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
    have hpack_unpack : ∀ w : Word (N * n), pack (unpack w) = w := fun w =>
      funext fun k => by dsimp only [pack, unpack]; rw [Prod.mk.eta, Equiv.apply_symm_apply]
    have hunpack_pack : ∀ f : Fin N → Word n, unpack (pack f) = f := fun f =>
      funext fun r => funext fun i => by dsimp only [pack, unpack]; rw [Equiv.symm_apply_apply]
    let ePack : (Fin N → Word n) ≃ Word (N * n) :=
      { toFun := pack, invFun := unpack, left_inv := hunpack_pack, right_inv := hpack_unpack }
    let SN_fun : Finset (Fin N → Word n) := Fintype.piFinset (fun _ : Fin N => S)
    let SN : Finset (Word (N * n)) := SN_fun.map ePack.toEmbedding
    have hSN_card : SN.card = S.card ^ N := by
      simp [SN, SN_fun, Fintype.card_piFinset]
    have hSN_mem : ∀ w : Word (N * n), w ∈ SN ↔ ∀ r : Fin N, unpack w r ∈ S := by
      intro w
      simp only [SN, SN_fun, Finset.mem_map, Equiv.toEmbedding_apply, Fintype.mem_piFinset]
      constructor
      · rintro ⟨f, hf, rfl⟩ r
        have : unpack (ePack f) = f := hunpack_pack f
        rw [this]; exact hf r
      · intro hw
        exact ⟨unpack w, hw, hpack_unpack w⟩
    have hSN_closed : ∀ u ∈ SN, ∀ v ∈ SN, bitOr u v ∈ SN := by
      intro u hu v hv
      rw [hSN_mem] at hu hv ⊢
      intro r
      have : unpack (bitOr u v) r = bitOr (unpack u r) (unpack v r) := rfl
      rw [this]; exact hS_closed _ (hu r) _ (hv r)
    let zeroW : Word (N * n) := fun _ => false
    let TN : Finset (Word (N * n)) := insert zeroW SN
    have hTN_closed : ∀ u ∈ TN, ∀ v ∈ TN, bitOr u v ∈ TN := by
      intro u hu v hv
      rcases Finset.mem_insert.mp hu with rfl | huS
      · have : bitOr zeroW v = v := by funext k; simp [bitOr, zeroW]
        rw [this]; exact hv
      · rcases Finset.mem_insert.mp hv with rfl | hvS
        · have : bitOr u zeroW = u := by funext k; simp [bitOr, zeroW]
          rw [this]; exact hu
        · exact Finset.mem_insert_of_mem (hSN_closed u huS v hvS)
    have hTN_card : TN.card ≤ S.card ^ N + 1 := by
      calc TN.card ≤ SN.card + 1 := Finset.card_insert_le zeroW SN
        _ = S.card ^ N + 1 := by rw [hSN_card]
    -- Joint distribution `ν` on `Bool × Word (N * n)`: coin `true` (prob `a`) -> uniform on `SN`; `false` -> `zeroW`.
    have hSN_pos : (0 : ℝ) < (SN.card : ℝ) := by rw [hSN_card, Nat.cast_pow]; exact pow_pos hS_pos N
    let μN : FinDist (Word (N * n)) := (coinMixDist SN zeroW a ha_pos.le ha_le1 hSN_pos).map Prod.snd
    have hμN_p : ∀ w : Word (N * n),
        μN.p w = (if w ∈ SN then a / (SN.card : ℝ) else 0) + (if w = zeroW then 1 - a else 0) :=
      coinMixDist_snd_p SN zeroW a ha_pos.le ha_le1 hSN_pos
    have hμN_supp : ∀ w, w ∉ TN → μN.p w = 0 := by
      intro w hw
      have h1 : w ≠ zeroW := fun h => hw (Finset.mem_insert.mpr (Or.inl h))
      have h2 : w ∉ SN := fun h => hw (Finset.mem_insert.mpr (Or.inr h))
      rw [hμN_p w]; simp [h1, h2]
    -- Property 1: every coordinate has omission probability `≥ s_v4`.
    have hμN_om : ∀ k : Fin (N * n), s_v4 ≤ (μN.map (fun w => w k)).p false := by
      intro k
      rcases hpair : finProdFinEquiv.symm k with ⟨r₀, i₀⟩
      have hk_eq : k = finProdFinEquiv (r₀, i₀) := by
        simpa [hpair] using (finProdFinEquiv.apply_symm_apply k).symm
      have htrue_card : (SN.filter (fun w => w k = true)).card =
          (S.filter (fun u => u i₀ = true)).card * S.card ^ (N - 1) := by
        -- Count via `SN_fun.filter (fun f => f r₀ i₀ = true)`!
        have hbij : (SN.filter (fun w => w k = true)).card =
            (SN_fun.filter (fun f : Fin N → Word n => f r₀ i₀ = true)).card := by
          have heq : SN.filter (fun w => w k = true) =
              (SN_fun.filter (fun f : Fin N → Word n => f r₀ i₀ = true)).map ePack.toEmbedding := by
            ext w
            simp only [SN, Finset.mem_filter, Finset.mem_map, Equiv.toEmbedding_apply]
            constructor
            · rintro ⟨⟨f, hf, rfl⟩, hwk⟩
              refine ⟨f, ⟨hf, ?_⟩, rfl⟩
              dsimp only [ePack, Equiv.coe_fn_mk, pack] at hwk
              rw [hpair] at hwk; exact hwk
            · rintro ⟨f, ⟨hf, hfr⟩, rfl⟩
              refine ⟨⟨f, hf, rfl⟩, ?_⟩
              dsimp only [ePack, Equiv.coe_fn_mk, pack]
              rw [hpair]; exact hfr
          rw [heq, Finset.card_map]
        rw [hbij]
        let filtPi : Finset (Fin N → Word n) :=
          Fintype.piFinset (fun r : Fin N => if r = r₀ then S.filter (fun u => u i₀ = true) else S)
        have hfilt_eq : SN_fun.filter (fun f : Fin N → Word n => f r₀ i₀ = true) = filtPi := by
          ext f
          simp only [SN_fun, filtPi, Finset.mem_filter, Fintype.mem_piFinset]
          constructor
          · rintro ⟨hf, hfr⟩ r
            split_ifs with hr
            · subst hr; exact Finset.mem_filter.mpr ⟨hf r, hfr⟩
            · exact hf r
          · intro hf
            refine ⟨fun r => ?_, ?_⟩
            · have hr := hf r; split_ifs at hr; exact (Finset.mem_filter.mp hr).1; exact hr
            · have hr0 := hf r₀; simp only [↓reduceIte, Finset.mem_filter] at hr0; exact hr0.2
        rw [hfilt_eq, Fintype.card_piFinset]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
        simp only [↓reduceIte]
        congr 1
        have hrest : ∀ r ∈ Finset.univ.erase r₀,
            (if r = r₀ then S.filter (fun u => u i₀ = true) else S).card = S.card := fun r hr => by
          simp [(Finset.mem_erase.mp hr).1]
        rw [Finset.prod_congr rfl hrest, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ r₀),
            Finset.card_univ, Fintype.card_fin]
      have hN_pos_nat : 0 < N := by
        by_contra h0; have hN0 : N = 0 := by omega
        have hpos : (0 : ℝ) < ((1 + b_v4) * Real.log 2) / (((1 + b_v4 + delta_v4) * a - (1 + b_v4)) * Real.log (S.card : ℝ)) :=
          div_pos (mul_pos (by norm_num [b_v4]) (Real.log_pos (by norm_num))) hgap_pos
        rw [hN0] at hN_gt; simp at hN_gt; linarith
      have hptrue : (μN.map (fun w => w k)).p true =
          a * (((S.filter (fun u => u i₀ = true)).card : ℝ) / (S.card : ℝ)) := by
        change (∑ w : Word (N * n), if w k = true then μN.p w else 0) = _
        have hterm : ∀ w : Word (N * n), (if w k = true then μN.p w else 0) =
            if w ∈ SN.filter (fun w => w k = true) then a / (SN.card : ℝ) else 0 := by
          intro w
          rw [hμN_p w]
          simp only [Finset.mem_filter]
          by_cases hwk : w k = true
          · have hne0 : w ≠ zeroW := fun h => by subst h; simp [zeroW] at hwk
            by_cases hwS : w ∈ SN <;> simp [hwk, hwS, hne0]
          · simp [hwk]
        simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
          htrue_card, hSN_card]
        have hpow : (S.card : ℝ) ^ N = (S.card : ℝ) * (S.card : ℝ) ^ (N - 1) := by
          conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ]
          ring
        push_cast; rw [hpow]
        have hpow_ne : (S.card : ℝ) ^ (N - 1) ≠ 0 := pow_ne_zero _ hS_pos.ne'
        field_simp [hS_pos.ne', hpow_ne]
      have hsum_bool : (μN.map (fun w => w k)).p false + (μN.map (fun w => w k)).p true = 1 := by
        have h := (μN.map (fun w => w k)).sum_eq_one
        rw [Fintype.sum_bool] at h; linarith
      have hle_p : (μN.map (fun w => w k)).p true ≤ a * p := by
        rw [hptrue]; exact mul_le_mul_of_nonneg_left (hfreq_le i₀) ha_pos.le
      linarith
    -- Property 2: input entropy `μN.ent ≥ a * N * Real.log (S.card)`.
    have hμN_ent : a * (N : ℝ) * Real.log (S.card : ℝ) ≤ μN.ent := by
      have h := coinMixDist_snd_ent_ge SN zeroW a ha_pos ha_le1 hSN_pos
      rw [hSN_card, Nat.cast_pow, Real.log_pow] at h
      linarith
    -- Property 3: all three outputs `Z, U, V` are supported on `TN`, hence have entropy `≤ log (M₀^N + 1)`.
    have hlog_TN : Real.log (TN.card : ℝ) ≤ Real.log 2 + (N : ℝ) * Real.log (S.card : ℝ) := by
      have hTN_pos : (0 : ℝ) < (TN.card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨zeroW, Finset.mem_insert_self zeroW SN⟩)
      have hle1 : (TN.card : ℝ) ≤ (S.card : ℝ) ^ N + 1 := by exact_mod_cast hTN_card
      have hle2 : (S.card : ℝ) ^ N + 1 ≤ 2 * (S.card : ℝ) ^ N := by
        have h1 : (1 : ℝ) ≤ (S.card : ℝ) ^ N := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ S.card))
        linarith
      calc Real.log (TN.card : ℝ)
          ≤ Real.log (2 * (S.card : ℝ) ^ N) := Real.log_le_log hTN_pos (hle1.trans hle2)
        _ = Real.log 2 + Real.log ((S.card : ℝ) ^ N) := Real.log_mul (by norm_num) (pow_pos hS_pos N).ne'
        _ = Real.log 2 + (N : ℝ) * Real.log (S.card : ℝ) := by rw [Real.log_pow]
    have hTN_ne : TN.Nonempty := ⟨zeroW, Finset.mem_insert_self zeroW SN⟩
    have hZ_le : (pairUnion (μN.prod μN)).ent ≤ Real.log (TN.card : ℝ) :=
      FinDist.ent_le_log_card _ TN hTN_ne (pairUnion_supp_of_closed μN TN hTN_closed hμN_supp)
    have hU_le : (stage1Dist μN).H (crossUnion 0) ≤ Real.log (TN.card : ℝ) := by
      refine FinDist.ent_le_log_card _ TN hTN_ne (pairResamp_crossUnion_supp (μN.prod μN) TN hTN_closed ?_)
      intro p hp; rcases hp with h | h <;> simp [FinDist.prod, hμN_supp _ h]
    have hV_le : (stage2Dist μN).H (crossUnion 0) ≤ Real.log (TN.card : ℝ) :=
      FinDist.ent_le_log_card _ TN hTN_ne (pairResamp_crossUnion_supp (selectedPair μN) TN hTN_closed
        (selectedPair_supp μN TN hμN_supp))
    -- Apply `hword` to `μN` and derive contradiction with `hN_gt`!
    have hineq := hword (N * n) μN hμN_om
    have h1ma : 0 ≤ 1 - alpha_v4 := by norm_num [alpha_v4]
    have ha_v : 0 ≤ alpha_v4 := by norm_num [alpha_v4]
    have hb_v : 0 ≤ b_v4 := by norm_num [b_v4]
    have h1bd : 0 ≤ 1 + b_v4 + delta_v4 := by norm_num [b_v4, delta_v4]
    have hLHS_ge : (1 + b_v4 + delta_v4) * (a * (N : ℝ) * Real.log (S.card : ℝ)) ≤
        (1 + b_v4 + delta_v4) * μN.ent := mul_le_mul_of_nonneg_left hμN_ent h1bd
    have hRHS_le : (1 - alpha_v4) * (stage1Dist μN).H (crossUnion 0) +
        alpha_v4 * (stage2Dist μN).H (crossUnion 0) + b_v4 * (pairUnion (μN.prod μN)).ent ≤
        (1 + b_v4) * (Real.log 2 + (N : ℝ) * Real.log (S.card : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left (hU_le.trans hlog_TN) h1ma
      have h2 := mul_le_mul_of_nonneg_left (hV_le.trans hlog_TN) ha_v
      have h3 := mul_le_mul_of_nonneg_left (hZ_le.trans hlog_TN) hb_v
      linarith
    have hcontr := (div_lt_iff₀ hgap_pos).mp hN_gt
    nlinarith

end C6V4
