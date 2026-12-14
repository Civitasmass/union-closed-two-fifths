/-
Copyright (c) 2026 Jing Qian. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import C6V4.Refinement
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Six-Cell Bilinear Predictor Equivalence & Stage-2 Secondary Bound (`C6V4.Secondary`)

Formalizes Section 5 of the `v4` (`> 2/5`) proof:
1. Six-cell grouping `cellOf`, `B_cell`, `N_cell`, `geomPred`, `PredBoundW`, `PredBound`,
   and `TableBound_support` (handling nonnegative vectors with boundary zeros cleanly).
2. Six-cell witness test `sixcell_witness_imp_PredBoundW` and `PredBound_imp_TableBound_support`.
3. `SecParams` and admissibility of all four pairs of `{genVec A₀ C₀ R} ∪ {specVec A₁ C₁ ρ}`.
4. Projection KL contraction `(1 - p) D_KL(R || T_*) ≤ (1 - z) D_KL(Q_J || t ⊗ t)` and
   the pointwise Stage-2 table functional `G_table`.
-/

@[expose] public section

open scoped BigOperators

namespace C6V4

/-! ### 1. Six-Cell Grouping & Bilinear Predictor Equivalence -/

/-- Group the 16 state pairs `(d, f)` (10 compatible) into 6 cells by cross-union output pattern. -/
def cellOf (p : Fin 4 × Fin 4) : Fin 6 :=
  match p.1.val, p.2.val with
  | 0, 0 => 0
  | 1, 1 => 1
  | 1, 2 => 2
  | 2, 1 => 3
  | 2, 2 => 4
  | _, _ => 5

/-- The `k`-th cross-union output bit on cell `c : Fin 6` (`false` = omit, `true` = present). -/
def cellBit (k : Fin 4) (c : Fin 6) : Bool :=
  decide (c.val ≠ 0 ∧ c.val ≠ k.val + 1)

lemma cellBit_cellOf {d f : Fin 4} (hc : isCompat d f = true) (k : Fin 4) :
    crossBit k d f = cellBit k (cellOf (d, f)) := by
  revert hc
  fin_cases d <;> fin_cases f <;> fin_cases k <;> decide

/-- Swap middle coordinates `(t 0, t 1, t 2, t 3) ↦ (t 0, t 2, t 1, t 3)`. -/
def swapMid {α : Type*} (t : Fin 4 → α) (s : Fin 4) : α :=
  match s.val with
  | 0 => t 0
  | 1 => t 2
  | 2 => t 1
  | _ => t 3

/-- Grouped 6-cell weights `B_cell t v c` from two 4-vectors `t, v`. -/
def B_cell (t v : Fin 4 → ℝ) (c : Fin 6) : ℝ :=
  match c.val with
  | 0 => t 0 * v 0
  | 1 => t 1 * v 1
  | 2 => t 1 * v 2
  | 3 => t 2 * v 1
  | 4 => t 2 * v 2
  | _ => t 3 * (v 1 + v 2 + v 3) + (t 1 + t 2) * v 3

lemma B_cell_nonneg {t v : Fin 4 → ℝ} (ht : ∀ s, 0 ≤ t s) (hv : ∀ s, 0 ≤ v s) (c : Fin 6) :
    0 ≤ B_cell t v c := by
  have ht0 := ht 0; have ht1 := ht 1; have ht2 := ht 2; have ht3 := ht 3
  have hv0 := hv 0; have hv1 := hv 1; have hv2 := hv 2; have hv3 := hv 3
  fin_cases c <;> simp [B_cell] <;> positivity

lemma B_cell_eq_sum (t v : Fin 4 → ℝ) (c : Fin 6) :
    B_cell t v c = ∑ p : Fin 4 × Fin 4,
      if isCompat p.1 p.2 = true ∧ cellOf p = c then t p.1 * v p.2 else 0 := by
  rw [Fintype.sum_prod_type]
  fin_cases c <;> simp [Fin.sum_univ_four, B_cell, isCompat, cellOf]
  ring

/-- Single binary predictor factor on cell `c` for output `k`. -/
def predFactor (r : Fin 4 → ℝ) (k : Fin 4) (c : Fin 6) : ℝ :=
  if cellBit k c = false then r k else 1 - r k

/-- Geometric mean of the four binary predictor probabilities on cell `c`. -/
noncomputable def geomPred (r : Fin 4 → ℝ) (c : Fin 6) : ℝ :=
  (∏ k : Fin 4, predFactor r k c) ^ ((1 : ℝ) / 4)

lemma predFactor_nonneg {r : Fin 4 → ℝ} (hr : ∀ k, 0 ≤ r k ∧ r k ≤ 1) (k : Fin 4) (c : Fin 6) :
    0 ≤ predFactor r k c := by
  unfold predFactor; split_ifs <;> linarith [hr k]

lemma predFactor_pos {r : Fin 4 → ℝ} (hr : ∀ k, 0 < r k ∧ r k < 1) (k : Fin 4) (c : Fin 6) :
    0 < predFactor r k c := by
  unfold predFactor; split_ifs <;> linarith [hr k]

lemma geomPred_nonneg {r : Fin 4 → ℝ} (hr : ∀ k, 0 ≤ r k ∧ r k ≤ 1) (c : Fin 6) :
    0 ≤ geomPred r c :=
  Real.rpow_nonneg (Finset.prod_nonneg fun k _ => predFactor_nonneg hr k c) _

lemma geomPred_pos {r : Fin 4 → ℝ} (hr : ∀ k, 0 < r k ∧ r k < 1) (c : Fin 6) :
    0 < geomPred r c :=
  Real.rpow_pos_of_pos (Finset.prod_pos fun k _ => predFactor_pos hr k c) _

lemma geomPred_pow_four {r : Fin 4 → ℝ} (hr : ∀ k, 0 ≤ r k ∧ r k ≤ 1) (c : Fin 6) :
    geomPred r c ^ 4 = ∏ k : Fin 4, predFactor r k c := by
  unfold geomPred
  have hnn : 0 ≤ ∏ k : Fin 4, predFactor r k c :=
    Finset.prod_nonneg fun k _ => predFactor_nonneg hr k c
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
  norm_num

lemma log_geomPred_eq {r : Fin 4 → ℝ} {c : Fin 6}
    (hpos : ∀ k : Fin 4, 0 < predFactor r k c) :
    Real.log (geomPred r c) = (1 / 4 : ℝ) * ∑ k : Fin 4, Real.log (predFactor r k c) := by
  unfold geomPred
  have hprod : 0 < ∏ k : Fin 4, predFactor r k c := Finset.prod_pos fun k _ => hpos k
  rw [Real.log_rpow hprod, Real.log_prod fun k _ => (hpos k).ne']

/-- Six-cell predictor bound for an arbitrary 6-weight vector `w`. -/
def PredBoundW (w : Fin 6 → ℝ) : Prop :=
  ∀ r : Fin 4 → ℝ, (∀ k, 0 < r k ∧ r k < 1) →
    ∑ c : Fin 6, w c * geomPred r c ≤ 1

/-- Bilinear predictor bound for two 4-vectors `t, v`. -/
def PredBound (t v : Fin 4 → ℝ) : Prop :=
  PredBoundW (B_cell t v)

/-- Universal table bound (Equation (8)) for nonnegative vectors `t, v` on the support of `J`. -/
def TableBound_support (t v : Fin 4 → ℝ) : Prop :=
  ∀ J : FinDist (Fin 4 × Fin 4),
    (∀ p : Fin 4 × Fin 4, isCompat p.1 p.2 = false → J.p p = 0) →
    (∀ p : Fin 4 × Fin 4, 0 < J.p p → 0 < t p.1 ∧ 0 < v p.2) →
    ∑ p : Fin 4 × Fin 4, (if J.p p = 0 then 0 else J.p p * Real.log (t p.1 * v p.2)) ≤
      W_table J - J.ent

lemma PredBound_of_le_PredBoundW {t v : Fin 4 → ℝ} {w : Fin 6 → ℝ}
    (hle : ∀ c : Fin 6, B_cell t v c ≤ w c) (hw : PredBoundW w) : PredBound t v := by
  intro r hr
  calc ∑ c : Fin 6, B_cell t v c * geomPred r c
      ≤ ∑ c : Fin 6, w c * geomPred r c :=
        Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_right (hle c) (geomPred_pos hr c).le
    _ ≤ 1 := hw r hr

/-- **Six-cell witness test** for any positive 6-vector `w`:
`∀ c, w c ^ 4 * N_cell R c ≤ (R c) ^ 4 → PredBoundW w`. -/
theorem sixcell_witness_imp_PredBoundW {w : Fin 6 → ℝ} (hw : ∀ c, 0 < w c)
    (R : Fin 6 → ℕ) (hR : ∀ c, 0 < R c)
    (hwit : ∀ c : Fin 6, w c ^ 4 * (N_cell R c : ℝ) ≤ (R c : ℝ) ^ 4) :
    PredBoundW w := by
  set nR : ℕ := R 0 + R 1 + R 2 + R 3 + R 4 + R 5
  have hnR_pos : (0 : ℝ) < (nR : ℝ) := Nat.cast_pos.mpr (by have := hR 0; omega)
  let ρ : Fin 6 → ℝ := fun c => (R c : ℝ) / (nR : ℝ)
  have hρ_pos : ∀ c, 0 < ρ c := fun c => div_pos (Nat.cast_pos.mpr (hR c)) hnR_pos
  have hρ_sum : ∑ c : Fin 6, ρ c = 1 := by
    simp only [ρ, ← Finset.sum_div, Fin.sum_univ_six]
    have hnum : (R 0 : ℝ) + (R 1 : ℝ) + (R 2 : ℝ) + (R 3 : ℝ) + (R 4 : ℝ) + (R 5 : ℝ) = (nR : ℝ) := by
      simp only [nR]; push_cast; ring
    rw [hnum, div_self hnR_pos.ne']
  let q : Fin 4 → ℝ := fun k => ∑ c : Fin 6, if cellBit k c = false then ρ c else 0
  have hq_vals :
      q 0 = ((R 0 + R 1 : ℕ) : ℝ) / (nR : ℝ) ∧
      q 1 = ((R 0 + R 2 : ℕ) : ℝ) / (nR : ℝ) ∧
      q 2 = ((R 0 + R 3 : ℕ) : ℝ) / (nR : ℝ) ∧
      q 3 = ((R 0 + R 4 : ℕ) : ℝ) / (nR : ℝ) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (simp [q, Fin.sum_univ_six, cellBit, ρ]; ring)
  have h1mq_vals :
      1 - q 0 = ((nR - (R 0 + R 1) : ℕ) : ℝ) / (nR : ℝ) ∧
      1 - q 1 = ((nR - (R 0 + R 2) : ℕ) : ℝ) / (nR : ℝ) ∧
      1 - q 2 = ((nR - (R 0 + R 3) : ℕ) : ℝ) / (nR : ℝ) ∧
      1 - q 3 = ((nR - (R 0 + R 4) : ℕ) : ℝ) / (nR : ℝ) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hq_vals.1, Nat.cast_sub (by omega : R 0 + R 1 ≤ nR)]; field_simp [hnR_pos.ne']
    · rw [hq_vals.2.1, Nat.cast_sub (by omega : R 0 + R 2 ≤ nR)]; field_simp [hnR_pos.ne']
    · rw [hq_vals.2.2.1, Nat.cast_sub (by omega : R 0 + R 3 ≤ nR)]; field_simp [hnR_pos.ne']
    · rw [hq_vals.2.2.2, Nat.cast_sub (by omega : R 0 + R 4 ≤ nR)]; field_simp [hnR_pos.ne']
  have hq_bounds : ∀ k : Fin 4, 0 < q k ∧ q k < 1 := by
    intro k
    have h0 := hR 0; have h1 := hR 1; have h2 := hR 2
    have h3 := hR 3; have h4 := hR 4; have h5 := hR 5
    fin_cases k
    · change 0 < q 0 ∧ q 0 < 1; rw [hq_vals.1]
      exact ⟨by positivity, (div_lt_one hnR_pos).mpr (by exact_mod_cast (by omega : R 0 + R 1 < nR))⟩
    · change 0 < q 1 ∧ q 1 < 1; rw [hq_vals.2.1]
      exact ⟨by positivity, (div_lt_one hnR_pos).mpr (by exact_mod_cast (by omega : R 0 + R 2 < nR))⟩
    · change 0 < q 2 ∧ q 2 < 1; rw [hq_vals.2.2.1]
      exact ⟨by positivity, (div_lt_one hnR_pos).mpr (by exact_mod_cast (by omega : R 0 + R 3 < nR))⟩
    · change 0 < q 3 ∧ q 3 < 1; rw [hq_vals.2.2.2]
      exact ⟨by positivity, (div_lt_one hnR_pos).mpr (by exact_mod_cast (by omega : R 0 + R 4 < nR))⟩
  have hgeom4 : ∀ c : Fin 6, geomPred q c ^ 4 = (N_cell R c : ℝ) / (nR : ℝ) ^ 4 := by
    intro c
    rw [geomPred_pow_four (fun k => ⟨(hq_bounds k).1.le, (hq_bounds k).2.le⟩), Fin.prod_univ_four]
    fin_cases c <;> dsimp only
    · change predFactor q 0 0 * predFactor q 1 0 * predFactor q 2 0 * predFactor q 3 0 = (N_cell R 0 : ℝ) / (nR : ℝ) ^ 4
      have hpf : predFactor q 0 0 * predFactor q 1 0 * predFactor q 2 0 * predFactor q 3 0 = q 0 * q 1 * q 2 * q 3 := by
        simp [predFactor, cellBit]
      rw [hpf, hq_vals.1, hq_vals.2.1, hq_vals.2.2.1, hq_vals.2.2.2]
      change _ = (((R 0 + R 1) * (R 0 + R 2) * (R 0 + R 3) * (R 0 + R 4) : ℕ) : ℝ) / (nR : ℝ) ^ 4
      simp only [Nat.cast_mul]; ring
    · change predFactor q 0 1 * predFactor q 1 1 * predFactor q 2 1 * predFactor q 3 1 = (N_cell R 1 : ℝ) / (nR : ℝ) ^ 4
      have hpf : predFactor q 0 1 * predFactor q 1 1 * predFactor q 2 1 * predFactor q 3 1 =
          q 0 * (1 - q 1) * (1 - q 2) * (1 - q 3) := by simp [predFactor, cellBit]
      rw [hpf, h1mq_vals.2.1, h1mq_vals.2.2.1, h1mq_vals.2.2.2, hq_vals.1]
      change _ = (((R 0 + R 1) * (nR - (R 0 + R 2)) * (nR - (R 0 + R 3)) * (nR - (R 0 + R 4)) : ℕ) : ℝ) / (nR : ℝ) ^ 4
      simp only [Nat.cast_mul]; ring
    · change predFactor q 0 2 * predFactor q 1 2 * predFactor q 2 2 * predFactor q 3 2 = (N_cell R 2 : ℝ) / (nR : ℝ) ^ 4
      have hpf : predFactor q 0 2 * predFactor q 1 2 * predFactor q 2 2 * predFactor q 3 2 =
          (1 - q 0) * q 1 * (1 - q 2) * (1 - q 3) := by simp [predFactor, cellBit]
      rw [hpf, h1mq_vals.1, h1mq_vals.2.2.1, h1mq_vals.2.2.2, hq_vals.2.1]
      change _ = (((nR - (R 0 + R 1)) * (R 0 + R 2) * (nR - (R 0 + R 3)) * (nR - (R 0 + R 4)) : ℕ) : ℝ) / (nR : ℝ) ^ 4
      simp only [Nat.cast_mul]; ring
    · change predFactor q 0 3 * predFactor q 1 3 * predFactor q 2 3 * predFactor q 3 3 = (N_cell R 3 : ℝ) / (nR : ℝ) ^ 4
      have hpf : predFactor q 0 3 * predFactor q 1 3 * predFactor q 2 3 * predFactor q 3 3 =
          (1 - q 0) * (1 - q 1) * q 2 * (1 - q 3) := by simp [predFactor, cellBit]
      rw [hpf, h1mq_vals.1, h1mq_vals.2.1, h1mq_vals.2.2.2, hq_vals.2.2.1]
      change _ = (((nR - (R 0 + R 1)) * (nR - (R 0 + R 2)) * (R 0 + R 3) * (nR - (R 0 + R 4)) : ℕ) : ℝ) / (nR : ℝ) ^ 4
      simp only [Nat.cast_mul]; ring
    · change predFactor q 0 4 * predFactor q 1 4 * predFactor q 2 4 * predFactor q 3 4 = (N_cell R 4 : ℝ) / (nR : ℝ) ^ 4
      have hpf : predFactor q 0 4 * predFactor q 1 4 * predFactor q 2 4 * predFactor q 3 4 =
          (1 - q 0) * (1 - q 1) * (1 - q 2) * q 3 := by simp [predFactor, cellBit]
      rw [hpf, h1mq_vals.1, h1mq_vals.2.1, h1mq_vals.2.2.1, hq_vals.2.2.2]
      change _ = (((nR - (R 0 + R 1)) * (nR - (R 0 + R 2)) * (nR - (R 0 + R 3)) * (R 0 + R 4) : ℕ) : ℝ) / (nR : ℝ) ^ 4
      simp only [Nat.cast_mul]; ring
    · change predFactor q 0 5 * predFactor q 1 5 * predFactor q 2 5 * predFactor q 3 5 = (N_cell R 5 : ℝ) / (nR : ℝ) ^ 4
      have hpf : predFactor q 0 5 * predFactor q 1 5 * predFactor q 2 5 * predFactor q 3 5 =
          (1 - q 0) * (1 - q 1) * (1 - q 2) * (1 - q 3) := by simp [predFactor, cellBit]
      rw [hpf, h1mq_vals.1, h1mq_vals.2.1, h1mq_vals.2.2.1, h1mq_vals.2.2.2]
      change _ = (((nR - (R 0 + R 1)) * (nR - (R 0 + R 2)) * (nR - (R 0 + R 3)) * (nR - (R 0 + R 4)) : ℕ) : ℝ) / (nR : ℝ) ^ 4
      simp only [Nat.cast_mul]; ring
  have hwg_le_ρ : ∀ c : Fin 6, w c * geomPred q c ≤ ρ c := by
    intro c
    have hpow : (w c * geomPred q c) ^ 4 ≤ (ρ c) ^ 4 := by
      rw [mul_pow, hgeom4 c]; simp only [ρ, div_pow]; rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hwit c) (by positivity)
    by_contra hgt
    have hlt : ρ c < w c * geomPred q c := lt_of_not_ge hgt
    have : (ρ c) ^ 4 < (w c * geomPred q c) ^ 4 := pow_lt_pow_left₀ hlt (hρ_pos c).le (by norm_num)
    linarith
  intro r hr
  set S : ℝ := ∑ c : Fin 6, w c * geomPred r c
  have hS_pos : 0 < S := by
    have h0 : 0 < w 0 * geomPred r 0 := mul_pos (hw 0) (geomPred_pos hr 0)
    have hle : w 0 * geomPred r 0 ≤ S :=
      Finset.single_le_sum (fun c _ => mul_nonneg (hw c).le (geomPred_pos hr c).le) (Finset.mem_univ 0)
    linarith
  let P : Fin 6 → ℝ := fun c => w c * geomPred r c / S
  have hP_pos : ∀ c, 0 < P c := fun c => div_pos (mul_pos (hw c) (geomPred_pos hr c)) hS_pos
  have hP_sum : ∑ c : Fin 6, P c = 1 := by
    simp only [P, ← Finset.sum_div]; exact div_self hS_pos.ne'
  have hbit_ineq : ∀ k : Fin 4,
      ∑ c : Fin 6, P c * Real.log (predFactor r k c / predFactor q k c) ≤
        ∑ c : Fin 6, P c * Real.log (P c / ρ c) := by
    intro k
    have hgrp := FinDist.log_sum_grouped (α := Fin 6) (β := Bool) P ρ (cellBit k)
      (fun c => (hP_pos c).le) hρ_pos
    set pf := ∑ c : Fin 6, if cellBit k c = false then P c else 0
    set pt := ∑ c : Fin 6, if cellBit k c = true then P c else 0
    have hpf_pos : 0 < pf := by
      have h0 : P 0 ≤ pf := by
        calc P 0 = (if cellBit k 0 = false then P 0 else 0) := by simp [cellBit]
          _ ≤ pf := Finset.single_le_sum (f := fun c => if cellBit k c = false then P c else 0)
            (fun c _ => by split_ifs; exact (hP_pos c).le; exact le_rfl) (Finset.mem_univ 0)
      linarith [hP_pos 0]
    have hpt_pos : 0 < pt := by
      have hcb5 : cellBit k 5 = true := by fin_cases k <;> decide
      have h5 : P 5 ≤ pt := by
        calc P 5 = (if cellBit k 5 = true then P 5 else 0) := by simp [hcb5]
          _ ≤ pt := Finset.single_le_sum (f := fun c => if cellBit k c = true then P c else 0)
            (fun c _ => by split_ifs; exact (hP_pos c).le; exact le_rfl) (Finset.mem_univ 5)
      linarith [hP_pos 5]
    have hpf_pt : pf + pt = 1 := by
      rw [← hP_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => by cases cellBit k c <;> simp
    have hρt : (∑ c : Fin 6, if cellBit k c = true then ρ c else 0) = 1 - q k := by
      have : q k + (∑ c : Fin 6, if cellBit k c = true then ρ c else 0) = ∑ c : Fin 6, ρ c := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ => by cases cellBit k c <;> simp
      linarith [hρ_sum]
    have hgrp' : pf * Real.log (pf / q k) + pt * Real.log (pt / (1 - q k)) ≤
        ∑ c : Fin 6, P c * Real.log (P c / ρ c) := by
      rw [Fintype.sum_bool] at hgrp
      have hRHS_eq : (∑ c : Fin 6, if P c = 0 then 0 else P c * Real.log (P c / ρ c)) =
          ∑ c : Fin 6, P c * Real.log (P c / ρ c) :=
        Finset.sum_congr rfl fun c _ => by simp [(hP_pos c).ne']
      change (if pt = 0 then 0 else pt * Real.log (pt / (∑ c : Fin 6, if cellBit k c = true then ρ c else 0))) +
          (if pf = 0 then 0 else pf * Real.log (pf / q k)) ≤
          (∑ c : Fin 6, if P c = 0 then 0 else P c * Real.log (P c / ρ c)) at hgrp
      simp only [hpf_pos.ne', hpt_pos.ne', ↓reduceIte, hRHS_eq, hρt] at hgrp
      linarith
    have hkl_r : 0 ≤ pf * Real.log (pf / r k) + pt * Real.log (pt / (1 - r k)) := by
      have h1r : 0 < 1 - r k := by linarith [(hr k).2]
      have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hr k).1 hpf_pos)) hpf_pos.le
      have h2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos h1r hpt_pos)) hpt_pos.le
      have he1 : pf * (r k / pf - 1) = r k - pf := by field_simp [hpf_pos.ne']
      have he2 : pt * ((1 - r k) / pt - 1) = (1 - r k) - pt := by field_simp [hpt_pos.ne']
      rw [Real.log_div (hr k).1.ne' hpf_pos.ne'] at h1
      rw [Real.log_div h1r.ne' hpt_pos.ne'] at h2
      rw [Real.log_div hpf_pos.ne' (hr k).1.ne', Real.log_div hpt_pos.ne' h1r.ne']
      linarith
    have hLHS_eq : ∑ c : Fin 6, P c * Real.log (predFactor r k c / predFactor q k c) =
        pf * Real.log (r k / q k) + pt * Real.log ((1 - r k) / (1 - q k)) := by
      simp only [pf, pt, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => by
        unfold predFactor; cases cellBit k c <;> simp
    rw [hLHS_eq]
    have h1q : 0 < 1 - q k := by linarith [(hq_bounds k).2]
    have h1r : 0 < 1 - r k := by linarith [(hr k).2]
    have hdiff : pf * Real.log (pf / q k) + pt * Real.log (pt / (1 - q k)) -
        (pf * Real.log (pf / r k) + pt * Real.log (pt / (1 - r k))) =
        pf * Real.log (r k / q k) + pt * Real.log ((1 - r k) / (1 - q k)) := by
      rw [Real.log_div hpf_pos.ne' (hq_bounds k).1.ne', Real.log_div hpt_pos.ne' h1q.ne',
          Real.log_div hpf_pos.ne' (hr k).1.ne', Real.log_div hpt_pos.ne' h1r.ne',
          Real.log_div (hr k).1.ne' (hq_bounds k).1.ne', Real.log_div h1r.ne' h1q.ne']
      ring
    linarith
  have havg : ∑ c : Fin 6, P c * Real.log (geomPred r c / geomPred q c) ≤
      ∑ c : Fin 6, P c * Real.log (P c / ρ c) := by
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun k _ => hbit_ineq k
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hsum
    have hL : ∑ k : Fin 4, ∑ c : Fin 6, P c * Real.log (predFactor r k c / predFactor q k c) =
        4 * ∑ c : Fin 6, P c * Real.log (geomPred r c / geomPred q c) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Real.log_div (geomPred_pos hr c).ne' (geomPred_pos hq_bounds c).ne',
          log_geomPred_eq (fun k => predFactor_pos hr k c),
          log_geomPred_eq (fun k => predFactor_pos hq_bounds k c)]
      have hterm : ∀ k : Fin 4, P c * Real.log (predFactor r k c / predFactor q k c) =
          P c * Real.log (predFactor r k c) - P c * Real.log (predFactor q k c) := fun k => by
        rw [Real.log_div (predFactor_pos hr k c).ne' (predFactor_pos hq_bounds k c).ne']; ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    linarith
  have hlogS : Real.log S ≤ ∑ c : Fin 6, P c * Real.log (w c * geomPred q c / ρ c) := by
    have hdiff : ∑ c : Fin 6, P c * Real.log (P c / ρ c) -
        ∑ c : Fin 6, P c * Real.log (geomPred r c / geomPred q c) =
        (∑ c : Fin 6, P c * Real.log (w c * geomPred q c / ρ c)) - Real.log S := by
      rw [← Finset.sum_sub_distrib]
      have h1 : ∀ c : Fin 6, P c * Real.log (P c / ρ c) - P c * Real.log (geomPred r c / geomPred q c) =
          P c * Real.log (w c * geomPred q c / ρ c) - P c * Real.log S := by
        intro c
        have hPeq : P c = w c * geomPred r c / S := rfl
        rw [Real.log_div (hP_pos c).ne' (hρ_pos c).ne',
            Real.log_div (geomPred_pos hr c).ne' (geomPred_pos hq_bounds c).ne',
            Real.log_div (mul_pos (hw c) (geomPred_pos hq_bounds c)).ne' (hρ_pos c).ne',
            Real.log_mul (hw c).ne' (geomPred_pos hq_bounds c).ne']
        conv_lhs => rw [hPeq]
        rw [Real.log_div (mul_pos (hw c) (geomPred_pos hr c)).ne' hS_pos.ne',
            Real.log_mul (hw c).ne' (geomPred_pos hr c).ne', ← hPeq]
        ring
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, hP_sum, one_mul]
    linarith
  have hnonpos : ∑ c : Fin 6, P c * Real.log (w c * geomPred q c / ρ c) ≤ 0 := by
    refine Finset.sum_nonpos fun c _ => ?_
    refine mul_nonpos_of_nonneg_of_nonpos (hP_pos c).le ?_
    exact Real.log_nonpos (div_nonneg (mul_nonneg (hw c).le (geomPred_pos hq_bounds c).le) (hρ_pos c).le)
      ((div_le_one (hρ_pos c)).mpr (hwg_le_ρ c))
  by_contra hgt
  have h1S : 1 < S := lt_of_not_ge hgt
  linarith [Real.log_pos h1S]

lemma PredBound.symm {t v : Fin 4 → ℝ} (h : PredBound t v) : PredBound v t := by
  intro r hr
  let r' : Fin 4 → ℝ := fun k => match k.val with
    | 0 => r 0 | 1 => r 2 | 2 => r 1 | _ => r 3
  have hr' : ∀ k, 0 < r' k ∧ r' k < 1 := fun k => by fin_cases k <;> exact hr _
  have hle := h r' hr'
  have heq : ∑ c : Fin 6, B_cell v t c * geomPred r c =
      ∑ c : Fin 6, B_cell t v c * geomPred r' c := by
    have hg0 : geomPred r 0 = geomPred r' 0 := by
      unfold geomPred; congr 1; simp [Fin.prod_univ_four, predFactor, cellBit, r', -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    have hg1 : geomPred r 1 = geomPred r' 1 := by
      unfold geomPred; congr 1; simp [Fin.prod_univ_four, predFactor, cellBit, r', -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    have hg2 : geomPred r 2 = geomPred r' 3 := by
      unfold geomPred; congr 1; simp [Fin.prod_univ_four, predFactor, cellBit, r', -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    have hg3 : geomPred r 3 = geomPred r' 2 := by
      unfold geomPred; congr 1; simp [Fin.prod_univ_four, predFactor, cellBit, r', -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    have hg4 : geomPred r 4 = geomPred r' 4 := by
      unfold geomPred; congr 1; simp [Fin.prod_univ_four, predFactor, cellBit, r', -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    have hg5 : geomPred r 5 = geomPred r' 5 := by
      unfold geomPred; congr 1; simp [Fin.prod_univ_four, predFactor, cellBit, r', -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    simp [Fin.sum_univ_six, B_cell, hg0, hg1, hg2, hg3, hg4, hg5]; ring
  linarith

lemma PredBound.swapLeft {t v : Fin 4 → ℝ} (h : PredBound t v) : PredBound (swapMid t) v := by
  intro r hr
  let r' : Fin 4 → ℝ := fun k => match k.val with
    | 0 => r 2 | 1 => r 3 | 2 => r 0 | _ => r 1
  have hr' : ∀ k, 0 < r' k ∧ r' k < 1 := fun k => by fin_cases k <;> exact hr _
  have hle := h r' hr'
  have heq : ∑ c : Fin 6, B_cell (swapMid t) v c * geomPred r c =
      ∑ c : Fin 6, B_cell t v c * geomPred r' c := by
    have hg0 : geomPred r 0 = geomPred r' 0 := by
      unfold geomPred; congr 1; simp [Fin.prod_univ_four, predFactor, cellBit, r']; ring
    have hg1 : geomPred r 1 = geomPred r' 3 := by
      unfold geomPred; congr 1; simp [Fin.prod_univ_four, predFactor, cellBit, r']; ring
    have hg2 : geomPred r 2 = geomPred r' 4 := by
      unfold geomPred; congr 1; simp [Fin.prod_univ_four, predFactor, cellBit, r']; ring
    have hg3 : geomPred r 3 = geomPred r' 1 := by
      unfold geomPred; congr 1; simp [Fin.prod_univ_four, predFactor, cellBit, r']; ring
    have hg4 : geomPred r 4 = geomPred r' 2 := by
      unfold geomPred; congr 1; simp [Fin.prod_univ_four, predFactor, cellBit, r']; ring
    have hg5 : geomPred r 5 = geomPred r' 5 := by
      unfold geomPred; congr 1; simp [Fin.prod_univ_four, predFactor, cellBit, r']; ring
    simp [Fin.sum_univ_six, B_cell, swapMid, hg0, hg1, hg2, hg3, hg4, hg5]; ring
  linarith

/-- `PredBound t v` implies `TableBound_support t v` for ANY nonnegative vectors `t, v`. -/
theorem PredBound_imp_TableBound_support {t v : Fin 4 → ℝ}
    (ht : ∀ s, 0 ≤ t s) (hv : ∀ s, 0 ≤ v s) (hP : PredBound t v) : TableBound_support t v := by
  intro J hcompat hsupp
  let q : Fin 4 → ℝ := fun k => (J.map (fun p => crossBit k p.1 p.2)).p false
  have hq : ∀ k, 0 ≤ q k ∧ q k ≤ 1 := fun k => ⟨(J.map _).nonneg false, (J.map _).le_one false⟩
  have hsum_q : ∑ c : Fin 6, B_cell t v c * geomPred q c ≤ 1 := by
    let rε : ℝ → Fin 4 → ℝ := fun ε k => (1 - ε) * q k + ε * (1 / 2)
    let F : ℝ → ℝ := fun ε => ∑ c : Fin 6, B_cell t v c * geomPred (rε ε) c
    have hF_cont : Continuous F := by
      have hterm_cont : ∀ c : Fin 6, Continuous (fun ε => B_cell t v c * geomPred (rε ε) c) := by
        intro c
        refine continuous_const.mul ?_
        unfold geomPred
        refine Continuous.rpow_const ?_ (fun _ => Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 4))
        simp only [Fin.prod_univ_four]
        have hf : ∀ k : Fin 4, Continuous (fun ε => predFactor (rε ε) k c) := by
          intro k; unfold predFactor rε; split_ifs <;> fun_prop
        exact (((hf 0).mul (hf 1)).mul (hf 2)).mul (hf 3)
      have hF_eq : F = fun ε =>
          B_cell t v 0 * geomPred (rε ε) 0 + B_cell t v 1 * geomPred (rε ε) 1 +
          B_cell t v 2 * geomPred (rε ε) 2 + B_cell t v 3 * geomPred (rε ε) 3 +
          B_cell t v 4 * geomPred (rε ε) 4 + B_cell t v 5 * geomPred (rε ε) 5 := by
        funext ε; simp only [F, Fin.sum_univ_six]
      rw [hF_eq]
      exact (((((hterm_cont 0).add (hterm_cont 1)).add (hterm_cont 2)).add
        (hterm_cont 3)).add (hterm_cont 4)).add (hterm_cont 5)
    have hF0 : F 0 = ∑ c : Fin 6, B_cell t v c * geomPred q c := by simp [F, rε]
    rw [← hF0]
    have hle_pos : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, F ε ≤ 1 := by
      intro ε hε; apply hP (rε ε); intro k; rcases hq k with ⟨h0, h1⟩
      dsimp only [rε]; constructor <;> nlinarith [hε.1, hε.2]
    have htend : Filter.Tendsto (fun n : ℕ => F (1 / ((n : ℝ) + 2))) Filter.atTop (nhds (F 0)) := by
      have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
        have hcomp := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (Filter.tendsto_add_atTop_nat 1)
        have heq : ((fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) ∘ fun a : ℕ => a + 1) =
            fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2) := by
          funext n; simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
        rwa [heq] at hcomp
      exact (hF_cont.continuousAt.tendsto).comp h0
    refine le_of_tendsto htend (Filter.Eventually.of_forall fun n => hle_pos _ ?_)
    exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  have hfac_pos : ∀ p : Fin 4 × Fin 4, 0 < J.p p → ∀ k : Fin 4, 0 < predFactor q k (cellOf p) := by
    intro p hJp k
    have hc : isCompat p.1 p.2 = true := by
      by_contra h; linarith [hcompat p (Bool.eq_false_iff.mpr h)]
    have hbit := cellBit_cellOf hc k
    unfold predFactor
    split_ifs with hcb
    · have hcross : crossBit k p.1 p.2 = false := by rw [hbit, hcb]
      have hle : J.p p ≤ q k := by
        calc J.p p = (if crossBit k p.1 p.2 = false then J.p p else 0) := by simp [hcross]
          _ ≤ ∑ p' : Fin 4 × Fin 4, if crossBit k p'.1 p'.2 = false then J.p p' else 0 :=
            Finset.single_le_sum (f := fun p' => if crossBit k p'.1 p'.2 = false then J.p p' else 0)
              (fun p' _ => by split_ifs; exact J.nonneg p'; exact le_rfl) (Finset.mem_univ p)
      linarith
    · have hcb_t : cellBit k (cellOf p) = true := Bool.eq_true_of_not_eq_false hcb
      have hcross : crossBit k p.1 p.2 = true := by rw [hbit, hcb_t]
      have h1mq : 1 - q k = (J.map (fun p => crossBit k p.1 p.2)).p true := by
        have htot := (J.map (fun p => crossBit k p.1 p.2)).sum_eq_one
        simp only [Fintype.sum_bool, add_comm] at htot; linarith
      have hle : J.p p ≤ 1 - q k := by
        rw [h1mq]
        calc J.p p = (if crossBit k p.1 p.2 = true then J.p p else 0) := by simp [hcross]
          _ ≤ ∑ p' : Fin 4 × Fin 4, if crossBit k p'.1 p'.2 = true then J.p p' else 0 :=
            Finset.single_le_sum (f := fun p' => if crossBit k p'.1 p'.2 = true then J.p p' else 0)
              (fun p' _ => by split_ifs; exact J.nonneg p'; exact le_rfl) (Finset.mem_univ p)
      linarith
  have hW_eq : W_table J =
      -∑ p : Fin 4 × Fin 4, if J.p p = 0 then 0 else J.p p * Real.log (geomPred q (cellOf p)) := by
    unfold W_table
    have hk_eq : ∀ k : Fin 4,
        J.H (fun p => crossBit k p.1 p.2) =
        -∑ p : Fin 4 × Fin 4, if J.p p = 0 then 0 else J.p p * Real.log (predFactor q k (cellOf p)) := by
      intro k
      rw [FinDist.H, FinDist.ent_bool, binEnt_eq]
      have h1mq : 1 - q k = (J.map (fun p => crossBit k p.1 p.2)).p true := by
        have htot := (J.map (fun p => crossBit k p.1 p.2)).sum_eq_one
        simp only [Fintype.sum_bool, add_comm] at htot; linarith
      change -q k * Real.log (q k) - (1 - q k) * Real.log (1 - q k) = _
      have hq_def : q k = ∑ p : Fin 4 × Fin 4, if crossBit k p.1 p.2 = false then J.p p else 0 := rfl
      have h1_def : 1 - q k = ∑ p : Fin 4 × Fin 4, if crossBit k p.1 p.2 = true then J.p p else 0 := by
        rw [h1mq]; rfl
      have hL_rew : -q k * Real.log (q k) - (1 - q k) * Real.log (1 - q k) =
          -(∑ p : Fin 4 × Fin 4, if crossBit k p.1 p.2 = false then J.p p else 0) * Real.log (q k) -
          (∑ p : Fin 4 × Fin 4, if crossBit k p.1 p.2 = true then J.p p else 0) * Real.log (1 - q k) :=
        congrArg₂ (· - ·) (congrArg (· * Real.log (q k)) (congrArg Neg.neg hq_def))
          (congrArg (· * Real.log (1 - q k)) h1_def)
      rw [hL_rew, neg_mul, Finset.sum_mul, Finset.sum_mul,
          ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hJp : J.p p = 0
      · simp [hJp]
      · have hc : isCompat p.1 p.2 = true := by
          by_contra h; exact hJp (hcompat p (Bool.eq_false_iff.mpr h))
        simp only [cellBit_cellOf hc k]; unfold predFactor
        cases cellBit k (cellOf p) <;> simp [hJp]
    simp_rw [hk_eq, Finset.sum_neg_distrib, mul_neg]
    congr 1; rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hJp : J.p p = 0
    · simp [hJp]
    · have hpos : 0 < J.p p := lt_of_le_of_ne (J.nonneg p) (Ne.symm hJp)
      simp only [hJp, ↓reduceIte]
      rw [log_geomPred_eq (hfac_pos p hpos), Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
  have hpt : ∀ p : Fin 4 × Fin 4,
      (if J.p p = 0 then 0 else J.p p * Real.log (t p.1 * v p.2 * geomPred q (cellOf p) / J.p p)) ≤
      (if isCompat p.1 p.2 = true then t p.1 * v p.2 * geomPred q (cellOf p) else 0) - J.p p := by
    intro p
    by_cases hJp : J.p p = 0
    · simp only [hJp, ↓reduceIte, sub_zero]
      split_ifs
      · exact mul_nonneg (mul_nonneg (ht p.1) (hv p.2)) (geomPred_nonneg hq _)
      · exact le_rfl
    · have hpos : 0 < J.p p := lt_of_le_of_ne (J.nonneg p) (Ne.symm hJp)
      have hc : isCompat p.1 p.2 = true := by
        by_contra h; exact hJp (hcompat p (Bool.eq_false_iff.mpr h))
      rcases hsupp p hpos with ⟨htp, hvp⟩
      simp only [hJp, hc, ↓reduceIte]
      have hg : 0 < geomPred q (cellOf p) :=
        Real.rpow_pos_of_pos (Finset.prod_pos fun k _ => hfac_pos p hpos k) _
      have harg : 0 < t p.1 * v p.2 * geomPred q (cellOf p) / J.p p :=
        div_pos (mul_pos (mul_pos htp hvp) hg) hpos
      have hlog := Real.log_le_sub_one_of_pos harg
      have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
      have hR : J.p p * (t p.1 * v p.2 * geomPred q (cellOf p) / J.p p - 1) =
          t p.1 * v p.2 * geomPred q (cellOf p) - J.p p := by field_simp [hpos.ne']
      linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun p _ => hpt p
  have hRHS_eq : ∑ p : Fin 4 × Fin 4,
      ((if isCompat p.1 p.2 = true then t p.1 * v p.2 * geomPred q (cellOf p) else 0) - J.p p) =
      (∑ c : Fin 6, B_cell t v c * geomPred q c) - 1 := by
    rw [Finset.sum_sub_distrib, J.sum_eq_one]; congr 1
    have hsplit : ∀ p : Fin 4 × Fin 4,
        (if isCompat p.1 p.2 = true then t p.1 * v p.2 * geomPred q (cellOf p) else 0) =
        ∑ c : Fin 6, if isCompat p.1 p.2 = true ∧ cellOf p = c then
          t p.1 * v p.2 * geomPred q c else 0 := by
      intro p
      by_cases hc : isCompat p.1 p.2 = true
      · simp only [hc, true_and, ↓reduceIte]
        have : ∀ c : Fin 6, (if cellOf p = c then t p.1 * v p.2 * geomPred q c else 0) =
            if c = cellOf p then t p.1 * v p.2 * geomPred q (cellOf p) else 0 := by
          intro c; by_cases h : c = cellOf p
          · subst h; simp
          · simp [h, Ne.symm h]
        simp_rw [this]; simp
      · simp [hc]
    simp_rw [hsplit]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [B_cell_eq_sum t v c, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
  have hLHS_eq : ∑ p : Fin 4 × Fin 4,
      (if J.p p = 0 then 0 else J.p p * Real.log (t p.1 * v p.2 * geomPred q (cellOf p) / J.p p)) =
      (∑ p : Fin 4 × Fin 4, if J.p p = 0 then 0 else J.p p * Real.log (t p.1 * v p.2)) -
      W_table J + J.ent := by
    rw [hW_eq, FinDist.ent]
    have hsplit : ∀ p : Fin 4 × Fin 4,
        (if J.p p = 0 then 0 else J.p p * Real.log (t p.1 * v p.2 * geomPred q (cellOf p) / J.p p)) =
        (if J.p p = 0 then 0 else J.p p * Real.log (t p.1 * v p.2)) +
        (if J.p p = 0 then 0 else J.p p * Real.log (geomPred q (cellOf p))) +
        Real.negMulLog (J.p p) := by
      intro p
      by_cases hJp : J.p p = 0
      · simp [hJp]
      · have hpos : 0 < J.p p := lt_of_le_of_ne (J.nonneg p) (Ne.symm hJp)
        rcases hsupp p hpos with ⟨htp, hvp⟩
        have htv : 0 < t p.1 * v p.2 := mul_pos htp hvp
        have hg : 0 < geomPred q (cellOf p) :=
          Real.rpow_pos_of_pos (Finset.prod_pos fun k _ => hfac_pos p hpos k) _
        simp only [hJp, ↓reduceIte]
        rw [Real.log_div (mul_pos htv hg).ne' hpos.ne', Real.log_mul htv.ne' hg.ne', Real.negMulLog]
        ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    ring
  linarith

/-! ### 2. Stage-2 Secondary Admissibility (`SecParams`, Section 5) -/

/-- Reference tail vector `t(ρ) = (ρ, ρ, 1 - 2ρ)` indexed on `Fin 4` (0 at index 0). -/
def tTail (ρ : ℝ) (s : Fin 4) : ℝ :=
  match s.val with
  | 0 => 0
  | 1 => ρ
  | 2 => ρ
  | _ => 1 - 2 * ρ

/-- Special projected tail parameter `v_* = ρ / (1 + ρ)`. -/
noncomputable def vStar (ρ : ℝ) : ℝ := ρ / (1 + ρ)

/-- Special 3-state tail `T_*(ρ) = (v_*, v_*, 1 - 2 v_*)` indexed on `Fin 4` (0 at index 0). -/
noncomputable def TStar (ρ : ℝ) (s : Fin 4) : ℝ :=
  let v := vStar ρ
  match s.val with
  | 0 => 0
  | 1 => v
  | 2 => v
  | _ => 1 - 2 * v

/-- Generic 4-vector `(A₀, C₀ R₁, C₀ R₂, C₀ R₃)` from a 3-state law `R : Fin 3 → ℝ`. -/
def genVec (A₀ C₀ : ℝ) (R : Fin 3 → ℝ) (s : Fin 4) : ℝ :=
  match s.val with
  | 0 => A₀
  | 1 => C₀ * R 0
  | 2 => C₀ * R 1
  | _ => C₀ * R 2

/-- Special 4-vector `(A₁, C₁ v_*, C₁ v_*, C₁ (1 - 2 v_*))`. -/
noncomputable def specVec (A₁ C₁ ρ : ℝ) (s : Fin 4) : ℝ :=
  match s.val with
  | 0 => A₁
  | _ => C₁ * TStar ρ s

/-- Certified Stage-2 secondary parameters for an H-mode band. -/
structure SecParams where
  A₀ : ℝ
  C₀ : ℝ
  A₁ : ℝ
  C₁ : ℝ
  ρ : ℝ
  hA₀ : 0 < A₀
  hC₀ : 0 < C₀
  hA₁ : 0 < A₁
  hC₁ : 0 < C₁
  hρ0 : 0 < ρ
  hρ1 : ρ < 1 / 2
  hAC0 : A₀ ^ 8 + C₀ ^ 8 ≤ 1
  hCC : C₀ * C₁ ≤ 1
  hMix : PredBound (genVec A₀ C₀ ![1, 0, 0]) (specVec A₁ C₁ ρ)
  hSpec : PredBound (specVec A₁ C₁ ρ) (specVec A₁ C₁ ρ)

namespace SecParams

variable (sec : SecParams)

lemma vStar_bounds : 0 < vStar sec.ρ ∧ vStar sec.ρ < 1 / 2 := by
  unfold vStar
  have h1 : 0 < 1 + sec.ρ := by linarith [sec.hρ0]
  refine ⟨div_pos sec.hρ0 h1, ?_⟩
  rw [div_lt_iff₀ h1]; linarith [sec.hρ1]

lemma TStar_pos {s : Fin 4} (hs : s ≠ 0) : 0 < TStar sec.ρ s := by
  have hv := sec.vStar_bounds
  fin_cases s
  · exact absurd rfl hs
  · exact hv.1
  · exact hv.1
  · change 0 < 1 - 2 * vStar sec.ρ; linarith [hv.2]

lemma specVec_pos (s : Fin 4) : 0 < specVec sec.A₁ sec.C₁ sec.ρ s := by
  have hv := sec.vStar_bounds
  fin_cases s <;> simp only [specVec, TStar]
  · exact sec.hA₁
  · exact mul_pos sec.hC₁ hv.1
  · exact mul_pos sec.hC₁ hv.1
  · exact mul_pos sec.hC₁ (by linarith [hv.2])

lemma A₀_le_one : sec.A₀ ≤ 1 := by
  by_contra hgt
  have h1 : 1 < sec.A₀ := lt_of_not_ge hgt
  have hpow : 1 < sec.A₀ ^ 8 := one_lt_pow₀ h1 (by norm_num)
  have hC : 0 ≤ sec.C₀ ^ 8 := by positivity
  linarith [sec.hAC0]

lemma A₁_le_one : sec.A₁ ≤ 1 := by
  have hle : ∀ n : ℕ, sec.A₁ ^ 2 * (1 - 1 / ((n : ℝ) + 2)) ≤ 1 := by
    intro n
    set ε : ℝ := 1 / ((n : ℝ) + 2)
    have hε0 : 0 < ε := by positivity
    have hε1 : ε < 1 := (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    let r : Fin 4 → ℝ := fun _ => 1 - ε
    have hr : ∀ k, 0 < r k ∧ r k < 1 := fun _ => ⟨by linarith, by linarith⟩
    have hPb := sec.hSpec r hr
    have hterm0 : B_cell (specVec sec.A₁ sec.C₁ sec.ρ) (specVec sec.A₁ sec.C₁ sec.ρ) 0 * geomPred r 0 ≤
        ∑ c : Fin 6, B_cell (specVec sec.A₁ sec.C₁ sec.ρ) (specVec sec.A₁ sec.C₁ sec.ρ) c * geomPred r c :=
      Finset.single_le_sum
        (fun c _ => mul_nonneg (B_cell_nonneg (fun s => (sec.specVec_pos s).le)
          (fun s => (sec.specVec_pos s).le) c) (geomPred_pos hr c).le) (Finset.mem_univ 0)
    have hg0 : geomPred r 0 = 1 - ε := by
      unfold geomPred
      have hp : (∏ k : Fin 4, predFactor r k 0) = (1 - ε) ^ 4 := by
        simp [predFactor, cellBit, r]
      rw [hp, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ 1 - ε)]
      norm_num
    have hB0 : B_cell (specVec sec.A₁ sec.C₁ sec.ρ) (specVec sec.A₁ sec.C₁ sec.ρ) 0 = sec.A₁ ^ 2 := by
      simp [B_cell, specVec, sq]
    rw [hB0, hg0] at hterm0
    linarith
  have htend : Filter.Tendsto (fun n : ℕ => sec.A₁ ^ 2 * (1 - 1 / ((n : ℝ) + 2))) Filter.atTop (nhds (sec.A₁ ^ 2)) := by
    have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
      have hcomp := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
      have heq : ((fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) ∘ fun a : ℕ => a + 1) =
          fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2) := by
        funext n; simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
      rwa [heq] at hcomp
    have h1 : Filter.Tendsto (fun n : ℕ => sec.A₁ ^ 2 * (1 - 1 / ((n : ℝ) + 2))) Filter.atTop (nhds (sec.A₁ ^ 2 * (1 - 0))) :=
      (tendsto_const_nhds (x := sec.A₁ ^ 2)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h0)
    simpa only [sub_zero, mul_one] using h1
  have hsq : sec.A₁ ^ 2 ≤ 1 := le_of_tendsto htend (Filter.Eventually.of_forall hle)
  nlinarith [sec.hA₁]

private lemma amgm4 {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (a * b * c * d) ^ ((1 : ℝ) / 4) ≤ (a + b + c + d) / 4 := by
  have hpow : ((a * b * c * d) ^ ((1 : ℝ) / 4)) ^ 4 ≤ ((a + b + c + d) / 4) ^ 4 := by
    have hnn : 0 ≤ a * b * c * d := by positivity
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
    norm_num
    have h1 : 4 * (a * b) ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg (a - b)]
    have h2 : 4 * (c * d) ≤ (c + d) ^ 2 := by nlinarith [sq_nonneg (c - d)]
    have h3 : 16 * (a * b * c * d) ≤ (a + b) ^ 2 * (c + d) ^ 2 := by
      have := mul_le_mul h1 h2 (by positivity) (by positivity); linarith
    have h4 : 4 * ((a + b) * (c + d)) ≤ (a + b + c + d) ^ 2 := by
      nlinarith [sq_nonneg ((a + b) - (c + d))]
    have h5 : 16 * ((a + b) ^ 2 * (c + d) ^ 2) ≤ (a + b + c + d) ^ 4 := by
      have := mul_le_mul h4 h4 (by positivity) (by positivity); linarith
    linarith
  by_contra hgt
  have hlt : (a + b + c + d) / 4 < (a * b * c * d) ^ ((1 : ℝ) / 4) := lt_of_not_ge hgt
  have : ((a + b + c + d) / 4) ^ 4 < ((a * b * c * d) ^ ((1 : ℝ) / 4)) ^ 4 :=
    pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
  linarith

/-- Case 1 (Generic × Generic): direct proof from Equation (4) and `A₀^8 + C₀^8 ≤ 1`. -/
lemma tableBound_gen_gen {R₁ R₂ : Fin 3 → ℝ}
    (hR₁ : (∀ j, 0 ≤ R₁ j) ∧ ∑ j, R₁ j = 1)
    (hR₂ : (∀ j, 0 ≤ R₂ j) ∧ ∑ j, R₂ j = 1) :
    TableBound_support (genVec sec.A₀ sec.C₀ R₁) (genVec sec.A₀ sec.C₀ R₂) := by
  intro J hcompat hsupp
  set z := J.p (0, 0)
  have hz0 : 0 ≤ z := J.nonneg (0, 0)
  have hz1 : z ≤ 1 := J.le_one (0, 0)
  have hW := W_table_ge_three_quarters_binEnt J hcompat
  have htail_kl : ∑ p : Fin 4 × Fin 4,
      (if p = (0, 0) ∨ J.p p = 0 then 0
       else J.p p * Real.log (genVec sec.A₀ sec.C₀ R₁ p.1 * genVec sec.A₀ sec.C₀ R₂ p.2 / J.p p)) ≤
      (1 - z) * Real.log (sec.C₀ ^ 2) + Real.negMulLog (1 - z) := by
    by_cases hz_one : 1 - z = 0
    · have htail0 : ∀ p : Fin 4 × Fin 4, p ≠ (0, 0) → J.p p = 0 := by
        intro p hp
        have hle : z + J.p p ≤ 1 := by
          have hsub : ({(0, 0), p} : Finset (Fin 4 × Fin 4)) ⊆ Finset.univ := Finset.subset_univ _
          have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => J.nonneg q)
          rw [Finset.sum_pair (Ne.symm hp), J.sum_eq_one] at hsum; exact hsum
        linarith [J.nonneg p]
      have hL : ∑ p : Fin 4 × Fin 4,
          (if p = (0, 0) ∨ J.p p = 0 then 0
           else J.p p * Real.log (genVec sec.A₀ sec.C₀ R₁ p.1 * genVec sec.A₀ sec.C₀ R₂ p.2 / J.p p)) = 0 :=
        Finset.sum_eq_zero fun p _ => by
          by_cases hp : p = (0, 0)
          · simp [hp]
          · simp [htail0 p hp]
      rw [hL, hz_one]; simp
    · have h1mz : 0 < 1 - z := lt_of_le_of_ne (by linarith) (Ne.symm hz_one)
      let tailR : Fin 4 × Fin 4 → ℝ := fun p =>
        match p.1.val, p.2.val with
        | 1, 1 => R₁ 0 * R₂ 0 | 1, 2 => R₁ 0 * R₂ 1 | 1, 3 => R₁ 0 * R₂ 2
        | 2, 1 => R₁ 1 * R₂ 0 | 2, 2 => R₁ 1 * R₂ 1 | 2, 3 => R₁ 1 * R₂ 2
        | 3, 1 => R₁ 2 * R₂ 0 | 3, 2 => R₁ 2 * R₂ 1 | 3, 3 => R₁ 2 * R₂ 2
        | _, _ => 0
      have htailR_sum : ∑ p : Fin 4 × Fin 4, tailR p = 1 := by
        rw [Fintype.sum_prod_type]
        simp only [Fin.sum_univ_four]
        change (0 + 0 + 0 + 0) + (0 + R₁ 0 * R₂ 0 + R₁ 0 * R₂ 1 + R₁ 0 * R₂ 2) +
               (0 + R₁ 1 * R₂ 0 + R₁ 1 * R₂ 1 + R₁ 1 * R₂ 2) +
               (0 + R₁ 2 * R₂ 0 + R₁ 2 * R₂ 1 + R₁ 2 * R₂ 2) = 1
        have h1 := hR₁.2; have h2 := hR₂.2
        simp only [Fin.sum_univ_three] at h1 h2
        nlinarith
      have htailR_nn : ∀ p, 0 ≤ tailR p := by
        intro ⟨a, b⟩
        fin_cases a <;> fin_cases b <;> simp only [tailR] <;>
          first | exact le_rfl | exact mul_nonneg (hR₁.1 _) (hR₂.1 _)
      have hgen_eq : ∀ p : Fin 4 × Fin 4, p ≠ (0, 0) → isCompat p.1 p.2 = true →
          genVec sec.A₀ sec.C₀ R₁ p.1 * genVec sec.A₀ sec.C₀ R₂ p.2 = sec.C₀ ^ 2 * tailR p := by
        intro ⟨a, b⟩ hp hc
        fin_cases a <;> fin_cases b <;> simp_all [isCompat, genVec, tailR] <;> ring
      have hJ_tail_sum : ∑ p : Fin 4 × Fin 4, (if p = (0, 0) then 0 else J.p p) = 1 - z := by
        have := J.sum_eq_one
        have h0 : z = ∑ p : Fin 4 × Fin 4, if p = (0, 0) then J.p p else 0 := by simp [z]
        have hsplit : ∑ p : Fin 4 × Fin 4, J.p p =
            z + ∑ p : Fin 4 × Fin 4, (if p = (0, 0) then 0 else J.p p) := by
          rw [h0, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ => by by_cases h : p = (0, 0) <;> simp [h]
        linarith
      have hkl0 : ∑ p : Fin 4 × Fin 4,
          (if p = (0, 0) ∨ J.p p = 0 then 0 else J.p p * Real.log ((1 - z) * tailR p / J.p p)) ≤ 0 := by
        have hpt : ∀ p : Fin 4 × Fin 4,
            (if p = (0, 0) ∨ J.p p = 0 then 0 else J.p p * Real.log ((1 - z) * tailR p / J.p p)) ≤
            (1 - z) * tailR p - (if p = (0, 0) then 0 else J.p p) := by
          intro p
          by_cases hcond : p = (0, 0) ∨ J.p p = 0
          · rcases hcond with rfl | hJp
            · simp only [true_or, ↓reduceIte, sub_zero]; exact mul_nonneg h1mz.le (htailR_nn (0, 0))
            · simp only [hJp, or_true, ↓reduceIte]
              split_ifs
              · simp [mul_nonneg h1mz.le (htailR_nn p)]
              · rw [sub_zero]; exact mul_nonneg h1mz.le (htailR_nn p)
          · push Not at hcond
            rcases hcond with ⟨hp, hJp⟩
            have hpos : 0 < J.p p := lt_of_le_of_ne (J.nonneg p) (Ne.symm hJp)
            have hc : isCompat p.1 p.2 = true := by
              by_contra h; exact hJp (hcompat p (Bool.eq_false_iff.mpr h))
            rcases hsupp p hpos with ⟨hu, hv⟩
            have htR_pos : 0 < tailR p := by
              have hprod : 0 < sec.C₀ ^ 2 * tailR p := by rw [← hgen_eq p hp hc]; exact mul_pos hu hv
              exact (mul_pos_iff_of_pos_left (pow_pos sec.hC₀ 2)).mp hprod
            have hlog := Real.log_le_sub_one_of_pos (div_pos (mul_pos h1mz htR_pos) hpos)
            have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
            have hR : J.p p * ((1 - z) * tailR p / J.p p - 1) = (1 - z) * tailR p - J.p p := by
              field_simp [hpos.ne']
            simp only [hp, hJp, or_self, ↓reduceIte]; linarith
        calc ∑ p, (if p = (0, 0) ∨ J.p p = 0 then 0 else J.p p * Real.log ((1 - z) * tailR p / J.p p))
            ≤ ∑ p, ((1 - z) * tailR p - (if p = (0, 0) then 0 else J.p p)) :=
              Finset.sum_le_sum fun p _ => hpt p
          _ = (1 - z) * (∑ p, tailR p) - (1 - z) := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hJ_tail_sum]
          _ = 0 := by rw [htailR_sum]; ring
      have hexp : ∑ p : Fin 4 × Fin 4,
          (if p = (0, 0) ∨ J.p p = 0 then 0
           else J.p p * Real.log (genVec sec.A₀ sec.C₀ R₁ p.1 * genVec sec.A₀ sec.C₀ R₂ p.2 / J.p p)) =
          (∑ p : Fin 4 × Fin 4,
            if p = (0, 0) ∨ J.p p = 0 then 0 else J.p p * Real.log ((1 - z) * tailR p / J.p p)) +
          (1 - z) * Real.log (sec.C₀ ^ 2) + Real.negMulLog (1 - z) := by
        have hstep : ∀ p : Fin 4 × Fin 4,
            (if p = (0, 0) ∨ J.p p = 0 then 0
             else J.p p * Real.log (genVec sec.A₀ sec.C₀ R₁ p.1 * genVec sec.A₀ sec.C₀ R₂ p.2 / J.p p)) =
            (if p = (0, 0) ∨ J.p p = 0 then 0 else J.p p * Real.log ((1 - z) * tailR p / J.p p)) +
            (if p = (0, 0) then 0 else J.p p) * (Real.log (sec.C₀ ^ 2) - Real.log (1 - z)) := by
          intro p
          by_cases hcond : p = (0, 0) ∨ J.p p = 0
          · rcases hcond with rfl | hJp
            · simp
            · simp [hJp]
          · push Not at hcond; rcases hcond with ⟨hp, hJp⟩
            have hpos : 0 < J.p p := lt_of_le_of_ne (J.nonneg p) (Ne.symm hJp)
            have hc : isCompat p.1 p.2 = true := by
              by_contra h; exact hJp (hcompat p (Bool.eq_false_iff.mpr h))
            rcases hsupp p hpos with ⟨hu, hv⟩
            have htR_pos : 0 < tailR p := by
              have hprod : 0 < sec.C₀ ^ 2 * tailR p := by rw [← hgen_eq p hp hc]; exact mul_pos hu hv
              exact (mul_pos_iff_of_pos_left (pow_pos sec.hC₀ 2)).mp hprod
            simp only [hp, hJp, or_self, ↓reduceIte]
            rw [hgen_eq p hp hc,
                Real.log_div (mul_pos (pow_pos sec.hC₀ 2) htR_pos).ne' hpos.ne',
                Real.log_mul (pow_pos sec.hC₀ 2).ne' htR_pos.ne',
                Real.log_div (mul_pos h1mz htR_pos).ne' hpos.ne',
                Real.log_mul h1mz.ne' htR_pos.ne']
            ring
        simp_rw [hstep, Finset.sum_add_distrib, ← Finset.sum_mul, hJ_tail_sum]
        rw [Real.negMulLog]; ring
      linarith
  have hsum_split : (∑ p : Fin 4 × Fin 4, if J.p p = 0 then 0 else
      J.p p * Real.log (genVec sec.A₀ sec.C₀ R₁ p.1 * genVec sec.A₀ sec.C₀ R₂ p.2)) + J.ent =
      (if z = 0 then 0 else z * Real.log (sec.A₀ ^ 2 / z)) +
      ∑ p : Fin 4 × Fin 4,
        (if p = (0, 0) ∨ J.p p = 0 then 0
         else J.p p * Real.log (genVec sec.A₀ sec.C₀ R₁ p.1 * genVec sec.A₀ sec.C₀ R₂ p.2 / J.p p)) := by
    unfold FinDist.ent
    rw [← Finset.sum_add_distrib]
    have h0 : (if z = 0 then 0 else z * Real.log (sec.A₀ ^ 2 / z)) =
        ∑ p : Fin 4 × Fin 4, if p = (0, 0) then (if z = 0 then 0 else z * Real.log (sec.A₀ ^ 2 / z)) else 0 := by
      simp
    rw [h0, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : p = (0, 0)
    · subst hp
      by_cases hz : z = 0
      · have hJ0 : J.p (0, 0) = 0 := hz
        simp only [hJ0, hz, ↓reduceIte, true_or, Real.negMulLog_zero, add_zero]
      · have hzpos : 0 < z := lt_of_le_of_ne hz0 (Ne.symm hz)
        have hJne : J.p (0, 0) ≠ 0 := hz
        simp only [hJne, hz, ↓reduceIte, true_or, add_zero]
        change J.p (0, 0) * Real.log (sec.A₀ * sec.A₀) + Real.negMulLog (J.p (0, 0)) =
          J.p (0, 0) * Real.log (sec.A₀ ^ 2 / J.p (0, 0))
        rw [← sq, Real.log_div (pow_pos sec.hA₀ 2).ne' hzpos.ne', Real.negMulLog]; ring
    · by_cases hJp : J.p p = 0
      · simp [hp, hJp]
      · have hpos : 0 < J.p p := lt_of_le_of_ne (J.nonneg p) (Ne.symm hJp)
        rcases hsupp p hpos with ⟨hu, hv⟩
        simp only [hp, hJp, or_self, ↓reduceIte, zero_add]
        rw [Real.log_div (mul_pos hu hv).ne' hpos.ne', Real.negMulLog]; ring
  have hbin0 : (if z = 0 then 0 else z * Real.log (sec.A₀ ^ 8 / z)) ≤ sec.A₀ ^ 8 - z := by
    by_cases hz : z = 0
    · simp only [hz, ↓reduceIte, sub_zero]; positivity
    · have hzpos : 0 < z := lt_of_le_of_ne hz0 (Ne.symm hz)
      simp only [hz, ↓reduceIte]
      have hlog := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (pow_pos sec.hA₀ 8) hzpos)) hzpos.le
      have hR : z * (sec.A₀ ^ 8 / z - 1) = sec.A₀ ^ 8 - z := by field_simp [hzpos.ne']
      linarith
  have hbin1 : (if 1 - z = 0 then 0 else (1 - z) * Real.log (sec.C₀ ^ 8 / (1 - z))) ≤ sec.C₀ ^ 8 - (1 - z) := by
    by_cases h1z : 1 - z = 0
    · simp only [h1z, ↓reduceIte, sub_zero]; positivity
    · have h1zpos : 0 < 1 - z := lt_of_le_of_ne (by linarith) (Ne.symm h1z)
      simp only [h1z, ↓reduceIte]
      have hlog := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (pow_pos sec.hC₀ 8) h1zpos)) h1zpos.le
      have hR : (1 - z) * (sec.C₀ ^ 8 / (1 - z) - 1) = sec.C₀ ^ 8 - (1 - z) := by field_simp [h1zpos.ne']
      linarith
  have hrel0 : (if z = 0 then 0 else z * Real.log (sec.A₀ ^ 2 / z)) - (3 / 4 : ℝ) * Real.negMulLog z =
      (1 / 4 : ℝ) * (if z = 0 then 0 else z * Real.log (sec.A₀ ^ 8 / z)) := by
    by_cases hz : z = 0
    · simp [hz]
    · have hzpos : 0 < z := lt_of_le_of_ne hz0 (Ne.symm hz)
      simp only [hz, ↓reduceIte, Real.negMulLog,
        Real.log_div (pow_pos sec.hA₀ 2).ne' hzpos.ne',
        Real.log_div (pow_pos sec.hA₀ 8).ne' hzpos.ne', Real.log_pow]
      push_cast; ring
  have hrel1 : (1 - z) * Real.log (sec.C₀ ^ 2) + Real.negMulLog (1 - z) - (3 / 4 : ℝ) * Real.negMulLog (1 - z) =
      (1 / 4 : ℝ) * (if 1 - z = 0 then 0 else (1 - z) * Real.log (sec.C₀ ^ 8 / (1 - z))) := by
    by_cases h1z : 1 - z = 0
    · simp [h1z]
    · have h1zpos : 0 < 1 - z := lt_of_le_of_ne (by linarith) (Ne.symm h1z)
      simp only [h1z, ↓reduceIte, Real.negMulLog,
        Real.log_div (pow_pos sec.hC₀ 8).ne' h1zpos.ne', Real.log_pow]
      push_cast; ring
  have hbe : binEnt z = Real.negMulLog z + Real.negMulLog (1 - z) := rfl
  linarith [sec.hAC0]

/-- Case 2 (Generic × Special): linearity over the 3 tail vertices of `R`. -/
lemma predBound_gen_spec {R : Fin 3 → ℝ} (hR : (∀ j, 0 ≤ R j) ∧ ∑ j, R j = 1) :
    PredBound (genVec sec.A₀ sec.C₀ R) (specVec sec.A₁ sec.C₁ sec.ρ) := by
  have hv0 : PredBound (genVec sec.A₀ sec.C₀ ![1, 0, 0]) (specVec sec.A₁ sec.C₁ sec.ρ) := sec.hMix
  have hv1 : PredBound (genVec sec.A₀ sec.C₀ ![0, 1, 0]) (specVec sec.A₁ sec.C₁ sec.ρ) := by
    have hsw : swapMid (genVec sec.A₀ sec.C₀ ![1, 0, 0]) = genVec sec.A₀ sec.C₀ ![0, 1, 0] := by
      funext s; fin_cases s <;> simp [swapMid, genVec]
    rw [← hsw]; exact hv0.swapLeft
  have hv2 : PredBound (genVec sec.A₀ sec.C₀ ![0, 0, 1]) (specVec sec.A₁ sec.C₁ sec.ρ) := by
    intro r hr
    have hB : ∑ c : Fin 6, B_cell (genVec sec.A₀ sec.C₀ ![0, 0, 1]) (specVec sec.A₁ sec.C₁ sec.ρ) c * geomPred r c =
        sec.A₀ * sec.A₁ * geomPred r 0 + sec.C₀ * sec.C₁ * geomPred r 5 := by
      simp only [Fin.sum_univ_six]
      change (sec.A₀ * sec.A₁) * geomPred r 0 +
             ((sec.C₀ * 0) * (sec.C₁ * vStar sec.ρ)) * geomPred r 1 +
             ((sec.C₀ * 0) * (sec.C₁ * vStar sec.ρ)) * geomPred r 2 +
             ((sec.C₀ * 0) * (sec.C₁ * vStar sec.ρ)) * geomPred r 3 +
             ((sec.C₀ * 0) * (sec.C₁ * vStar sec.ρ)) * geomPred r 4 +
             ((sec.C₀ * 1) * (sec.C₁ * vStar sec.ρ + sec.C₁ * vStar sec.ρ + sec.C₁ * (1 - 2 * vStar sec.ρ)) +
               (sec.C₀ * 0 + sec.C₀ * 0) * (sec.C₁ * (1 - 2 * vStar sec.ρ))) * geomPred r 5 = _
      ring
    rw [hB]
    have hAA : sec.A₀ * sec.A₁ ≤ 1 := by
      have h0 := sec.A₀_le_one; have h1 := sec.A₁_le_one
      nlinarith [sec.hA₀, sec.hA₁]
    have hg0 : geomPred r 0 ≤ (r 0 + r 1 + r 2 + r 3) / 4 := by
      unfold geomPred
      have hp : (∏ k : Fin 4, predFactor r k 0) = r 0 * r 1 * r 2 * r 3 := by
        simp [Fin.prod_univ_four, predFactor, cellBit]
      rw [hp]; exact amgm4 (hr 0).1.le (hr 1).1.le (hr 2).1.le (hr 3).1.le
    have hg5 : geomPred r 5 ≤ ((1 - r 0) + (1 - r 1) + (1 - r 2) + (1 - r 3)) / 4 := by
      unfold geomPred
      have hp : (∏ k : Fin 4, predFactor r k 5) = (1 - r 0) * (1 - r 1) * (1 - r 2) * (1 - r 3) := by
        simp [Fin.prod_univ_four, predFactor, cellBit]
      rw [hp]
      exact amgm4 (by linarith [(hr 0).2]) (by linarith [(hr 1).2]) (by linarith [(hr 2).2]) (by linarith [(hr 3).2])
    have h1 := mul_le_mul_of_nonneg_right hAA (geomPred_pos hr 0).le
    have h2 := mul_le_mul_of_nonneg_right sec.hCC (geomPred_pos hr 5).le
    linarith
  intro r hr
  have hRsum : R 0 + R 1 + R 2 = 1 := by simpa [Fin.sum_univ_three] using hR.2
  have hlin : ∀ c : Fin 6,
      B_cell (genVec sec.A₀ sec.C₀ R) (specVec sec.A₁ sec.C₁ sec.ρ) c =
      R 0 * B_cell (genVec sec.A₀ sec.C₀ ![1, 0, 0]) (specVec sec.A₁ sec.C₁ sec.ρ) c +
      R 1 * B_cell (genVec sec.A₀ sec.C₀ ![0, 1, 0]) (specVec sec.A₁ sec.C₁ sec.ρ) c +
      R 2 * B_cell (genVec sec.A₀ sec.C₀ ![0, 0, 1]) (specVec sec.A₁ sec.C₁ sec.ρ) c := by
    intro c
    set sp := specVec sec.A₁ sec.C₁ sec.ρ
    fin_cases c
    · change sec.A₀ * sp 0 = R 0 * (sec.A₀ * sp 0) + R 1 * (sec.A₀ * sp 0) + R 2 * (sec.A₀ * sp 0)
      calc sec.A₀ * sp 0 = (R 0 + R 1 + R 2) * (sec.A₀ * sp 0) := by rw [hRsum, one_mul]
        _ = _ := by ring
    · change (sec.C₀ * R 0) * sp 1 = R 0 * ((sec.C₀ * 1) * sp 1) + R 1 * ((sec.C₀ * 0) * sp 1) + R 2 * ((sec.C₀ * 0) * sp 1); ring
    · change (sec.C₀ * R 0) * sp 2 = R 0 * ((sec.C₀ * 1) * sp 2) + R 1 * ((sec.C₀ * 0) * sp 2) + R 2 * ((sec.C₀ * 0) * sp 2); ring
    · change (sec.C₀ * R 1) * sp 1 = R 0 * ((sec.C₀ * 0) * sp 1) + R 1 * ((sec.C₀ * 1) * sp 1) + R 2 * ((sec.C₀ * 0) * sp 1); ring
    · change (sec.C₀ * R 1) * sp 2 = R 0 * ((sec.C₀ * 0) * sp 2) + R 1 * ((sec.C₀ * 1) * sp 2) + R 2 * ((sec.C₀ * 0) * sp 2); ring
    · change (sec.C₀ * R 2) * (sp 1 + sp 2 + sp 3) + (sec.C₀ * R 0 + sec.C₀ * R 1) * sp 3 =
        R 0 * ((sec.C₀ * 0) * (sp 1 + sp 2 + sp 3) + (sec.C₀ * 1 + sec.C₀ * 0) * sp 3) +
        R 1 * ((sec.C₀ * 0) * (sp 1 + sp 2 + sp 3) + (sec.C₀ * 0 + sec.C₀ * 1) * sp 3) +
        R 2 * ((sec.C₀ * 1) * (sp 1 + sp 2 + sp 3) + (sec.C₀ * 0 + sec.C₀ * 0) * sp 3); ring
  have hexp : ∑ c : Fin 6, B_cell (genVec sec.A₀ sec.C₀ R) (specVec sec.A₁ sec.C₁ sec.ρ) c * geomPred r c =
      R 0 * (∑ c : Fin 6, B_cell (genVec sec.A₀ sec.C₀ ![1, 0, 0]) (specVec sec.A₁ sec.C₁ sec.ρ) c * geomPred r c) +
      R 1 * (∑ c : Fin 6, B_cell (genVec sec.A₀ sec.C₀ ![0, 1, 0]) (specVec sec.A₁ sec.C₁ sec.ρ) c * geomPred r c) +
      R 2 * (∑ c : Fin 6, B_cell (genVec sec.A₀ sec.C₀ ![0, 0, 1]) (specVec sec.A₁ sec.C₁ sec.ρ) c * geomPred r c) := by
    simp_rw [hlin, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp]
  have h0 := mul_le_mul_of_nonneg_left (hv0 r hr) (hR.1 0)
  have h1 := mul_le_mul_of_nonneg_left (hv1 r hr) (hR.1 1)
  have h2 := mul_le_mul_of_nonneg_left (hv2 r hr) (hR.1 2)
  linarith

/-- Unified secondary vector selector: generic for `isSpec = false`, special for `isSpec = true`. -/
noncomputable def secVec (isSpec : Bool) (R : Fin 3 → ℝ) : Fin 4 → ℝ :=
  if isSpec then specVec sec.A₁ sec.C₁ sec.ρ else genVec sec.A₀ sec.C₀ R

lemma secVec_nonneg (isSpec : Bool) {R : Fin 3 → ℝ} (hR : ∀ j, 0 ≤ R j) (s : Fin 4) :
    0 ≤ sec.secVec isSpec R s := by
  cases isSpec
  · fin_cases s <;> simp only [secVec, Bool.false_eq_true, ↓reduceIte, genVec]
    · exact sec.hA₀.le
    · exact mul_nonneg sec.hC₀.le (hR 0)
    · exact mul_nonneg sec.hC₀.le (hR 1)
    · exact mul_nonneg sec.hC₀.le (hR 2)
  · simp only [secVec, ↓reduceIte]; exact (sec.specVec_pos s).le

/-- All four combinations of generic and special vectors satisfy `TableBound_support`. -/
theorem secondary_all_pairs (b₁ b₂ : Bool) {R₁ R₂ : Fin 3 → ℝ}
    (hR₁ : (∀ j, 0 ≤ R₁ j) ∧ ∑ j, R₁ j = 1)
    (hR₂ : (∀ j, 0 ≤ R₂ j) ∧ ∑ j, R₂ j = 1) :
    TableBound_support (sec.secVec b₁ R₁) (sec.secVec b₂ R₂) := by
  cases b₁ <;> cases b₂ <;> simp only [secVec, Bool.false_eq_true, ↓reduceIte]
  · exact sec.tableBound_gen_gen hR₁ hR₂
  · exact PredBound_imp_TableBound_support
      (fun s => by simpa [secVec] using sec.secVec_nonneg false hR₁.1 s)
      (fun s => (sec.specVec_pos s).le) (sec.predBound_gen_spec hR₁)
  · exact PredBound_imp_TableBound_support
      (fun s => (sec.specVec_pos s).le)
      (fun s => by simpa [secVec] using sec.secVec_nonneg false hR₂.1 s)
      (sec.predBound_gen_spec hR₂).symm
  · exact PredBound_imp_TableBound_support
      (fun s => (sec.specVec_pos s).le) (fun s => (sec.specVec_pos s).le) sec.hSpec

end SecParams

/-! ### 3. Selected-Pair Projection, Tail KL Contraction & `G_table` -/

/-- State of the `s`-th selected cross-pair given return states `(d, f)`. -/
def selState (s : Fin 4) (p : Fin 4 × Fin 4) : Fin 4 :=
  match s.val with
  | 0 => pairState (statePair p.1).1 (statePair p.2).1
  | 1 => pairState (statePair p.1).1 (statePair p.2).2
  | 2 => pairState (statePair p.1).2 (statePair p.2).1
  | _ => pairState (statePair p.1).2 (statePair p.2).2

lemma selState_pairState (s : Fin 4) (a₁ b₁ a₂ b₂ : Bool) :
    selState s (pairState a₁ b₁, pairState a₂ b₂) =
      match s.val with
      | 0 => pairState a₁ a₂
      | 1 => pairState a₁ b₂
      | 2 => pairState b₁ a₂
      | _ => pairState b₁ b₂ := by
  fin_cases s <;> simp [selState, statePair_pairState]

lemma selState_eq_zero_iff (s : Fin 4) {d f : Fin 4} (hc : isCompat d f = true) :
    selState s (d, f) = 0 ↔ crossBit s d f = false := by
  revert hc
  fin_cases s <;> fin_cases d <;> fin_cases f <;> decide

/-- Normalized tail KL `(1 - z) D_KL(Q_J || t(ρ) ⊗ t(ρ))` without division by `1 - z = 0`. -/
noncomputable def tailKL (ρ : ℝ) (J : FinDist (Fin 4 × Fin 4)) : ℝ :=
  let z := J.p (0, 0)
  ∑ d : Fin 4, ∑ f : Fin 4,
    if d = 0 ∨ f = 0 ∨ J.p (d, f) = 0 then 0
    else J.p (d, f) * Real.log (J.p (d, f) / ((1 - z) * tTail ρ d * tTail ρ f))

/-- Pointwise Stage-2 bonus functional `G(J)` (Equation (9)). -/
noncomputable def G_table (sec : SecParams) (isSpec : Bool) (J : FinDist (Fin 4 × Fin 4)) : ℝ :=
  let z := J.p (0, 0)
  let pbar := z + (J.p (1, 1) + J.p (1, 2) + J.p (2, 1) + J.p (2, 2)) / 4
  if isSpec then
    2 * pbar * Real.log sec.A₁ + 2 * (1 - pbar) * Real.log sec.C₁ - 2 * tailKL sec.ρ J
  else
    2 * pbar * Real.log sec.A₀ + 2 * (1 - pbar) * Real.log sec.C₀

/-- Helper: for any distribution `P` on `Fin 4` and `a ≠ 0`, `P.p a ≤ 1 - P.p 0`. -/
lemma fin4_p_le_one_sub_p0 (P : FinDist (Fin 4)) {a : Fin 4} (ha : a ≠ 0) :
    P.p a ≤ 1 - P.p 0 := by
  have hsub : ({0, a} : Finset (Fin 4)) ⊆ Finset.univ := Finset.subset_univ _
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => P.nonneg q)
  rw [Finset.sum_pair (Ne.symm ha), P.sum_eq_one] at hsum
  linarith

/-- Projection KL contraction (Section 5):
`(1 - p) D_KL(R || T_*) ≤ (1 - z) D_KL(Q_J || t ⊗ t)`. -/
lemma proj_kl_contraction (sec : SecParams) (J : FinDist (Fin 4 × Fin 4))
    (hcompat : ∀ p : Fin 4 × Fin 4, isCompat p.1 p.2 = false → J.p p = 0)
    (s : Fin 4) :
    let P := J.map (selState s)
    let p := P.p 0
    (∑ a : Fin 4, if a = 0 ∨ P.p a = 0 then 0
      else P.p a * Real.log (P.p a / ((1 - p) * TStar sec.ρ a))) ≤
    tailKL sec.ρ J := by
  intro P p
  set z := J.p (0, 0)
  have hz1 : z ≤ 1 := J.le_one (0, 0)
  have hP0_ge_z : z ≤ p := by
    change J.p (0, 0) ≤ ∑ q : Fin 4 × Fin 4, if selState s q = 0 then J.p q else 0
    have h0 : selState s (0, 0) = 0 := by fin_cases s <;> rfl
    calc J.p (0, 0) = (if selState s (0, 0) = 0 then J.p (0, 0) else 0) := by simp [h0]
      _ ≤ ∑ q : Fin 4 × Fin 4, if selState s q = 0 then J.p q else 0 :=
        Finset.single_le_sum (f := fun q => if selState s q = 0 then J.p q else 0)
          (fun q _ => by split_ifs; exact J.nonneg q; exact le_rfl) (Finset.mem_univ (0, 0))
  by_cases h1z : 1 - z = 0
  · have hP1 : p = 1 := le_antisymm (P.le_one 0) (by linarith)
    have hPa0 : ∀ a : Fin 4, a ≠ 0 → P.p a = 0 := by
      intro a ha
      have hle : p + P.p a ≤ 1 := by
        have hsub : ({0, a} : Finset (Fin 4)) ⊆ Finset.univ := Finset.subset_univ _
        have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => P.nonneg q)
        rw [Finset.sum_pair (Ne.symm ha), P.sum_eq_one] at hsum; exact hsum
      linarith [P.nonneg a]
    have hJ0 : ∀ d f : Fin 4, d ≠ 0 → f ≠ 0 → J.p (d, f) = 0 := by
      intro d f hd _
      have hne : (d, f) ≠ (0, 0) := fun h => hd (Prod.mk.inj h).1
      have hle : z + J.p (d, f) ≤ 1 := by
        have hsub : ({(0, 0), (d, f)} : Finset (Fin 4 × Fin 4)) ⊆ Finset.univ := Finset.subset_univ _
        have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => J.nonneg q)
        rw [Finset.sum_pair (Ne.symm hne), J.sum_eq_one] at hsum; exact hsum
      linarith [J.nonneg (d, f)]
    have hL : (∑ a : Fin 4, if a = 0 ∨ P.p a = 0 then 0
        else P.p a * Real.log (P.p a / ((1 - p) * TStar sec.ρ a))) = 0 :=
      Finset.sum_eq_zero fun a _ => by by_cases ha : a = 0 <;> simp [ha, hPa0]
    have hR : tailKL sec.ρ J = 0 := by
      unfold tailKL
      refine Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun f _ => ?_
      by_cases hd : d = 0
      · simp [hd]
      · by_cases hf : f = 0
        · simp [hf]
        · simp [hJ0 d f hd hf]
    rw [hL, hR]
  · have h1mz : 0 < 1 - z := lt_of_le_of_ne (by linarith) (Ne.symm h1z)
    let toF4 : Fin 3 → Fin 4 := fun j => ⟨j.val + 1, by omega⟩
    let pIn : Fin 3 × Fin 3 → ℝ := fun q => J.p (toF4 q.1, toF4 q.2)
    let bIn : Fin 3 × Fin 3 → ℝ := fun q => (1 - z) * tTail sec.ρ (toF4 q.1) * tTail sec.ρ (toF4 q.2)
    let φ : Fin 3 × Fin 3 → Fin 4 := fun q => selState s (toF4 q.1, toF4 q.2)
    have ht_pos : ∀ j : Fin 3, 0 < tTail sec.ρ (toF4 j) := by
      intro j; fin_cases j <;> simp only [toF4, tTail]
      · exact sec.hρ0
      · exact sec.hρ0
      · linarith [sec.hρ1]
    have hb_pos : ∀ q : Fin 3 × Fin 3, 0 < bIn q := fun q =>
      mul_pos (mul_pos h1mz (ht_pos q.1)) (ht_pos q.2)
    have hgrp := FinDist.log_sum_grouped (α := Fin 3 × Fin 3) (β := Fin 4)
      pIn bIn φ (fun q => J.nonneg _) hb_pos
    have hRHS_eq : (∑ q : Fin 3 × Fin 3, if pIn q = 0 then 0 else pIn q * Real.log (pIn q / bIn q)) =
        tailKL sec.ρ J := by
      unfold tailKL
      rw [Fintype.sum_prod_type]
      simp only [Fin.sum_univ_three, Fin.sum_univ_four, pIn, bIn, toF4]
      simp [z]
    -- Compute grouped P_out and B_out!
    have hPout0 : (∑ q : Fin 3 × Fin 3, if φ q = 0 then pIn q else 0) = p - z := by
      have hp_eq : p = ∑ d : Fin 4, ∑ f : Fin 4, if selState s (d, f) = 0 then J.p (d, f) else 0 := by
        change (∑ q : Fin 4 × Fin 4, if selState s q = 0 then J.p q else 0) = _
        rw [Fintype.sum_prod_type]
      have hz_eq : ∀ d f : Fin 4, isCompat d f = false → J.p (d, f) = 0 := fun d f h => hcompat (d, f) h
      rw [hp_eq, Fintype.sum_prod_type]
      fin_cases s <;>
        simp [Fin.sum_univ_three, Fin.sum_univ_four, φ, pIn, toF4, selState, pairState, statePair, z,
          hz_eq 0 1 (by decide), hz_eq 0 2 (by decide),
          hz_eq 1 0 (by decide), hz_eq 2 0 (by decide)]
    have hPout_pos : ∀ a : Fin 4, a ≠ 0 → (∑ q : Fin 3 × Fin 3, if φ q = a then pIn q else 0) = P.p a := by
      intro a ha
      have hPa : P.p a = ∑ d : Fin 4, ∑ f : Fin 4, if selState s (d, f) = a then J.p (d, f) else 0 := by
        change (∑ q : Fin 4 × Fin 4, if selState s q = a then J.p q else 0) = _
        rw [Fintype.sum_prod_type]
      have hz_eq : ∀ d f : Fin 4, isCompat d f = false → J.p (d, f) = 0 := fun d f h => hcompat (d, f) h
      rw [hPa, Fintype.sum_prod_type]
      fin_cases s <;> fin_cases a
      all_goals try exact absurd rfl ha
      all_goals
        simp [Fin.sum_univ_three, Fin.sum_univ_four, φ, pIn, toF4, selState, pairState, statePair,
          hz_eq 0 1 (by decide), hz_eq 0 2 (by decide), hz_eq 0 3 (by decide),
          hz_eq 1 0 (by decide), hz_eq 2 0 (by decide), hz_eq 3 0 (by decide)]
    have hBout0 : (∑ q : Fin 3 × Fin 3, if φ q = 0 then bIn q else 0) = (1 - z) * sec.ρ ^ 2 := by
      rw [Fintype.sum_prod_type]
      fin_cases s <;> simp [Fin.sum_univ_three, φ, bIn, toF4, selState, pairState, statePair, tTail] <;> ring
    have hBout_pos : ∀ a : Fin 4, a ≠ 0 →
        (∑ q : Fin 3 × Fin 3, if φ q = a then bIn q else 0) =
          (1 - z) * (1 - sec.ρ ^ 2) * TStar sec.ρ a := by
      intro a ha
      have h1r : 1 + sec.ρ ≠ 0 := by linarith [sec.hρ0]
      rw [Fintype.sum_prod_type]
      fin_cases s <;> fin_cases a
      all_goals try exact absurd rfl ha
      all_goals
        simp [Fin.sum_univ_three, φ, bIn, toF4, selState, pairState, statePair, tTail, TStar, vStar]
        field_simp [h1r]; ring
    -- Apply binary KL ≥ 0 to `(p - z, 1 - p)` vs `((1 - z) ρ^2, (1 - z) (1 - ρ^2))`!
    have h1mr2 : 0 < 1 - sec.ρ ^ 2 := by nlinarith [sec.hρ0, sec.hρ1]
    have hbin_kl : 0 ≤ (if p - z = 0 then 0 else (p - z) * Real.log ((p - z) / ((1 - z) * sec.ρ ^ 2))) +
        (if 1 - p = 0 then 0 else (1 - p) * Real.log ((1 - p) / ((1 - z) * (1 - sec.ρ ^ 2)))) := by
      have h1 : (if p - z = 0 then 0 else (p - z) * Real.log ((1 - z) * sec.ρ ^ 2 / (p - z))) ≤
          (1 - z) * sec.ρ ^ 2 - (p - z) := by
        by_cases h0 : p - z = 0
        · simp only [h0, ↓reduceIte, sub_zero]; positivity
        · have hpz : 0 < p - z := lt_of_le_of_ne (by linarith) (Ne.symm h0)
          simp only [h0, ↓reduceIte]
          have hlog := mul_le_mul_of_nonneg_left
            (Real.log_le_sub_one_of_pos (div_pos (mul_pos h1mz (pow_pos sec.hρ0 2)) hpz)) hpz.le
          have hR : (p - z) * ((1 - z) * sec.ρ ^ 2 / (p - z) - 1) = (1 - z) * sec.ρ ^ 2 - (p - z) := by
            field_simp [hpz.ne']
          linarith
      have h2 : (if 1 - p = 0 then 0 else (1 - p) * Real.log ((1 - z) * (1 - sec.ρ ^ 2) / (1 - p))) ≤
          (1 - z) * (1 - sec.ρ ^ 2) - (1 - p) := by
        by_cases h0 : 1 - p = 0
        · simp only [h0, ↓reduceIte, sub_zero]; positivity
        · have h1mp : 0 < 1 - p := lt_of_le_of_ne (by linarith [P.le_one 0]) (Ne.symm h0)
          simp only [h0, ↓reduceIte]
          have hlog := mul_le_mul_of_nonneg_left
            (Real.log_le_sub_one_of_pos (div_pos (mul_pos h1mz h1mr2) h1mp)) h1mp.le
          have hR : (1 - p) * ((1 - z) * (1 - sec.ρ ^ 2) / (1 - p) - 1) = (1 - z) * (1 - sec.ρ ^ 2) - (1 - p) := by
            field_simp [h1mp.ne']
          linarith
      have hneg1 : (if p - z = 0 then 0 else (p - z) * Real.log ((p - z) / ((1 - z) * sec.ρ ^ 2))) =
          -(if p - z = 0 then 0 else (p - z) * Real.log ((1 - z) * sec.ρ ^ 2 / (p - z))) := by
        by_cases h0 : p - z = 0
        · simp [h0]
        · have hpz : 0 < p - z := lt_of_le_of_ne (by linarith) (Ne.symm h0)
          simp only [h0, ↓reduceIte]
          rw [Real.log_div hpz.ne' (mul_pos h1mz (pow_pos sec.hρ0 2)).ne',
              Real.log_div (mul_pos h1mz (pow_pos sec.hρ0 2)).ne' hpz.ne']
          ring
      have hneg2 : (if 1 - p = 0 then 0 else (1 - p) * Real.log ((1 - p) / ((1 - z) * (1 - sec.ρ ^ 2)))) =
          -(if 1 - p = 0 then 0 else (1 - p) * Real.log ((1 - z) * (1 - sec.ρ ^ 2) / (1 - p))) := by
        by_cases h0 : 1 - p = 0
        · simp [h0]
        · have h1mp : 0 < 1 - p := lt_of_le_of_ne (by linarith [P.le_one 0]) (Ne.symm h0)
          simp only [h0, ↓reduceIte]
          rw [Real.log_div h1mp.ne' (mul_pos h1mz h1mr2).ne',
              Real.log_div (mul_pos h1mz h1mr2).ne' h1mp.ne']
          ring
      linarith
    have hPtail_sum : P.p 1 + P.p 2 + P.p 3 = 1 - p := by
      have := P.sum_eq_one; simp only [Fin.sum_univ_four] at this; linarith
    -- Rewrite the LHS of `hgrp` cleanly!
    have hLHS_grp : (∑ b : Fin 4,
        let P' := ∑ q : Fin 3 × Fin 3, if φ q = b then pIn q else 0
        let B' := ∑ q : Fin 3 × Fin 3, if φ q = b then bIn q else 0
        if P' = 0 then 0 else P' * Real.log (P' / B')) =
        (if p - z = 0 then 0 else (p - z) * Real.log ((p - z) / ((1 - z) * sec.ρ ^ 2))) +
        (if 1 - p = 0 then 0 else (1 - p) * Real.log ((1 - p) / ((1 - z) * (1 - sec.ρ ^ 2)))) +
        ∑ a : Fin 4, if a = 0 ∨ P.p a = 0 then 0
          else P.p a * Real.log (P.p a / ((1 - p) * TStar sec.ρ a)) := by
      have hterm_pos : ∀ a : Fin 4, a ≠ 0 →
          (if P.p a = 0 then 0 else P.p a * Real.log (P.p a / ((1 - z) * (1 - sec.ρ ^ 2) * TStar sec.ρ a))) =
          (if a = 0 ∨ P.p a = 0 then 0 else P.p a * Real.log (P.p a / ((1 - p) * TStar sec.ρ a))) +
          (if 1 - p = 0 then 0 else P.p a * Real.log ((1 - p) / ((1 - z) * (1 - sec.ρ ^ 2)))) := by
        intro a ha
        by_cases hPa : P.p a = 0
        · simp [ha, hPa]
        · have hPa_pos : 0 < P.p a := lt_of_le_of_ne (P.nonneg a) (Ne.symm hPa)
          have h1mp_pos : 0 < 1 - p := lt_of_lt_of_le hPa_pos (fin4_p_le_one_sub_p0 P ha)
          have hTpos : 0 < TStar sec.ρ a := sec.TStar_pos ha
          simp only [ha, hPa, h1mp_pos.ne', or_self, ↓reduceIte]
          rw [Real.log_div hPa_pos.ne' (mul_pos (mul_pos h1mz h1mr2) hTpos).ne',
              Real.log_div hPa_pos.ne' (mul_pos h1mp_pos hTpos).ne',
              Real.log_div h1mp_pos.ne' (mul_pos h1mz h1mr2).ne',
              Real.log_mul (mul_pos h1mz h1mr2).ne' hTpos.ne',
              Real.log_mul h1mp_pos.ne' hTpos.ne']
          ring
      simp only [Fin.sum_univ_four]
      rw [hPout0, hBout0,
          hPout_pos 1 (by decide), hBout_pos 1 (by decide),
          hPout_pos 2 (by decide), hBout_pos 2 (by decide),
          hPout_pos 3 (by decide), hBout_pos 3 (by decide),
          hterm_pos 1 (by decide), hterm_pos 2 (by decide), hterm_pos 3 (by decide)]
      simp only [true_or, ↓reduceIte, zero_add]
      by_cases h1mp : 1 - p = 0
      · simp [h1mp]
      · simp only [h1mp, ↓reduceIte]
        have hsum_coeff : P.p 1 * Real.log ((1 - p) / ((1 - z) * (1 - sec.ρ ^ 2))) +
            P.p 2 * Real.log ((1 - p) / ((1 - z) * (1 - sec.ρ ^ 2))) +
            P.p 3 * Real.log ((1 - p) / ((1 - z) * (1 - sec.ρ ^ 2))) =
            (1 - p) * Real.log ((1 - p) / ((1 - z) * (1 - sec.ρ ^ 2))) := by
          rw [← hPtail_sum]; ring
        linarith
    rw [hRHS_eq, hLHS_grp] at hgrp
    linarith

/-- Normalized 3-state tail of a 4-state distribution `P` (using `![1, 0, 0]` when `P.p 0 = 1`). -/
noncomputable def tail3Of (P : FinDist (Fin 4)) : Fin 3 → ℝ :=
  if 0 < 1 - P.p 0 then
    fun j => P.p ⟨j.val + 1, by omega⟩ / (1 - P.p 0)
  else ![1, 0, 0]

lemma tail3Of_spec (P : FinDist (Fin 4)) :
    (∀ j, 0 ≤ tail3Of P j) ∧ ∑ j, tail3Of P j = 1 := by
  unfold tail3Of
  split_ifs with h1p
  · refine ⟨fun j => div_nonneg (P.nonneg _) h1p.le, ?_⟩
    simp only [Fin.sum_univ_three, ← add_div]
    have htot := P.sum_eq_one; simp only [Fin.sum_univ_four] at htot
    have hnum : P.p 1 + P.p 2 + P.p 3 = 1 - P.p 0 := by linarith
    change (P.p 1 + P.p 2 + P.p 3) / (1 - P.p 0) = 1
    rw [hnum, div_self h1p.ne']
  · refine ⟨fun j => by fin_cases j <;> norm_num, ?_⟩
    simp [Fin.sum_univ_three]

/-- Support positivity for `secVec isSpec (tail3Of P)`: whenever `P.p a > 0`, `secVec > 0`. -/
lemma secVec_tail3Of_pos (sec : SecParams) (isSpec : Bool) (P : FinDist (Fin 4))
    (a : Fin 4) (ha : 0 < P.p a) : 0 < sec.secVec isSpec (tail3Of P) a := by
  cases isSpec
  · simp only [SecParams.secVec, Bool.false_eq_true, ↓reduceIte]
    have h1p : ∀ b : Fin 4, b ≠ 0 → 0 < P.p b → 0 < 1 - P.p 0 :=
      fun b hb hPb => lt_of_lt_of_le hPb (fin4_p_le_one_sub_p0 P hb)
    fin_cases a
    · exact sec.hA₀
    · have h1 := h1p 1 (by decide) ha
      simp only [genVec, tail3Of, h1, ↓reduceIte]; exact mul_pos sec.hC₀ (div_pos ha h1)
    · have h1 := h1p 2 (by decide) ha
      simp only [genVec, tail3Of, h1, ↓reduceIte]; exact mul_pos sec.hC₀ (div_pos ha h1)
    · have h1 := h1p 3 (by decide) ha
      simp only [genVec, tail3Of, h1, ↓reduceIte]; exact mul_pos sec.hC₀ (div_pos ha h1)
  · simp only [SecParams.secVec, ↓reduceIte]; exact sec.specVec_pos a

/-- Exact evaluation of `H(P) + E_P[log (secVec isSpec (tail3Of P))]` for both generic and special cases! -/
lemma secVec_ent_log_ge (sec : SecParams) (isSpec : Bool) (J : FinDist (Fin 4 × Fin 4))
    (hcompat : ∀ p : Fin 4 × Fin 4, isCompat p.1 p.2 = false → J.p p = 0) (s : Fin 4) :
    let P := J.map (selState s)
    let p := P.p 0
    (if isSpec then
      binEnt p + p * Real.log sec.A₁ + (1 - p) * Real.log sec.C₁ - tailKL sec.ρ J
    else
      binEnt p + p * Real.log sec.A₀ + (1 - p) * Real.log sec.C₀) ≤
    P.ent + ∑ a : Fin 4, if P.p a = 0 then 0 else P.p a * Real.log (sec.secVec isSpec (tail3Of P) a) := by
  intro P p
  have hPtail : P.p 1 + P.p 2 + P.p 3 = 1 - p := by
    have h := P.sum_eq_one; simp only [Fin.sum_univ_four] at h; linarith
  have h0_term : ∀ A : ℝ, Real.negMulLog p + (if p = 0 then 0 else p * Real.log A) =
      Real.negMulLog p + p * Real.log A := fun A => by
    by_cases hp : p = 0 <;> simp [hp]
  cases isSpec
  · simp only [Bool.false_eq_true, ↓reduceIte, SecParams.secVec]
    have htail_eq : ∀ a : Fin 4, a ≠ 0 →
        Real.negMulLog (P.p a) + (if P.p a = 0 then 0 else P.p a * Real.log (genVec sec.A₀ sec.C₀ (tail3Of P) a)) =
        if 1 - p = 0 then 0 else P.p a * (Real.log sec.C₀ - Real.log (1 - p)) := by
      intro a ha
      by_cases hPa : P.p a = 0
      · simp [hPa]
      · have hPa_pos : 0 < P.p a := lt_of_le_of_ne (P.nonneg a) (Ne.symm hPa)
        have h1mp : 0 < 1 - p := lt_of_lt_of_le hPa_pos (fin4_p_le_one_sub_p0 P ha)
        have hgen : genVec sec.A₀ sec.C₀ (tail3Of P) a = sec.C₀ * (P.p a / (1 - p)) := by
          fin_cases a
          · exact absurd rfl ha
          · simp [genVec, tail3Of, h1mp, p]
          · simp [genVec, tail3Of, h1mp, p]
          · simp [genVec, tail3Of, h1mp, p]
        simp only [hPa, h1mp.ne', ↓reduceIte, hgen, Real.negMulLog]
        rw [Real.log_mul sec.hC₀.ne' (div_pos hPa_pos h1mp).ne',
            Real.log_div hPa_pos.ne' h1mp.ne']
        ring
    unfold FinDist.ent
    rw [← Finset.sum_add_distrib]
    simp only [Fin.sum_univ_four]
    rw [htail_eq 1 (by decide), htail_eq 2 (by decide), htail_eq 3 (by decide)]
    change _ ≤ (Real.negMulLog p + (if p = 0 then 0 else p * Real.log sec.A₀)) + _ + _ + _
    rw [h0_term sec.A₀]
    unfold binEnt
    by_cases h1mp : 1 - p = 0
    · simp [h1mp]
    · simp only [h1mp, ↓reduceIte, Real.negMulLog]
      have : P.p 1 * (Real.log sec.C₀ - Real.log (1 - p)) +
          P.p 2 * (Real.log sec.C₀ - Real.log (1 - p)) +
          P.p 3 * (Real.log sec.C₀ - Real.log (1 - p)) =
          (1 - p) * (Real.log sec.C₀ - Real.log (1 - p)) := by rw [← hPtail]; ring
      linarith
  · simp only [↓reduceIte, SecParams.secVec]
    have hkl := proj_kl_contraction sec J hcompat s
    have htail_eq : ∀ a : Fin 4, a ≠ 0 →
        Real.negMulLog (P.p a) + (if P.p a = 0 then 0 else P.p a * Real.log (specVec sec.A₁ sec.C₁ sec.ρ a)) =
        (if 1 - p = 0 then 0 else P.p a * (Real.log sec.C₁ - Real.log (1 - p))) -
        (if a = 0 ∨ P.p a = 0 then 0 else P.p a * Real.log (P.p a / ((1 - p) * TStar sec.ρ a))) := by
      intro a ha
      by_cases hPa : P.p a = 0
      · simp [hPa]
      · have hPa_pos : 0 < P.p a := lt_of_le_of_ne (P.nonneg a) (Ne.symm hPa)
        have h1mp : 0 < 1 - p := lt_of_lt_of_le hPa_pos (fin4_p_le_one_sub_p0 P ha)
        have hTpos : 0 < TStar sec.ρ a := sec.TStar_pos ha
        have hsp : specVec sec.A₁ sec.C₁ sec.ρ a = sec.C₁ * TStar sec.ρ a := by
          fin_cases a
          · exact absurd rfl ha
          · rfl
          · rfl
          · rfl
        simp only [ha, hPa, h1mp.ne', or_self, ↓reduceIte, hsp, Real.negMulLog]
        rw [Real.log_mul sec.hC₁.ne' hTpos.ne',
            Real.log_div hPa_pos.ne' (mul_pos h1mp hTpos).ne',
            Real.log_mul h1mp.ne' hTpos.ne']
        ring
    unfold FinDist.ent
    rw [← Finset.sum_add_distrib]
    simp only [Fin.sum_univ_four] at hkl ⊢
    rw [htail_eq 1 (by decide), htail_eq 2 (by decide), htail_eq 3 (by decide)]
    change _ ≤ (Real.negMulLog p + (if p = 0 then 0 else p * Real.log sec.A₁)) + _ + _ + _
    rw [h0_term sec.A₁]
    simp only [true_or, ↓reduceIte, zero_add] at hkl
    unfold binEnt
    by_cases h1mp : 1 - p = 0
    · simp only [h1mp, ↓reduceIte]
      have hPa0 : P.p 1 = 0 ∧ P.p 2 = 0 ∧ P.p 3 = 0 :=
        ⟨by linarith [P.nonneg 1, P.nonneg 2, P.nonneg 3],
         by linarith [P.nonneg 1, P.nonneg 2, P.nonneg 3],
         by linarith [P.nonneg 1, P.nonneg 2, P.nonneg 3]⟩
      change (((if 1 = 0 ∨ P.p 1 = 0 then 0 else _) + (if 2 = 0 ∨ P.p 2 = 0 then 0 else _)) +
              (if 3 = 0 ∨ P.p 3 = 0 then 0 else _)) ≤ tailKL sec.ρ J at hkl
      simp only [hPa0.1, hPa0.2.1, hPa0.2.2, or_true, ↓reduceIte] at hkl ⊢
      simp; linarith
    · simp only [h1mp, ↓reduceIte, Real.negMulLog]
      have : P.p 1 * (Real.log sec.C₁ - Real.log (1 - p)) +
          P.p 2 * (Real.log sec.C₁ - Real.log (1 - p)) +
          P.p 3 * (Real.log sec.C₁ - Real.log (1 - p)) =
          (1 - p) * (Real.log sec.C₁ - Real.log (1 - p)) := by rw [← hPtail]; ring
      linarith

/-- Averaging `secVec_ent_log_ge` over all 4 selections `s : Fin 4` yields `2 W(J) + G_table sec isSpec J`! -/
lemma avg_secVec_ent_log_ge (sec : SecParams) (isSpec : Bool) (J : FinDist (Fin 4 × Fin 4))
    (hcompat : ∀ p : Fin 4 × Fin 4, isCompat p.1 p.2 = false → J.p p = 0) :
    2 * W_table J + G_table sec isSpec J ≤
    2 * ((1 / 4 : ℝ) * ∑ s : Fin 4,
      ((J.map (selState s)).ent +
        ∑ a : Fin 4, if (J.map (selState s)).p a = 0 then 0
          else (J.map (selState s)).p a * Real.log (sec.secVec isSpec (tail3Of (J.map (selState s))) a))) := by
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun s _ => secVec_ent_log_ge sec isSpec J hcompat s
  have hp_eq : ∀ s : Fin 4, (J.map (selState s)).p 0 = (J.map (fun p => crossBit s p.1 p.2)).p false := by
    intro s
    simp only [FinDist.map]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hJq : J.p q = 0
    · simp [hJq]
    · have hc : isCompat q.1 q.2 = true := by
        by_contra h; exact hJq (hcompat q (Bool.eq_false_iff.mpr h))
      exact if_congr (selState_eq_zero_iff s hc) rfl rfl
  have hW_eq : (1 / 4 : ℝ) * ∑ s : Fin 4, binEnt ((J.map (selState s)).p 0) = W_table J := by
    unfold W_table
    congr 1; refine Finset.sum_congr rfl fun s _ => ?_
    rw [hp_eq s, FinDist.H, FinDist.ent_bool]
  have hpbar_eq : (1 / 4 : ℝ) * ∑ s : Fin 4, (J.map (selState s)).p 0 =
      J.p (0, 0) + (J.p (1, 1) + J.p (1, 2) + J.p (2, 1) + J.p (2, 2)) / 4 := by
    have hz : ∀ a b : Fin 4, isCompat a b = false → J.p (a, b) = 0 := fun a b h => hcompat (a, b) h
    have h4 : ∑ s : Fin 4, (J.map (selState s)).p 0 =
        4 * J.p (0, 0) + J.p (1, 1) + J.p (1, 2) + J.p (2, 1) + J.p (2, 2) := by
      simp only [Fin.sum_univ_four, FinDist.map, Fintype.sum_prod_type]
      simp [selState, pairState, statePair,
        hz 0 1 (by decide), hz 0 2 (by decide),
        hz 1 0 (by decide), hz 2 0 (by decide)]
      ring
    rw [h4]; ring
  have hsum_p : ∑ s : Fin 4, (J.map (selState s)).p 0 =
      4 * (J.p (0, 0) + (J.p (1, 1) + J.p (1, 2) + J.p (2, 1) + J.p (2, 2)) / 4) := by linarith [hpbar_eq]
  unfold G_table
  cases isSpec
  · simp only [Bool.false_eq_true, ↓reduceIte] at hsum ⊢
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, sub_mul, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hsum
    rw [hsum_p] at hsum
    simp only [Finset.sum_add_distrib]
    linarith
  · simp only [↓reduceIte] at hsum ⊢
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, sub_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hsum
    rw [hsum_p] at hsum
    simp only [Finset.sum_add_distrib]
    linarith

end C6V4
