/-
Copyright (c) 2026 Jing Qian. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import C6V4.Transfer
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Two-Exponent 6-Cell Inequality, Vertex Mixing, Conditional Tail Contraction & Dyadic Cover (`C6V4.TwoExponent`)

Formalizes Sections 7–8 of the `v4` (`> 2/5`) proof:
1. 6-cell entropy `W_six`, two-exponent table inequality `TwoExpTable` (Eq. (14)),
   predictor formulation `TwoExpPred` (Eq. (15)), and their equivalence `TwoExpTable ↔ TwoExpPred`.
2. 10-cell → 6-cell grouping (`group6`) and exact reduction from `TwoExpTable` to the
   Mode-L and Mode-H table hypotheses of `C6V4.Transfer` (`twoExpTable_imp_table_L`, `twoExpTable_imp_table_H`).
3. Symmetries (`TwoExpPred.symm`, `TwoExpPred.swapLeft`, `TwoExpPred.swapRight`) and
   vertex-mixing convexity via `ℓ^(B/β)` Minkowski + Jensen on `Real.exp`.
4. Integer-power shortcut (`twoExp_shortcut_sound`).
5. Conditional tail contraction Eq. (16): `∑ j : Fin 5, klBin (p j) (R j) ≤ 2 D_KL(p || R)`
   proved cleanly via 1D monotonicity + weighted Cauchy–Schwarz.
6. Reference segment inequality Eq. (17) + concavity in `z` (`segment_real_sound`),
   pure-`Nat`/`Int` checker `segmentInt` + `segmentInt_sound`, and recursive dyadic tree
   checker `check6Tree` + `check6Tree_sound`.
-/

@[expose] public section

open scoped BigOperators

namespace C6V4

/-! ### 1. Six-Cell Entropy & Two-Exponent Equivalence (Eqs. (14) ↔ (15)) -/

/-- Six-cell average cross-union bit entropy `W_six(P)`. -/
noncomputable def W_six (P : FinDist (Fin 6)) : ℝ :=
  (1 / 4 : ℝ) * ∑ m : Fin 4, P.H (cellBit m)

lemma W_table_eq_W_six (J : FinDist (Fin 4 × Fin 4))
    (hcompat : ∀ p : Fin 4 × Fin 4, isCompat p.1 p.2 = false → J.p p = 0) :
    W_table J = W_six (J.map cellOf) := by
  unfold W_table W_six
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold FinDist.H
  congr 1
  rw [FinDist.map_comp]
  ext b
  simp only [FinDist.map, Function.comp_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  cases hc : isCompat p.1 p.2
  · simp [hcompat p hc]
  · exact if_congr (by rw [cellBit_cellOf hc m]) rfl rfl

/-- Lift a 6-cell distribution to a compatible 10-cell distribution by placing cell 5 on `(3, 3)`. -/
def liftSixToTen (P : FinDist (Fin 6)) : FinDist (Fin 4 × Fin 4) where
  p q :=
    if q = (0, 0) then P.p 0
    else if q = (1, 1) then P.p 1
    else if q = (1, 2) then P.p 2
    else if q = (2, 1) then P.p 3
    else if q = (2, 2) then P.p 4
    else if q = (3, 3) then P.p 5
    else 0
  nonneg q := by
    rcases q with ⟨d, f⟩
    fin_cases d <;> fin_cases f <;> simp [P.nonneg]
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    have h := P.sum_eq_one
    simp only [Fin.sum_univ_four, Fin.sum_univ_six] at h ⊢
    simp; linarith

lemma liftSixToTen_compat (P : FinDist (Fin 6)) (q : Fin 4 × Fin 4) (h : isCompat q.1 q.2 = false) :
    (liftSixToTen P).p q = 0 := by
  rcases q with ⟨d, f⟩
  fin_cases d <;> fin_cases f <;> simp_all [isCompat, liftSixToTen]

lemma liftSixToTen_map_cellOf (P : FinDist (Fin 6)) :
    (liftSixToTen P).map cellOf = P := by
  ext c
  change (∑ q : Fin 4 × Fin 4, if cellOf q = c then (liftSixToTen P).p q else 0) = P.p c
  rw [Fintype.sum_prod_type]
  fin_cases c <;> simp [Fin.sum_univ_four, cellOf, liftSixToTen]

/-- Equation (4) on 6 cells: `3/4 * binEnt (P.p 0) ≤ W_six P`. -/
lemma W_six_ge_three_quarters_binEnt (P : FinDist (Fin 6)) :
    (3 / 4 : ℝ) * binEnt (P.p 0) ≤ W_six P := by
  have h := W_table_ge_three_quarters_binEnt (liftSixToTen P) (liftSixToTen_compat P)
  rw [W_table_eq_W_six (liftSixToTen P) (liftSixToTen_compat P), liftSixToTen_map_cellOf] at h
  simpa [liftSixToTen] using h

/-- Two-exponent 6-cell table inequality (Eq. (14)), written without `1 - z` division. -/
def TwoExpTable (B β : ℝ) (k : Fin 6 → ℝ) : Prop :=
  ∀ P : FinDist (Fin 6),
    B * (P.p 0 * Real.log (k 0)) + β * ∑ j : Fin 5, P.p j.succ * Real.log (k j.succ) ≤
      W_six P - B * binEnt (P.p 0) - β * (P.ent - binEnt (P.p 0))

/-- Two-exponent 6-cell predictor inequality (Eq. (15)). -/
def TwoExpPred (B β : ℝ) (k : Fin 6 → ℝ) : Prop :=
  ∀ r : Fin 4 → ℝ, (∀ m, 0 < r m ∧ r m < 1) →
    k 0 * (geomPred r 0) ^ (1 / B) +
      (∑ j : Fin 5, k j.succ * (geomPred r j.succ) ^ (1 / β)) ^ (β / B) ≤ 1

lemma ite_mul_log (x : ℝ) : (if x = 0 then (0 : ℝ) else x * Real.log x) = x * Real.log x := by
  by_cases h : x = 0 <;> simp [h]

lemma fin6_tail_sum (P : FinDist (Fin 6)) :
    ∑ j : Fin 5, P.p j.succ = 1 - P.p 0 := by
  have h := P.sum_eq_one
  simp only [Fin.sum_univ_six, Fin.sum_univ_five] at h ⊢
  change P.p 1 + P.p 2 + P.p 3 + P.p 4 + P.p 5 = 1 - P.p 0
  linarith

lemma fin6_ent_sub_binEnt (P : FinDist (Fin 6)) :
    P.ent - binEnt (P.p 0) =
      (if 1 - P.p 0 = 0 then 0 else (1 - P.p 0) * Real.log (1 - P.p 0)) -
      ∑ j : Fin 5, (if P.p j.succ = 0 then 0 else P.p j.succ * Real.log (P.p j.succ)) := by
  unfold FinDist.ent binEnt
  simp only [Fin.sum_univ_six, Fin.sum_univ_five, Real.negMulLog_def, ite_mul_log]
  change -P.p 0 * Real.log (P.p 0) + -P.p 1 * Real.log (P.p 1) + -P.p 2 * Real.log (P.p 2) +
      -P.p 3 * Real.log (P.p 3) + -P.p 4 * Real.log (P.p 4) + -P.p 5 * Real.log (P.p 5) -
      (-P.p 0 * Real.log (P.p 0) + -(1 - P.p 0) * Real.log (1 - P.p 0)) =
    (1 - P.p 0) * Real.log (1 - P.p 0) -
      (P.p 1 * Real.log (P.p 1) + P.p 2 * Real.log (P.p 2) + P.p 3 * Real.log (P.p 3) +
        P.p 4 * Real.log (P.p 4) + P.p 5 * Real.log (P.p 5))
  ring

/-- Gibbs inequality on an arbitrary finite set with positive weights `w` and nonnegative masses `p`. -/
lemma gibbs_sum_le {ι : Type*} (s : Finset ι) {p w : ι → ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hw : ∀ i ∈ s, 0 < w i) :
    let S := ∑ i ∈ s, p i
    let W := ∑ i ∈ s, w i
    (∑ i ∈ s, if p i = 0 then 0 else p i * Real.log (w i / p i)) ≤
      if S = 0 then 0 else S * Real.log (W / S) := by
  intro S W
  have hS_nn : 0 ≤ S := Finset.sum_nonneg hp
  by_cases hS0 : S = 0
  · simp only [hS0, ↓reduceIte]
    have hp0 : ∀ i ∈ s, p i = 0 := fun i hi => by
      have := Finset.sum_eq_zero_iff_of_nonneg hp |>.mp hS0 i hi; exact this
    refine le_of_eq (Finset.sum_eq_zero fun i hi => ?_)
    simp [hp0 i hi]
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    have hex : ∃ i ∈ s, 0 < p i := by
      by_contra hn; push Not at hn
      have : S = 0 := Finset.sum_eq_zero fun i hi => le_antisymm (hn i hi) (hp i hi)
      exact hS0 this
    rcases hex with ⟨i₀, hi₀, _⟩
    have hW_pos : 0 < W := lt_of_lt_of_le (hw i₀ hi₀)
      (Finset.single_le_sum (fun i hi => (hw i hi).le) hi₀)
    simp only [hS0, ↓reduceIte]
    have hdiff : (∑ i ∈ s, if p i = 0 then 0 else p i * Real.log (w i / p i)) - S * Real.log (W / S) =
        ∑ i ∈ s, if p i = 0 then 0 else p i * Real.log ((w i / W) / (p i / S)) := by
      have hS_split : S * Real.log (W / S) =
          ∑ i ∈ s, if p i = 0 then 0 else p i * Real.log (W / S) := by
        dsimp only [S]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : p i = 0 <;> simp [h]
      rw [hS_split, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      by_cases h : p i = 0
      · simp [h]
      · have hpi : 0 < p i := lt_of_le_of_ne (hp i hi) (Ne.symm h)
        have hwi : 0 < w i := hw i hi
        simp only [h, ↓reduceIte]
        rw [← mul_sub, ← Real.log_div (div_pos hwi hpi).ne' (div_pos hW_pos hS_pos).ne']
        congr 2; field_simp [hpi.ne', hW_pos.ne', hS_pos.ne']
    have hle0 : (∑ i ∈ s, if p i = 0 then 0 else p i * Real.log ((w i / W) / (p i / S))) ≤ 0 := by
      have hterm : ∀ i ∈ s,
          (if p i = 0 then (0 : ℝ) else p i * Real.log ((w i / W) / (p i / S))) ≤
            S * (w i / W) - p i := by
        intro i hi
        by_cases h : p i = 0
        · simp only [h, ↓reduceIte, sub_zero]; exact mul_nonneg hS_pos.le (div_nonneg (hw i hi).le hW_pos.le)
        · have hpi : 0 < p i := lt_of_le_of_ne (hp i hi) (Ne.symm h)
          simp only [h, ↓reduceIte]
          have hlog := mul_le_mul_of_nonneg_left
            (Real.log_le_sub_one_of_pos (div_pos (div_pos (hw i hi) hW_pos) (div_pos hpi hS_pos))) hpi.le
          have hR : p i * ((w i / W) / (p i / S) - 1) = S * (w i / W) - p i := by
            field_simp [hpi.ne', hW_pos.ne', hS_pos.ne']
          linarith
      calc (∑ i ∈ s, if p i = 0 then 0 else p i * Real.log ((w i / W) / (p i / S)))
          ≤ ∑ i ∈ s, (S * (w i / W) - p i) := Finset.sum_le_sum hterm
        _ = S * ((∑ i ∈ s, w i) / W) - S := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_div]
        _ = 0 := by rw [div_self hW_pos.ne', mul_one, sub_self]
    linarith

/-- Two-term Gibbs inequality without `Fin 2` `Decidable` mismatches. -/
lemma gibbs_two_le {p0 p1 w0 w1 : ℝ} (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hw0 : 0 < w0) (hw1 : 0 < w1) :
    (if p0 = 0 then 0 else p0 * Real.log (w0 / p0)) +
    (if p1 = 0 then 0 else p1 * Real.log (w1 / p1)) ≤
    if p0 + p1 = 0 then 0 else (p0 + p1) * Real.log ((w0 + w1) / (p0 + p1)) := by
  have h := gibbs_sum_le (Finset.univ : Finset Bool)
    (p := fun b => if b then p0 else p1) (w := fun b => if b then w0 else w1)
    (fun b _ => by cases b <;> assumption) (fun b _ => by cases b <;> assumption)
  dsimp only at h
  rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool] at h
  simpa only [↓reduceIte, Bool.false_eq_true] using h

/-- Binary cross-entropy identity: `binEnt q = - q log r - (1 - q) log (1 - r) - klBin q r`. -/
lemma binEnt_eq_crossEnt_sub_klBin {q r : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hr0 : 0 < r) (hr1 : r < 1) :
    binEnt q = -(q * Real.log r + (1 - q) * Real.log (1 - r)) - klBin q r := by
  unfold binEnt klBin
  simp only [Real.negMulLog_def]
  have h1 : (if q = 0 then (0 : ℝ) else q * Real.log (q / r)) = q * Real.log q - q * Real.log r := by
    by_cases h : q = 0
    · simp [h]
    · have hqp : 0 < q := lt_of_le_of_ne hq0 (Ne.symm h)
      simp only [h, ↓reduceIte, Real.log_div hqp.ne' hr0.ne']; ring
  have h2 : (if q = 1 then (0 : ℝ) else (1 - q) * Real.log ((1 - q) / (1 - r))) =
      (1 - q) * Real.log (1 - q) - (1 - q) * Real.log (1 - r) := by
    by_cases h : q = 1
    · simp [h]
    · have h1q : 0 < 1 - q := sub_pos.mpr (lt_of_le_of_ne hq1 h)
      have h1r : 0 < 1 - r := sub_pos.mpr hr1
      simp only [h, ↓reduceIte, Real.log_div h1q.ne' h1r.ne']; ring
  rw [h1, h2]; ring

/-- Nonnegativity of binary KL divergence `klBin q r ≥ 0`. -/
lemma klBin_nonneg_real {q r : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hr0 : 0 < r) (hr1 : r < 1) :
    0 ≤ klBin q r := by
  unfold klBin
  have h1 : (if q = 0 then (0 : ℝ) else q * Real.log (r / q)) ≤ r - q := by
    by_cases h : q = 0
    · simp [h]; linarith
    · have hqp : 0 < q := lt_of_le_of_ne hq0 (Ne.symm h)
      simp only [h, ↓reduceIte]
      have hlog := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hr0 hqp)) hqp.le
      have hR : q * (r / q - 1) = r - q := by field_simp [hqp.ne']
      linarith
  have h2 : (if q = 1 then (0 : ℝ) else (1 - q) * Real.log ((1 - r) / (1 - q))) ≤ (1 - r) - (1 - q) := by
    by_cases h : q = 1
    · simp [h]; linarith
    · have h1q : 0 < 1 - q := sub_pos.mpr (lt_of_le_of_ne hq1 h)
      have h1r : 0 < 1 - r := sub_pos.mpr hr1
      simp only [h, ↓reduceIte]
      have hlog := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos h1r h1q)) h1q.le
      have hR : (1 - q) * ((1 - r) / (1 - q) - 1) = (1 - r) - (1 - q) := by field_simp [h1q.ne']
      linarith
  have hn1 : (if q = 0 then (0 : ℝ) else q * Real.log (q / r)) =
      -(if q = 0 then 0 else q * Real.log (r / q)) := by
    by_cases h : q = 0
    · simp [h]
    · have hqp : 0 < q := lt_of_le_of_ne hq0 (Ne.symm h)
      simp only [h, ↓reduceIte, Real.log_div hqp.ne' hr0.ne', Real.log_div hr0.ne' hqp.ne']; ring
  have hn2 : (if q = 1 then (0 : ℝ) else (1 - q) * Real.log ((1 - q) / (1 - r))) =
      -(if q = 1 then 0 else (1 - q) * Real.log ((1 - r) / (1 - q))) := by
    by_cases h : q = 1
    · simp [h]
    · have h1q : 0 < 1 - q := sub_pos.mpr (lt_of_le_of_ne hq1 h)
      have h1r : 0 < 1 - r := sub_pos.mpr hr1
      simp only [h, ↓reduceIte, Real.log_div h1q.ne' h1r.ne', Real.log_div h1r.ne' h1q.ne']; ring
  linarith

/-- Cross-entropy decomposition of `W_six P` against any strictly interior predictor `r : Fin 4 → (0, 1)`. -/
lemma W_six_eq_neg_log_geomPred_sub_kl (P : FinDist (Fin 6)) {r : Fin 4 → ℝ}
    (hr : ∀ m, 0 < r m ∧ r m < 1) :
    W_six P =
      -(∑ c : Fin 6, P.p c * Real.log (geomPred r c)) -
      (1 / 4 : ℝ) * ∑ m : Fin 4, klBin ((P.map (cellBit m)).p false) (r m) := by
  have hcell_pr : ∀ m : Fin 4, 1 - (P.map (cellBit m)).p false =
      ∑ c : Fin 6, if cellBit m c = true then P.p c else 0 := by
    intro m
    have hsum := (P.map (cellBit m)).sum_eq_one
    rw [Fintype.sum_bool] at hsum
    have ht : (P.map (cellBit m)).p true = ∑ c : Fin 6, if cellBit m c = true then P.p c else 0 := rfl
    linarith
  have hcross : ∀ m : Fin 4,
      (P.map (cellBit m)).p false * Real.log (r m) +
        (1 - (P.map (cellBit m)).p false) * Real.log (1 - r m) =
      ∑ c : Fin 6, P.p c * Real.log (predFactor r m c) := by
    intro m
    have hF : (P.map (cellBit m)).p false = ∑ c : Fin 6, if cellBit m c = false then P.p c else 0 := rfl
    rw [hcell_pr m, hF, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    unfold predFactor
    cases cellBit m c <;> simp
  have hlog_geom : ∀ c : Fin 6, Real.log (geomPred r c) =
      (1 / 4 : ℝ) * ∑ m : Fin 4, Real.log (predFactor r m c) := by
    intro c
    unfold geomPred
    have hprod_pos : 0 < ∏ m : Fin 4, predFactor r m c :=
      Finset.prod_pos fun m _ => predFactor_pos hr m c
    rw [Real.log_rpow hprod_pos, Real.log_prod fun m _ => (predFactor_pos hr m c).ne']
  have hH_bin : ∀ m : Fin 4, P.H (cellBit m) = binEnt ((P.map (cellBit m)).p false) := fun m => by
    unfold FinDist.H FinDist.ent binEnt
    rw [Fintype.sum_bool]
    have hsum := (P.map (cellBit m)).sum_eq_one
    rw [Fintype.sum_bool] at hsum
    set q := (P.map (cellBit m)).p false
    have ht : (P.map (cellBit m)).p true = 1 - q := by linarith
    rw [ht]; ring
  unfold W_six
  have hstep : ∑ m : Fin 4, P.H (cellBit m) =
      -(∑ m : Fin 4, ∑ c : Fin 6, P.p c * Real.log (predFactor r m c)) -
      ∑ m : Fin 4, klBin ((P.map (cellBit m)).p false) (r m) := by
    have hterm : ∀ m : Fin 4, P.H (cellBit m) =
        -(∑ c : Fin 6, P.p c * Real.log (predFactor r m c)) -
        klBin ((P.map (cellBit m)).p false) (r m) := fun m => by
      rw [hH_bin m, binEnt_eq_crossEnt_sub_klBin ((P.map _).nonneg false) ((P.map _).le_one false)
        (hr m).1 (hr m).2, hcross m]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [hstep, mul_sub, mul_neg]
  congr 1
  congr 1
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hlog_geom c, ← Finset.mul_sum]; ring

lemma W_six_le_neg_log_geomPred (P : FinDist (Fin 6)) {r : Fin 4 → ℝ}
    (hr : ∀ m, 0 < r m ∧ r m < 1) :
    W_six P ≤ -(∑ c : Fin 6, P.p c * Real.log (geomPred r c)) := by
  rw [W_six_eq_neg_log_geomPred_sub_kl P hr]
  have hkl : 0 ≤ ∑ m : Fin 4, klBin ((P.map (cellBit m)).p false) (r m) :=
    Finset.sum_nonneg fun m _ => klBin_nonneg_real ((P.map _).nonneg false) ((P.map _).le_one false) (hr m).1 (hr m).2
  linarith

/-- Direction 1 of Eq. `(14) ↔ (15)`: `TwoExpTable → TwoExpPred`. -/
theorem TwoExpTable_imp_TwoExpPred {B β : ℝ} {k : Fin 6 → ℝ}
    (hB : 0 < B) (hβ : 0 < β) (hk : ∀ c, 0 < k c)
    (htbl : TwoExpTable B β k) : TwoExpPred B β k := by
  intro r hr
  let g : Fin 6 → ℝ := geomPred r
  have hg : ∀ c, 0 < g c := fun c => geomPred_pos hr c
  let u0 : ℝ := k 0 * (g 0) ^ (1 / B)
  let v : Fin 5 → ℝ := fun j => k j.succ * (g j.succ) ^ (1 / β)
  have hu0 : 0 < u0 := mul_pos (hk 0) (Real.rpow_pos_of_pos (hg 0) _)
  have hv : ∀ j : Fin 5, 0 < v j := fun j => mul_pos (hk j.succ) (Real.rpow_pos_of_pos (hg j.succ) _)
  let V : ℝ := ∑ j : Fin 5, v j
  have hV : 0 < V := Finset.sum_pos (fun j _ => hv j) ⟨0, Finset.mem_univ 0⟩
  let u1 : ℝ := V ^ (β / B)
  have hu1 : 0 < u1 := Real.rpow_pos_of_pos hV _
  let Z : ℝ := u0 + u1
  have hZ : 0 < Z := add_pos hu0 hu1
  let P : FinDist (Fin 6) :=
    { p := ![u0 / Z, (u1 / Z) * (v 0 / V), (u1 / Z) * (v 1 / V),
             (u1 / Z) * (v 2 / V), (u1 / Z) * (v 3 / V), (u1 / Z) * (v 4 / V)]
      nonneg := fun c => by
        fin_cases c
        · exact div_nonneg hu0.le hZ.le
        · exact mul_nonneg (div_nonneg hu1.le hZ.le) (div_nonneg (hv 0).le hV.le)
        · exact mul_nonneg (div_nonneg hu1.le hZ.le) (div_nonneg (hv 1).le hV.le)
        · exact mul_nonneg (div_nonneg hu1.le hZ.le) (div_nonneg (hv 2).le hV.le)
        · exact mul_nonneg (div_nonneg hu1.le hZ.le) (div_nonneg (hv 3).le hV.le)
        · exact mul_nonneg (div_nonneg hu1.le hZ.le) (div_nonneg (hv 4).le hV.le)
      sum_eq_one := by
        simp only [Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have hVs : v 0 + v 1 + v 2 + v 3 + v 4 = V := by
          dsimp only [V]; simp [Fin.sum_univ_five]
        have hZs : u0 + u1 = Z := rfl
        field_simp [hZ.ne', hV.ne']
        nlinarith }
  have hP0 : P.p 0 = u0 / Z := rfl
  have hPj : ∀ j : Fin 5, P.p j.succ = (u1 / Z) * (v j / V) := fun j => by
    fin_cases j <;> rfl
  have h1mP0 : 1 - P.p 0 = u1 / Z := by
    rw [hP0]; field_simp [hZ.ne']; dsimp only [Z]; ring
  have hP0_pos : 0 < P.p 0 := by rw [hP0]; exact div_pos hu0 hZ
  have h1mP0_pos : 0 < 1 - P.p 0 := by rw [h1mP0]; exact div_pos hu1 hZ
  have hPj_pos : ∀ j : Fin 5, 0 < P.p j.succ := fun j => by
    rw [hPj j]; exact mul_pos (div_pos hu1 hZ) (div_pos (hv j) hV)
  have hgap : B * (P.p 0 * Real.log (k 0)) + β * ∑ j : Fin 5, P.p j.succ * Real.log (k j.succ) +
      ∑ c : Fin 6, P.p c * Real.log (g c) + B * binEnt (P.p 0) + β * (P.ent - binEnt (P.p 0)) ≤ 0 := by
    have h1 := htbl P
    have h2 := W_six_le_neg_log_geomPred P hr
    linarith
  have hLHS_eq :
      B * (P.p 0 * Real.log (k 0)) + β * ∑ j : Fin 5, P.p j.succ * Real.log (k j.succ) +
      ∑ c : Fin 6, P.p c * Real.log (g c) + B * binEnt (P.p 0) + β * (P.ent - binEnt (P.p 0)) =
      B * Real.log Z := by
    have hlog_u0 : Real.log u0 = Real.log (k 0) + (1 / B) * Real.log (g 0) := by
      dsimp only [u0]; rw [Real.log_mul (hk 0).ne' (Real.rpow_pos_of_pos (hg 0) _).ne', Real.log_rpow (hg 0)]
    have hlog_v : ∀ j : Fin 5, Real.log (v j) = Real.log (k j.succ) + (1 / β) * Real.log (g j.succ) := fun j => by
      dsimp only [v]; rw [Real.log_mul (hk j.succ).ne' (Real.rpow_pos_of_pos (hg j.succ) _).ne', Real.log_rpow (hg j.succ)]
    have hlog_u1 : Real.log u1 = (β / B) * Real.log V := by
      dsimp only [u1]; rw [Real.log_rpow hV]
    have hsum_g : ∑ c : Fin 6, P.p c * Real.log (g c) =
        P.p 0 * Real.log (g 0) + ∑ j : Fin 5, P.p j.succ * Real.log (g j.succ) := by
      simp [Fin.sum_univ_six, Fin.sum_univ_five]; ring
    have hbin : binEnt (P.p 0) = -(P.p 0 * Real.log (P.p 0)) - (1 - P.p 0) * Real.log (1 - P.p 0) := by
      unfold binEnt; simp only [Real.negMulLog_def]; ring
    have htail_ent : P.ent - binEnt (P.p 0) =
        (1 - P.p 0) * Real.log (1 - P.p 0) - ∑ j : Fin 5, P.p j.succ * Real.log (P.p j.succ) := by
      rw [fin6_ent_sub_binEnt P]
      simp only [h1mP0_pos.ne', ↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by simp [(hPj_pos j).ne']
    have htail_comb :
        β * (∑ j : Fin 5, P.p j.succ * Real.log (k j.succ)) +
        (∑ j : Fin 5, P.p j.succ * Real.log (g j.succ)) -
        β * (∑ j : Fin 5, P.p j.succ * Real.log (P.p j.succ)) =
        β * (1 - P.p 0) * (Real.log V - Real.log (1 - P.p 0)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      have hpt : ∀ j : Fin 5,
          β * (P.p j.succ * Real.log (k j.succ)) + P.p j.succ * Real.log (g j.succ) -
            β * (P.p j.succ * Real.log (P.p j.succ)) =
          P.p j.succ * (β * (Real.log V - Real.log (1 - P.p 0))) := by
        intro j
        have hlp : Real.log (P.p j.succ) = Real.log (1 - P.p 0) + Real.log (v j) - Real.log V := by
          rw [hPj j, ← h1mP0, Real.log_mul h1mP0_pos.ne' (div_pos (hv j) hV).ne',
              Real.log_div (hv j).ne' hV.ne']; ring
        rw [hlp, hlog_v j]; field_simp [hβ.ne']; ring
      simp_rw [hpt, ← Finset.sum_mul, fin6_tail_sum P]; ring
    have h0_comb :
        B * (P.p 0 * Real.log (k 0)) + P.p 0 * Real.log (g 0) - B * (P.p 0 * Real.log (P.p 0)) =
        B * P.p 0 * Real.log Z := by
      have hlp0 : Real.log (P.p 0) = Real.log u0 - Real.log Z := by
        rw [hP0, Real.log_div hu0.ne' hZ.ne']
      rw [hlp0, hlog_u0]; field_simp [hB.ne']; ring
    have h1_comb :
        β * (1 - P.p 0) * (Real.log V - Real.log (1 - P.p 0)) +
        (β - B) * ((1 - P.p 0) * Real.log (1 - P.p 0)) =
        B * (1 - P.p 0) * Real.log Z := by
      have hlp1 : Real.log (1 - P.p 0) = Real.log u1 - Real.log Z := by
        rw [h1mP0, Real.log_div hu1.ne' hZ.ne']
      rw [hlp1, hlog_u1]; field_simp [hB.ne']; ring
    rw [hsum_g, htail_ent, hbin]
    linarith
  rw [hLHS_eq] at hgap
  have hlogZ : Real.log Z ≤ 0 := by nlinarith
  have := Real.exp_le_exp.mpr hlogZ
  rw [Real.exp_log hZ, Real.exp_zero] at this
  exact this

/-- Direction 2 of Eq. `(14) ↔ (15)`: `TwoExpPred → TwoExpTable`. -/
theorem TwoExpPred_imp_TwoExpTable {B β : ℝ} {k : Fin 6 → ℝ}
    (hB : 0 < B) (hβ : 0 < β) (hk : ∀ c, 0 < k c)
    (hpred : TwoExpPred B β k) : TwoExpTable B β k := by
  intro P
  -- First, for any interior predictor `r`, Gibbs twice gives LHS + B binEnt + β tailEnt ≤ - ∑ P_c log g_c.
  have hfor_r : ∀ r : Fin 4 → ℝ, (∀ m, 0 < r m ∧ r m < 1) →
      B * (P.p 0 * Real.log (k 0)) + β * ∑ j : Fin 5, P.p j.succ * Real.log (k j.succ) +
        B * binEnt (P.p 0) + β * (P.ent - binEnt (P.p 0)) ≤
      -(∑ c : Fin 6, P.p c * Real.log (geomPred r c)) := by
    intro r hr
    let g : Fin 6 → ℝ := geomPred r
    have hg : ∀ c, 0 < g c := fun c => geomPred_pos hr c
    let u0 : ℝ := k 0 * (g 0) ^ (1 / B)
    let v : Fin 5 → ℝ := fun j => k j.succ * (g j.succ) ^ (1 / β)
    have hu0 : 0 < u0 := mul_pos (hk 0) (Real.rpow_pos_of_pos (hg 0) _)
    have hv : ∀ j : Fin 5, 0 < v j := fun j => mul_pos (hk j.succ) (Real.rpow_pos_of_pos (hg j.succ) _)
    let V : ℝ := ∑ j : Fin 5, v j
    have hV : 0 < V := Finset.sum_pos (fun j _ => hv j) ⟨0, Finset.mem_univ 0⟩
    let u1 : ℝ := V ^ (β / B)
    have hu1 : 0 < u1 := Real.rpow_pos_of_pos hV _
    have hZ_le : u0 + u1 ≤ 1 := hpred r hr
    have hZ_pos : 0 < u0 + u1 := add_pos hu0 hu1
    have hlog_u0 : Real.log u0 = Real.log (k 0) + (1 / B) * Real.log (g 0) := by
      dsimp only [u0]; rw [Real.log_mul (hk 0).ne' (Real.rpow_pos_of_pos (hg 0) _).ne', Real.log_rpow (hg 0)]
    have hlog_v : ∀ j : Fin 5, Real.log (v j) = Real.log (k j.succ) + (1 / β) * Real.log (g j.succ) := fun j => by
      dsimp only [v]; rw [Real.log_mul (hk j.succ).ne' (Real.rpow_pos_of_pos (hg j.succ) _).ne', Real.log_rpow (hg j.succ)]
    have hlog_u1 : Real.log u1 = (β / B) * Real.log V := by
      dsimp only [u1]; rw [Real.log_rpow hV]
    -- Gibbs 1 on the 5 tail cells:
    have hg1 := gibbs_sum_le (Finset.univ : Finset (Fin 5)) (p := fun j => P.p j.succ) (w := v)
      (fun j _ => P.nonneg j.succ) (fun j _ => hv j)
    dsimp only at hg1
    rw [fin6_tail_sum P] at hg1
    -- Gibbs 2 on `{0, 1}` with `(P.p 0, 1 - P.p 0)` vs `(u0, u1)`:
    have hg2 := gibbs_two_le (p0 := P.p 0) (p1 := 1 - P.p 0) (P.nonneg 0) (by linarith [P.le_one 0]) hu0 hu1
    simp only [add_sub_cancel, one_ne_zero, ↓reduceIte, one_mul, div_one] at hg2
    have hlogZ_le0 : Real.log (u0 + u1) ≤ 0 := Real.log_nonpos hZ_pos.le hZ_le
    -- Convert `hg1` and `hg2` into our exact sum!
    have hg1_rw : (∑ j : Fin 5, if P.p j.succ = 0 then 0 else P.p j.succ * Real.log (v j / P.p j.succ)) =
        (∑ j : Fin 5, P.p j.succ * Real.log (k j.succ)) + (1 / β) * (∑ j : Fin 5, P.p j.succ * Real.log (g j.succ)) -
        ∑ j : Fin 5, (if P.p j.succ = 0 then 0 else P.p j.succ * Real.log (P.p j.succ)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : P.p j.succ = 0
      · simp [h]
      · have hpos : 0 < P.p j.succ := lt_of_le_of_ne (P.nonneg j.succ) (Ne.symm h)
        simp only [h, ↓reduceIte, Real.log_div (hv j).ne' hpos.ne', hlog_v j]; ring
    have hg1_rhs : (if 1 - P.p 0 = 0 then (0 : ℝ) else (1 - P.p 0) * Real.log (V / (1 - P.p 0))) =
        (1 - P.p 0) * Real.log V - (if 1 - P.p 0 = 0 then 0 else (1 - P.p 0) * Real.log (1 - P.p 0)) := by
      by_cases h : 1 - P.p 0 = 0
      · simp [h]
      · have hpos : 0 < 1 - P.p 0 := lt_of_le_of_ne (by linarith [P.le_one 0]) (Ne.symm h)
        simp only [h, ↓reduceIte, Real.log_div hV.ne' hpos.ne']; ring
    have hg1_scaled :
        β * (∑ j : Fin 5, P.p j.succ * Real.log (k j.succ)) + (∑ j : Fin 5, P.p j.succ * Real.log (g j.succ)) +
          β * (P.ent - binEnt (P.p 0)) ≤ β * (1 - P.p 0) * Real.log V := by
      rw [hg1_rw, hg1_rhs] at hg1
      have hmul := mul_le_mul_of_nonneg_left hg1 hβ.le
      rw [fin6_ent_sub_binEnt P]
      have hcancel : β * ((1 / β) * ∑ j : Fin 5, P.p j.succ * Real.log (g j.succ)) =
          ∑ j : Fin 5, P.p j.succ * Real.log (g j.succ) := by field_simp [hβ.ne']
      linarith
    have hg2_t0 : (if P.p 0 = 0 then (0 : ℝ) else P.p 0 * Real.log (u0 / P.p 0)) =
        P.p 0 * Real.log (k 0) + (1 / B) * (P.p 0 * Real.log (g 0)) -
        (if P.p 0 = 0 then 0 else P.p 0 * Real.log (P.p 0)) := by
      by_cases h : P.p 0 = 0
      · simp [h]
      · have hpos : 0 < P.p 0 := lt_of_le_of_ne (P.nonneg 0) (Ne.symm h)
        simp only [h, ↓reduceIte, Real.log_div hu0.ne' hpos.ne', hlog_u0]; ring
    have hg2_t1 : (if 1 - P.p 0 = 0 then (0 : ℝ) else (1 - P.p 0) * Real.log (u1 / (1 - P.p 0))) =
        (β / B) * ((1 - P.p 0) * Real.log V) -
        (if P.p 0 = 1 then 0 else (1 - P.p 0) * Real.log (1 - P.p 0)) := by
      by_cases h : P.p 0 = 1
      · simp [h]
      · have hne : 1 - P.p 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
        have hpos : 0 < 1 - P.p 0 := lt_of_le_of_ne (by linarith [P.le_one 0]) (Ne.symm hne)
        simp only [h, hne, ↓reduceIte, Real.log_div hu1.ne' hpos.ne', hlog_u1]; ring
    have hg2_scaled :
        B * (P.p 0 * Real.log (k 0)) + P.p 0 * Real.log (g 0) +
          β * (1 - P.p 0) * Real.log V + B * binEnt (P.p 0) ≤ 0 := by
      rw [hg2_t0, hg2_t1] at hg2
      have hmul := mul_le_mul_of_nonneg_left (hg2.trans hlogZ_le0) hB.le
      unfold binEnt; simp only [Real.negMulLog_def]
      have hi1 : (if P.p 0 = 0 then (0 : ℝ) else P.p 0 * Real.log (P.p 0)) = P.p 0 * Real.log (P.p 0) :=
        ite_mul_log _
      have hi2 : (if P.p 0 = 1 then (0 : ℝ) else (1 - P.p 0) * Real.log (1 - P.p 0)) =
          (1 - P.p 0) * Real.log (1 - P.p 0) := by
        by_cases h1 : P.p 0 = 1 <;> simp [h1]
      rw [hi1, hi2] at hmul
      have hc1 : B * ((1 / B) * (P.p 0 * Real.log (g 0))) = P.p 0 * Real.log (g 0) := by field_simp [hB.ne']
      have hc2 : B * ((β / B) * ((1 - P.p 0) * Real.log V)) = β * (1 - P.p 0) * Real.log V := by field_simp [hB.ne']
      linarith
    have hsum_g : ∑ c : Fin 6, P.p c * Real.log (g c) =
        P.p 0 * Real.log (g 0) + ∑ j : Fin 5, P.p j.succ * Real.log (g j.succ) := by
      simp [Fin.sum_univ_six, Fin.sum_univ_five]; ring
    linarith
  -- Now take `r_ε m = (1 - ε) * q m + ε / 2` and let `ε → 0⁺`!
  let q : Fin 4 → ℝ := fun m => (P.map (cellBit m)).p false
  let rEps : ℝ → Fin 4 → ℝ := fun ε m => (1 - ε) * q m + ε * (1 / 2)
  have hbound_eps : ∀ ε : ℝ, 0 < ε → ε < 1 →
      B * (P.p 0 * Real.log (k 0)) + β * ∑ j : Fin 5, P.p j.succ * Real.log (k j.succ) +
        B * binEnt (P.p 0) + β * (P.ent - binEnt (P.p 0)) ≤
      (1 / 4 : ℝ) * ∑ m : Fin 4,
        -(q m * Real.log (rEps ε m) + (1 - q m) * Real.log (1 - rEps ε m)) := by
    intro ε hε0 hε1
    have hr : ∀ m, 0 < rEps ε m ∧ rEps ε m < 1 := fun m => by
      have hq0 : 0 ≤ q m := (P.map _).nonneg false
      have hq1 : q m ≤ 1 := (P.map _).le_one false
      dsimp only [rEps]; constructor <;> nlinarith
    have h := hfor_r (rEps ε) hr
    have hneg_eq : -(∑ c : Fin 6, P.p c * Real.log (geomPred (rEps ε) c)) =
        (1 / 4 : ℝ) * ∑ m : Fin 4,
          -(q m * Real.log (rEps ε m) + (1 - q m) * Real.log (1 - rEps ε m)) := by
      have hW := W_six_eq_neg_log_geomPred_sub_kl P hr
      have hH_bin : ∀ m : Fin 4, P.H (cellBit m) = binEnt (q m) := fun m => by
        unfold FinDist.H FinDist.ent binEnt
        rw [Fintype.sum_bool]
        have hsum := (P.map (cellBit m)).sum_eq_one
        rw [Fintype.sum_bool] at hsum
        have ht : (P.map (cellBit m)).p true = 1 - q m := by linarith
        rw [ht]; ring
      have hstep : W_six P + (1 / 4 : ℝ) * ∑ m : Fin 4, klBin (q m) (rEps ε m) =
          (1 / 4 : ℝ) * ∑ m : Fin 4,
            -(q m * Real.log (rEps ε m) + (1 - q m) * Real.log (1 - rEps ε m)) := by
        unfold W_six
        rw [← mul_add, ← Finset.sum_add_distrib]
        congr 1; refine Finset.sum_congr rfl fun m _ => ?_
        rw [hH_bin m, binEnt_eq_crossEnt_sub_klBin ((P.map _).nonneg false) ((P.map _).le_one false)
          (hr m).1 (hr m).2]; ring
      linarith
    linarith
  -- Show each term `-(q m * log (rEps ε m) + (1 - q m) * log (1 - rEps ε m)) → binEnt (q m)` as `ε → 0⁺`.
  have htend_m : ∀ m : Fin 4,
      Filter.Tendsto (fun ε : ℝ => -(q m * Real.log (rEps ε m) + (1 - q m) * Real.log (1 - rEps ε m)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (binEnt (q m))) := by
    intro m
    have hq0 : 0 ≤ q m := (P.map _).nonneg false
    have hq1 : q m ≤ 1 := (P.map _).le_one false
    have hlim_r : Filter.Tendsto (fun ε : ℝ => rEps ε m) (nhdsWithin 0 (Set.Ioi 0)) (nhds (q m)) := by
      have hcont : Continuous (fun ε : ℝ => (1 - ε) * q m + ε * (1 / 2)) := by fun_prop
      have ht := (hcont.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa [rEps] using ht
    have hlim_1r : Filter.Tendsto (fun ε : ℝ => 1 - rEps ε m) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 - q m)) :=
      tendsto_const_nhds.sub hlim_r
    have ht1 : Filter.Tendsto (fun ε : ℝ => q m * Real.log (rEps ε m))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (q m * Real.log (q m))) := by
      by_cases h0 : q m = 0
      · simp [h0]
      · exact tendsto_const_nhds.mul ((Real.continuousAt_log h0).tendsto.comp hlim_r)
    have ht2 : Filter.Tendsto (fun ε : ℝ => (1 - q m) * Real.log (1 - rEps ε m))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 - q m) * Real.log (1 - q m))) := by
      by_cases h1 : q m = 1
      · simp [h1]
      · have hne : 1 - q m ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
        exact tendsto_const_nhds.mul ((Real.continuousAt_log hne).tendsto.comp hlim_1r)
    have hcomb := (ht1.add ht2).neg
    convert hcomb using 1
    unfold binEnt; simp only [Real.negMulLog_def]; ring_nf
  have htend_W : Filter.Tendsto
      (fun ε : ℝ => (1 / 4 : ℝ) * ∑ m : Fin 4,
        -(q m * Real.log (rEps ε m) + (1 - q m) * Real.log (1 - rEps ε m)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (W_six P)) := by
    have hsum : Filter.Tendsto
        (fun ε : ℝ => ∑ m : Fin 4, -(q m * Real.log (rEps ε m) + (1 - q m) * Real.log (1 - rEps ε m)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (∑ m : Fin 4, binEnt (q m))) := by
      simp_rw [Fin.sum_univ_four]
      exact (((htend_m 0).add (htend_m 1)).add (htend_m 2)).add (htend_m 3)
    have hmul := (tendsto_const_nhds (x := (1 / 4 : ℝ))).mul hsum
    convert hmul using 1
    congr 1
    unfold W_six
    congr 1; refine Finset.sum_congr rfl fun m _ => ?_
    unfold FinDist.H FinDist.ent binEnt
    rw [Fintype.sum_bool]
    have hsum1 := (P.map (cellBit m)).sum_eq_one
    rw [Fintype.sum_bool] at hsum1
    have ht : (P.map (cellBit m)).p true = 1 - q m := by linarith
    rw [ht]; ring
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      B * (P.p 0 * Real.log (k 0)) + β * ∑ j : Fin 5, P.p j.succ * Real.log (k j.succ) +
        B * binEnt (P.p 0) + β * (P.ent - binEnt (P.p 0)) ≤
      (1 / 4 : ℝ) * ∑ m : Fin 4,
        -(q m * Real.log (rEps ε m) + (1 - q m) * Real.log (1 - rEps ε m)) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with ε hε0 hε1
    exact hbound_eps ε hε0 hε1
  have hlim_le := ge_of_tendsto htend_W hev
  linarith

/-! ### 2. Ten-Cell Grouping, Symmetries & Vertex Mixing Convexity (Section 7) -/

/-- Group compatible 10-cell weights `k : Fin 4 × Fin 4 → ℝ` into 6 cell totals. -/
def group6 (k : Fin 4 × Fin 4 → ℝ) (c : Fin 6) : ℝ :=
  match c.val with
  | 0 => k (0, 0)
  | 1 => k (1, 1)
  | 2 => k (1, 2)
  | 3 => k (2, 1)
  | 4 => k (2, 2)
  | _ => k (1, 3) + k (2, 3) + k (3, 1) + k (3, 2) + k (3, 3)

lemma group6_eq_sum (k : Fin 4 × Fin 4 → ℝ) (c : Fin 6) :
    group6 k c = ∑ p : Fin 4 × Fin 4, if isCompat p.1 p.2 = true ∧ cellOf p = c then k p else 0 := by
  rw [Fintype.sum_prod_type]
  fin_cases c <;> simp [Fin.sum_univ_four, group6, isCompat, cellOf]
  ring

lemma group6_pos {k : Fin 4 × Fin 4 → ℝ} (hk : ∀ p, isCompat p.1 p.2 = true → 0 < k p) (c : Fin 6) :
    0 < group6 k c := by
  fin_cases c
  · exact hk (0, 0) (by decide)
  · exact hk (1, 1) (by decide)
  · exact hk (1, 2) (by decide)
  · exact hk (2, 1) (by decide)
  · exact hk (2, 2) (by decide)
  · change 0 < k (1, 3) + k (2, 3) + k (3, 1) + k (3, 2) + k (3, 3)
    have h1 := hk (1, 3) (by decide)
    have h2 := hk (2, 3) (by decide)
    have h3 := hk (3, 1) (by decide)
    have h4 := hk (3, 2) (by decide)
    have h5 := hk (3, 3) (by decide)
    linarith

/-- Monotonicity of `TwoExpTable` in the 6-cell weights `k ≤ k'`. -/
lemma TwoExpTable.mono {B β : ℝ} {k k' : Fin 6 → ℝ}
    (hB : 0 ≤ B) (hβ : 0 ≤ β) (hk : ∀ c, 0 < k c) (hle : ∀ c, k c ≤ k' c)
    (h : TwoExpTable B β k') : TwoExpTable B β k := by
  intro P
  have h0 : P.p 0 * Real.log (k 0) ≤ P.p 0 * Real.log (k' 0) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log (hk 0) (hle 0)) (P.nonneg 0)
  have htail : ∑ j : Fin 5, P.p j.succ * Real.log (k j.succ) ≤
      ∑ j : Fin 5, P.p j.succ * Real.log (k' j.succ) :=
    Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (Real.log_le_log (hk j.succ) (hle j.succ)) (P.nonneg j.succ)
  have := h P
  nlinarith

/-- Monotonicity of `TwoExpPred` in the 6-cell weights `k ≤ k'`. -/
lemma TwoExpPred.mono {B β : ℝ} {k k' : Fin 6 → ℝ}
    (hB : 0 < B) (hβ : 0 < β) (hk : ∀ c, 0 ≤ k c) (hle : ∀ c, k c ≤ k' c)
    (h : TwoExpPred B β k') : TwoExpPred B β k := by
  intro r hr
  have hg : ∀ c, 0 < geomPred r c := fun c => geomPred_pos hr c
  have h0 : k 0 * (geomPred r 0) ^ (1 / B) ≤ k' 0 * (geomPred r 0) ^ (1 / B) :=
    mul_le_mul_of_nonneg_right (hle 0) (Real.rpow_nonneg (hg 0).le _)
  have hs : ∑ j : Fin 5, k j.succ * (geomPred r j.succ) ^ (1 / β) ≤
      ∑ j : Fin 5, k' j.succ * (geomPred r j.succ) ^ (1 / β) :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hle j.succ) (Real.rpow_nonneg (hg j.succ).le _)
  have hs_nn : 0 ≤ ∑ j : Fin 5, k j.succ * (geomPred r j.succ) ^ (1 / β) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hk j.succ) (Real.rpow_nonneg (hg j.succ).le _)
  have hp : (∑ j : Fin 5, k j.succ * (geomPred r j.succ) ^ (1 / β)) ^ (β / B) ≤
      (∑ j : Fin 5, k' j.succ * (geomPred r j.succ) ^ (1 / β)) ^ (β / B) :=
    Real.rpow_le_rpow hs_nn hs (div_nonneg hβ.le hB.le)
  linarith [h r hr]

/-- Transpose symmetry of `TwoExpPred` on 10-cell weights. -/
lemma TwoExpPred.symm {B β : ℝ} {k : Fin 4 × Fin 4 → ℝ}
    (h : TwoExpPred B β (group6 k)) :
    TwoExpPred B β (group6 (fun p => k (p.2, p.1))) := by
  intro r hr
  let r' : Fin 4 → ℝ := ![r 0, r 2, r 1, r 3]
  have hr' : ∀ m, 0 < r' m ∧ r' m < 1 := fun m => by fin_cases m <;> simpa [r'] using hr _
  have hpr : ∀ c : Fin 6,
      (∏ m : Fin 4, predFactor r' m c) =
      match c.val with
      | 2 => ∏ m : Fin 4, predFactor r m 3
      | 3 => ∏ m : Fin 4, predFactor r m 2
      | _ => ∏ m : Fin 4, predFactor r m c := fun c => by
    fin_cases c <;>
      simp [Fin.prod_univ_four, predFactor, cellBit, r', -mul_eq_mul_right_iff, -mul_eq_mul_left_iff] <;> ring
  have hg : ∀ c : Fin 6,
      geomPred r' c = match c.val with | 2 => geomPred r 3 | 3 => geomPred r 2 | _ => geomPred r c := fun c => by
    unfold geomPred; rw [hpr c]; fin_cases c <;> rfl
  have huse := h r' hr'
  have hsum_eq : (∑ j : Fin 5, group6 (fun p => k (p.2, p.1)) j.succ * geomPred r j.succ ^ (1 / β)) =
      ∑ j : Fin 5, group6 k j.succ * geomPred r' j.succ ^ (1 / β) := by
    simp only [Fin.sum_univ_five]
    change k (1, 1) * geomPred r 1 ^ (1 / β) + k (2, 1) * geomPred r 2 ^ (1 / β) +
        k (1, 2) * geomPred r 3 ^ (1 / β) + k (2, 2) * geomPred r 4 ^ (1 / β) +
        (k (3, 1) + k (3, 2) + k (1, 3) + k (2, 3) + k (3, 3)) * geomPred r 5 ^ (1 / β) =
      k (1, 1) * geomPred r' 1 ^ (1 / β) + k (1, 2) * geomPred r' 2 ^ (1 / β) +
        k (2, 1) * geomPred r' 3 ^ (1 / β) + k (2, 2) * geomPred r' 4 ^ (1 / β) +
        (k (1, 3) + k (2, 3) + k (3, 1) + k (3, 2) + k (3, 3)) * geomPred r' 5 ^ (1 / β)
    have h1 : geomPred r' 1 = geomPred r 1 := hg 1
    have h2 : geomPred r' 2 = geomPred r 3 := hg 2
    have h3 : geomPred r' 3 = geomPred r 2 := hg 3
    have h4 : geomPred r' 4 = geomPred r 4 := hg 4
    have h5 : geomPred r' 5 = geomPred r 5 := hg 5
    rw [h1, h2, h3, h4, h5]; ring
  have h0_eq : group6 (fun p => k (p.2, p.1)) 0 * geomPred r 0 ^ (1 / B) =
      group6 k 0 * geomPred r' 0 ^ (1 / B) := by
    have h0 : geomPred r' 0 = geomPred r 0 := hg 0
    rw [h0]; rfl
  rw [h0_eq, hsum_eq]; exact huse

/-- Swap index `1 ↔ 2` on `Fin 4`. -/
def swapIdx (s : Fin 4) : Fin 4 :=
  match s.val with
  | 0 => 0
  | 1 => 2
  | 2 => 1
  | _ => 3

/-- Left arm-swap symmetry of `TwoExpPred` on 10-cell weights. -/
lemma TwoExpPred.swapLeft {B β : ℝ} {k : Fin 4 × Fin 4 → ℝ}
    (h : TwoExpPred B β (group6 k)) :
    TwoExpPred B β (group6 (fun p => k (swapIdx p.1, p.2))) := by
  intro r hr
  let r' : Fin 4 → ℝ := ![r 2, r 3, r 0, r 1]
  have hr' : ∀ m, 0 < r' m ∧ r' m < 1 := fun m => by fin_cases m <;> simpa [r'] using hr _
  have hpr : ∀ c : Fin 6,
      (∏ m : Fin 4, predFactor r' m c) =
      match c.val with
      | 1 => ∏ m : Fin 4, predFactor r m 3
      | 2 => ∏ m : Fin 4, predFactor r m 4
      | 3 => ∏ m : Fin 4, predFactor r m 1
      | 4 => ∏ m : Fin 4, predFactor r m 2
      | _ => ∏ m : Fin 4, predFactor r m c := fun c => by
    fin_cases c <;>
      simp [Fin.prod_univ_four, predFactor, cellBit, r', -mul_eq_mul_right_iff, -mul_eq_mul_left_iff] <;> ring
  have hg : ∀ c : Fin 6,
      geomPred r' c = match c.val with
        | 1 => geomPred r 3 | 2 => geomPred r 4
        | 3 => geomPred r 1 | 4 => geomPred r 2 | _ => geomPred r c := fun c => by
    unfold geomPred; rw [hpr c]; fin_cases c <;> rfl
  have huse := h r' hr'
  have hsum_eq : (∑ j : Fin 5, group6 (fun p => k (swapIdx p.1, p.2)) j.succ * geomPred r j.succ ^ (1 / β)) =
      ∑ j : Fin 5, group6 k j.succ * geomPred r' j.succ ^ (1 / β) := by
    simp only [Fin.sum_univ_five]
    change k (2, 1) * geomPred r 1 ^ (1 / β) + k (2, 2) * geomPred r 2 ^ (1 / β) +
        k (1, 1) * geomPred r 3 ^ (1 / β) + k (1, 2) * geomPred r 4 ^ (1 / β) +
        (k (2, 3) + k (1, 3) + k (3, 1) + k (3, 2) + k (3, 3)) * geomPred r 5 ^ (1 / β) =
      k (1, 1) * geomPred r' 1 ^ (1 / β) + k (1, 2) * geomPred r' 2 ^ (1 / β) +
        k (2, 1) * geomPred r' 3 ^ (1 / β) + k (2, 2) * geomPred r' 4 ^ (1 / β) +
        (k (1, 3) + k (2, 3) + k (3, 1) + k (3, 2) + k (3, 3)) * geomPred r' 5 ^ (1 / β)
    have h1 : geomPred r' 1 = geomPred r 3 := hg 1
    have h2 : geomPred r' 2 = geomPred r 4 := hg 2
    have h3 : geomPred r' 3 = geomPred r 1 := hg 3
    have h4 : geomPred r' 4 = geomPred r 2 := hg 4
    have h5 : geomPred r' 5 = geomPred r 5 := hg 5
    rw [h1, h2, h3, h4, h5]; ring
  have h0_eq : group6 (fun p => k (swapIdx p.1, p.2)) 0 * geomPred r 0 ^ (1 / B) =
      group6 k 0 * geomPred r' 0 ^ (1 / B) := by
    have h0 : geomPred r' 0 = geomPred r 0 := hg 0
    rw [h0]; rfl
  rw [h0_eq, hsum_eq]; exact huse

/-- Right arm-swap symmetry of `TwoExpPred` on 10-cell weights. -/
lemma TwoExpPred.swapRight {B β : ℝ} {k : Fin 4 × Fin 4 → ℝ}
    (h : TwoExpPred B β (group6 k)) :
    TwoExpPred B β (group6 (fun p => k (p.1, swapIdx p.2))) :=
  TwoExpPred.symm (TwoExpPred.swapLeft (TwoExpPred.symm h))

/-- Finite-sum Minkowski inequality in `ℓ^p` for `p ≥ 1`. -/
lemma finset_Lp_sum_le {ι κ : Type*} (s : Finset ι) (t : Finset κ) {p : ℝ} (hp : 1 ≤ p)
    {a : ι → κ → ℝ} (ha : ∀ i ∈ s, ∀ j ∈ t, 0 ≤ a i j) :
    (∑ j ∈ t, (∑ i ∈ s, a i j) ^ p) ^ (1 / p) ≤
      ∑ i ∈ s, (∑ j ∈ t, (a i j) ^ p) ^ (1 / p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hp0 : p ≠ 0 := by linarith
    simp [Real.zero_rpow hp0, Real.zero_rpow (inv_ne_zero hp0)]
  | insert i₀ s hi₀ ih =>
    have ha_s : ∀ i ∈ s, ∀ j ∈ t, 0 ≤ a i j := fun i hi j hj => ha i (Finset.mem_insert_of_mem hi) j hj
    have ha_i0 : ∀ j ∈ t, 0 ≤ a i₀ j := fun j hj => ha i₀ (Finset.mem_insert_self i₀ s) j hj
    have hsum_nn : ∀ j ∈ t, 0 ≤ ∑ i ∈ s, a i j := fun j hj => Finset.sum_nonneg fun i hi => ha_s i hi j hj
    have hstep := Real.Lp_add_le t (f := a i₀) (g := fun j => ∑ i ∈ s, a i j) hp
    have hsimp_L : (∑ j ∈ t, |a i₀ j + ∑ i ∈ s, a i j| ^ p) ^ (1 / p) =
        (∑ j ∈ t, (∑ i ∈ insert i₀ s, a i j) ^ p) ^ (1 / p) := by
      congr 1; refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.sum_insert hi₀, abs_of_nonneg (add_nonneg (ha_i0 j hj) (hsum_nn j hj))]
    have hsimp_R1 : (∑ j ∈ t, |a i₀ j| ^ p) ^ (1 / p) = (∑ j ∈ t, (a i₀ j) ^ p) ^ (1 / p) := by
      congr 1; refine Finset.sum_congr rfl fun j hj => by rw [abs_of_nonneg (ha_i0 j hj)]
    have hsimp_R2 : (∑ j ∈ t, |∑ i ∈ s, a i j| ^ p) ^ (1 / p) =
        (∑ j ∈ t, (∑ i ∈ s, a i j) ^ p) ^ (1 / p) := by
      congr 1; refine Finset.sum_congr rfl fun j hj => by rw [abs_of_nonneg (hsum_nn j hj)]
    rw [hsimp_L, hsimp_R1, hsimp_R2] at hstep
    rw [Finset.sum_insert hi₀]
    linarith [ih ha_s]

/-- **Section 7 Convexity on 10-cell weights**:
If `k 0 ≤ ∑ c_u K_u 0` and `(k p)^(β/B) ≤ ∑ c_u (K_u p)^(β/B)` on all 9 nonzero compatible cells,
then `TwoExpPred B β (group6 (K u))` for all `u` implies `TwoExpPred B β (group6 k)`. -/
theorem TwoExpPred_convex10 {ι : Type*} [Fintype ι] {B β : ℝ}
    (hB : 0 < B) (hβ : 0 < β) (hβB : β ≤ B)
    {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) (hcsum : ∑ i, c i = 1)
    {K : ι → Fin 4 × Fin 4 → ℝ} (hKpos : ∀ i p, isCompat p.1 p.2 = true → 0 ≤ K i p)
    {k : Fin 4 × Fin 4 → ℝ} (hkpos : ∀ p, isCompat p.1 p.2 = true → 0 ≤ k p)
    (h0 : k (0, 0) ≤ ∑ i, c i * K i (0, 0))
    (htail : ∀ p : Fin 4 × Fin 4, isCompat p.1 p.2 = true → p ≠ (0, 0) →
      (k p) ^ (β / B) ≤ ∑ i, c i * (K i p) ^ (β / B))
    (hK : ∀ i, TwoExpPred B β (group6 (K i))) :
    TwoExpPred B β (group6 k) := by
  intro r hr
  let g : Fin 6 → ℝ := geomPred r
  have hg : ∀ s, 0 < g s := fun s => geomPred_pos hr s
  let tCells : Finset (Fin 4 × Fin 4) :=
    Finset.univ.filter (fun p : Fin 4 × Fin 4 => isCompat p.1 p.2 = true ∧ p ≠ (0, 0))
  have hcell_sum : ∀ w : Fin 4 × Fin 4 → ℝ,
      ∑ j : Fin 5, group6 w j.succ * (g j.succ) ^ (1 / β) =
      ∑ p ∈ tCells, w p * (g (cellOf p)) ^ (1 / β) := by
    intro w
    have hsum_filter : ∑ p ∈ tCells, w p * (g (cellOf p)) ^ (1 / β) =
        ∑ p : Fin 4 × Fin 4, if isCompat p.1 p.2 = true ∧ p ≠ (0, 0) then w p * (g (cellOf p)) ^ (1 / β) else 0 := by
      rw [Finset.sum_filter]
    rw [hsum_filter, Fintype.sum_prod_type]
    simp [Fin.sum_univ_five, Fin.sum_univ_four, group6, isCompat, cellOf]
    ring
  set pExp : ℝ := B / β
  have hp1 : 1 ≤ pExp := (one_le_div hβ).mpr hβB
  have h1p : 1 / pExp = β / B := by simp only [pExp, one_div_div]
  have hrew_pow : ∀ (x y : ℝ), 0 ≤ x → 0 < y →
      x * y ^ (1 / β) = (x ^ (β / B) * y ^ (1 / B)) ^ pExp := by
    intro x y hx hy
    rw [Real.mul_rpow (Real.rpow_nonneg hx _) (Real.rpow_nonneg hy.le _),
        ← Real.rpow_mul hx, ← Real.rpow_mul hy.le]
    have h1 : (β / B) * pExp = 1 := by simp only [pExp]; field_simp [hB.ne', hβ.ne']
    have h2 : (1 / B) * pExp = 1 / β := by simp only [pExp]; field_simp [hB.ne', hβ.ne']
    rw [h1, h2, Real.rpow_one]
  let a : ι → (Fin 4 × Fin 4) → ℝ := fun i q =>
    c i * (K i q) ^ (β / B) * (g (cellOf q)) ^ (1 / B)
  have ha_nn : ∀ i ∈ (Finset.univ : Finset ι), ∀ q ∈ tCells, 0 ≤ a i q := fun i _ q hq => by
    have hqc : isCompat q.1 q.2 = true := (Finset.mem_filter.mp hq).2.1
    exact mul_nonneg (mul_nonneg (hc i) (Real.rpow_nonneg (hKpos i q hqc) _))
      (Real.rpow_nonneg (hg _).le _)
  have hterm_le : ∀ q ∈ tCells,
      k q * (g (cellOf q)) ^ (1 / β) ≤ (∑ i : ι, a i q) ^ pExp := by
    intro q hq
    rcases (Finset.mem_filter.mp hq).2 with ⟨hqc, hq0⟩
    rw [hrew_pow (k q) (g (cellOf q)) (hkpos q hqc) (hg _)]
    refine Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg (hkpos q hqc) _) (Real.rpow_nonneg (hg _).le _)) ?_
      (by linarith)
    have h1 := mul_le_mul_of_nonneg_right (htail q hqc hq0) (Real.rpow_nonneg (hg (cellOf q)).le (1 / B))
    rw [Finset.sum_mul] at h1
    exact h1
  have hMink := finset_Lp_sum_le Finset.univ tCells hp1 ha_nn
  rw [h1p] at hMink
  have hRHS_i : ∀ i : ι,
      (∑ q ∈ tCells, (a i q) ^ pExp) ^ (β / B) =
      c i * (∑ j : Fin 5, group6 (K i) j.succ * (g j.succ) ^ (1 / β)) ^ (β / B) := by
    intro i
    have hinner : ∑ q ∈ tCells, (a i q) ^ pExp =
        (c i) ^ pExp * ∑ q ∈ tCells, K i q * (g (cellOf q)) ^ (1 / β) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q hq => ?_
      have hqc : isCompat q.1 q.2 = true := (Finset.mem_filter.mp hq).2.1
      dsimp only [a]
      rw [mul_assoc, Real.mul_rpow (hc i) (mul_nonneg (Real.rpow_nonneg (hKpos i q hqc) _) (Real.rpow_nonneg (hg _).le _)),
          ← hrew_pow (K i q) (g (cellOf q)) (hKpos i q hqc) (hg _)]
    rw [hinner, Real.mul_rpow (Real.rpow_nonneg (hc i) _)
        (Finset.sum_nonneg fun q hq => mul_nonneg (hKpos i q (Finset.mem_filter.mp hq).2.1) (Real.rpow_nonneg (hg _).le _)),
        ← Real.rpow_mul (hc i)]
    have h1 : pExp * (β / B) = 1 := by simp only [pExp]; field_simp [hB.ne', hβ.ne']
    rw [h1, Real.rpow_one, ← hcell_sum (K i)]
  have htail_bound :
      (∑ j : Fin 5, group6 k j.succ * (g j.succ) ^ (1 / β)) ^ (β / B) ≤
      ∑ i : ι, c i * (∑ j : Fin 5, group6 (K i) j.succ * (g j.succ) ^ (1 / β)) ^ (β / B) := by
    rw [hcell_sum k]
    calc (∑ q ∈ tCells, k q * (g (cellOf q)) ^ (1 / β)) ^ (β / B)
        ≤ (∑ q ∈ tCells, (∑ i : ι, a i q) ^ pExp) ^ (β / B) :=
          Real.rpow_le_rpow
            (Finset.sum_nonneg fun q hq => mul_nonneg (hkpos q (Finset.mem_filter.mp hq).2.1) (Real.rpow_nonneg (hg _).le _))
            (Finset.sum_le_sum hterm_le) (div_nonneg hβ.le hB.le)
      _ ≤ ∑ i : ι, (∑ q ∈ tCells, (a i q) ^ pExp) ^ (β / B) := hMink
      _ = ∑ i : ι, c i * (∑ j : Fin 5, group6 (K i) j.succ * (g j.succ) ^ (1 / β)) ^ (β / B) :=
          Finset.sum_congr rfl fun i _ => hRHS_i i
  have h0_bound : group6 k 0 * (g 0) ^ (1 / B) ≤
      ∑ i : ι, c i * (group6 (K i) 0 * (g 0) ^ (1 / B)) := by
    have hmul := mul_le_mul_of_nonneg_right h0 (Real.rpow_nonneg (hg 0).le (1 / B))
    rw [Finset.sum_mul] at hmul
    refine hmul.trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    change c i * K i (0, 0) * g 0 ^ (1 / B) = c i * (K i (0, 0) * g 0 ^ (1 / B)); ring
  calc group6 k 0 * (g 0) ^ (1 / B) + (∑ j : Fin 5, group6 k j.succ * (g j.succ) ^ (1 / β)) ^ (β / B)
      ≤ (∑ i : ι, c i * (group6 (K i) 0 * (g 0) ^ (1 / B))) +
        (∑ i : ι, c i * (∑ j : Fin 5, group6 (K i) j.succ * (g j.succ) ^ (1 / β)) ^ (β / B)) :=
        add_le_add h0_bound htail_bound
    _ = ∑ i : ι, c i * (group6 (K i) 0 * (g 0) ^ (1 / B) +
          (∑ j : Fin 5, group6 (K i) j.succ * (g j.succ) ^ (1 / β)) ^ (β / B)) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ i : ι, c i * 1 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hK i r hr) (hc i)
    _ = 1 := by simp [hcsum]

/-- **Jensen exponential mixing bound** (Section 7):
For mixtures `x = ∑ λ_u v_u`, `y = ∑ ν_w v_w` with `f_x(d) = (∑ λ_u v_{u,d} σ_u) / x_d`,
`x_d y_f exp(f_x(d) f_y(f)) ≤ ∑_{u,w} λ_u ν_w v_{u,d} v_{w,f} exp(σ_u σ_w)`. -/
lemma mix_exp_tag_le {m₁ m₂ : ℕ}
    {lam : Fin m₁ → ℝ} (hlam : ∀ u, 0 ≤ lam u)
    {nu : Fin m₂ → ℝ} (hnu : ∀ w, 0 ≤ nu w)
    {vx : Fin m₁ → ℝ} (hvx : ∀ u, 0 < vx u)
    {vy : Fin m₂ → ℝ} (hvy : ∀ w, 0 < vy w)
    (sx : Fin m₁ → ℝ) (sy : Fin m₂ → ℝ)
    (hx_pos : 0 < ∑ u, lam u * vx u) (hy_pos : 0 < ∑ w, nu w * vy w) :
    let x := ∑ u, lam u * vx u
    let y := ∑ w, nu w * vy w
    let fx := (∑ u, lam u * vx u * sx u) / x
    let fy := (∑ w, nu w * vy w * sy w) / y
    x * y * Real.exp (fx * fy) ≤
      ∑ u : Fin m₁, ∑ w : Fin m₂, lam u * nu w * (vx u * vy w * Real.exp (sx u * sy w)) := by
  intro x y fx fy
  let wt : Fin m₁ × Fin m₂ → ℝ := fun p => (lam p.1 * vx p.1 / x) * (nu p.2 * vy p.2 / y)
  have hwt_nn : ∀ p : Fin m₁ × Fin m₂, 0 ≤ wt p := fun p =>
    mul_nonneg (div_nonneg (mul_nonneg (hlam p.1) (hvx p.1).le) hx_pos.le)
      (div_nonneg (mul_nonneg (hnu p.2) (hvy p.2).le) hy_pos.le)
  have hwt_sum : ∑ p : Fin m₁ × Fin m₂, wt p = 1 := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ u, ∑ w : Fin m₂, wt (u, w) = (lam u * vx u / x) * ((∑ w, nu w * vy w) / y) := fun u => by
      dsimp only [wt]; rw [← Finset.mul_sum, ← Finset.sum_div]
    simp_rw [h1]
    have hy1 : (∑ w, nu w * vy w) / y = 1 := div_self hy_pos.ne'
    simp_rw [hy1, mul_one]
    rw [← Finset.sum_div]; exact div_self hx_pos.ne'
  have hwt_mean : ∑ p : Fin m₁ × Fin m₂, wt p * (sx p.1 * sy p.2) = fx * fy := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ u, ∑ w : Fin m₂, wt (u, w) * (sx u * sy w) =
        (lam u * vx u * sx u / x) * fy := fun u => by
      have hpt : ∀ w : Fin m₂, wt (u, w) * (sx u * sy w) =
          (lam u * vx u * sx u / x) * (nu w * vy w * sy w / y) := fun w => by dsimp only [wt]; ring
      simp_rw [hpt, ← Finset.mul_sum, ← Finset.sum_div]; rfl
    simp_rw [h1, ← Finset.sum_mul, ← Finset.sum_div]; rfl
  have hj := convexOn_exp.map_sum_le (t := Finset.univ) (w := wt) (p := fun p : Fin m₁ × Fin m₂ => sx p.1 * sy p.2)
    (fun p _ => hwt_nn p) hwt_sum (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at hj
  rw [hwt_mean] at hj
  have hmul : x * y * Real.exp (fx * fy) ≤ x * y * ∑ p : Fin m₁ × Fin m₂, wt p * Real.exp (sx p.1 * sy p.2) :=
    mul_le_mul_of_nonneg_left hj (mul_pos hx_pos hy_pos).le
  calc x * y * Real.exp (fx * fy)
      ≤ x * y * ∑ u : Fin m₁, ∑ w : Fin m₂, wt (u, w) * Real.exp (sx u * sy w) := by
        rwa [Fintype.sum_prod_type] at hmul
    _ = ∑ u : Fin m₁, ∑ w : Fin m₂, x * y * (wt (u, w) * Real.exp (sx u * sy w)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => Finset.mul_sum _ _ _
    _ = ∑ u : Fin m₁, ∑ w : Fin m₂, lam u * nu w * (vx u * vy w * Real.exp (sx u * sy w)) := by
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
        dsimp only [wt]
        have hxne : x ≠ 0 := hx_pos.ne'
        have hyne : y ≠ 0 := hy_pos.ne'
        field_simp [hxne, hyne]

/-- **From 6-cell `TwoExpTable` to 10-cell Eq. (14)** for any compatible `J`. -/
theorem TwoExpTable_imp_tenCell {B β : ℝ} {k : Fin 4 × Fin 4 → ℝ}
    (hβ : 0 < β) (hk : ∀ p, isCompat p.1 p.2 = true → 0 < k p)
    (htbl : TwoExpTable B β (group6 k))
    (J : FinDist (Fin 4 × Fin 4))
    (hcompat : ∀ p : Fin 4 × Fin 4, isCompat p.1 p.2 = false → J.p p = 0) :
    B * (J.p (0, 0) * Real.log (k (0, 0))) +
      β * (∑ p : Fin 4 × Fin 4, if isCompat p.1 p.2 = true ∧ p ≠ (0, 0) then J.p p * Real.log (k p) else 0) ≤
    W_table J - B * binEnt (J.p (0, 0)) - β * (J.ent - binEnt (J.p (0, 0))) := by
  let P : FinDist (Fin 6) := J.map cellOf
  have hP0 : P.p 0 = J.p (0, 0) := by
    change (∑ p : Fin 4 × Fin 4, if cellOf p = 0 then J.p p else 0) = J.p (0, 0)
    rw [Fintype.sum_prod_type]
    simp [Fin.sum_univ_four, cellOf]
  have hPc : ∀ c : Fin 6,
      P.p c = ∑ p ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 => isCompat p.1 p.2 = true ∧ cellOf p = c), J.p p := by
    intro c
    change (∑ p : Fin 4 × Fin 4, if cellOf p = c then J.p p else 0) = _
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    cases hc : isCompat p.1 p.2
    · simp [hcompat p hc]
    · simp
  -- Apply Gibbs on each tail cell `c = j.succ` (`j : Fin 5`)!
  have hgibbs_c : ∀ j : Fin 5,
      (∑ p ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 => isCompat p.1 p.2 = true ∧ cellOf p = j.succ),
        (J.p p * Real.log (k p) - if J.p p = 0 then 0 else J.p p * Real.log (J.p p))) ≤
      P.p j.succ * Real.log (group6 k j.succ) -
        (if P.p j.succ = 0 then 0 else P.p j.succ * Real.log (P.p j.succ)) := by
    intro j
    let s := Finset.univ.filter (fun p : Fin 4 × Fin 4 => isCompat p.1 p.2 = true ∧ cellOf p = j.succ)
    have hg := gibbs_sum_le s (p := J.p) (w := k) (fun p _ => J.nonneg p)
      (fun p hp => hk p (Finset.mem_filter.mp hp).2.1)
    dsimp only at hg
    have hS : ∑ p ∈ s, J.p p = P.p j.succ := (hPc j.succ).symm
    have hW : ∑ p ∈ s, k p = group6 k j.succ := by
      rw [group6_eq_sum k j.succ, ← Finset.sum_filter]
    rw [hS, hW] at hg
    have hL : (∑ p ∈ s, if J.p p = 0 then 0 else J.p p * Real.log (k p / J.p p)) =
        ∑ p ∈ s, (J.p p * Real.log (k p) - if J.p p = 0 then 0 else J.p p * Real.log (J.p p)) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      by_cases h0 : J.p p = 0
      · simp [h0]
      · have hpos : 0 < J.p p := lt_of_le_of_ne (J.nonneg p) (Ne.symm h0)
        simp only [h0, ↓reduceIte, Real.log_div (hk p (Finset.mem_filter.mp hp).2.1).ne' hpos.ne']; ring
    have hR : (if P.p j.succ = 0 then 0 else P.p j.succ * Real.log (group6 k j.succ / P.p j.succ)) =
        P.p j.succ * Real.log (group6 k j.succ) -
          (if P.p j.succ = 0 then 0 else P.p j.succ * Real.log (P.p j.succ)) := by
      by_cases h0 : P.p j.succ = 0
      · simp [h0]
      · have hpos : 0 < P.p j.succ := lt_of_le_of_ne (P.nonneg j.succ) (Ne.symm h0)
        simp only [h0, ↓reduceIte, Real.log_div (group6_pos hk j.succ).ne' hpos.ne']; ring
    rw [hL, hR] at hg; exact hg
  have hsum_cells := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 5))) fun j _ => hgibbs_c j
  -- Rewrite the LHS sum over `j : Fin 5` of filtered cells as the sum over all 9 nonzero compatible pairs!
  have hLHS_collapse :
      (∑ j : Fin 5, ∑ p ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 => isCompat p.1 p.2 = true ∧ cellOf p = j.succ),
        (J.p p * Real.log (k p) - if J.p p = 0 then 0 else J.p p * Real.log (J.p p))) =
      (∑ p : Fin 4 × Fin 4, if isCompat p.1 p.2 = true ∧ p ≠ (0, 0) then J.p p * Real.log (k p) else 0) +
      (J.ent - binEnt (J.p (0, 0))) -
      (if 1 - J.p (0, 0) = 0 then 0 else (1 - J.p (0, 0)) * Real.log (1 - J.p (0, 0))) := by
    have hpart : ∀ f : Fin 4 × Fin 4 → ℝ,
        (∑ j : Fin 5, ∑ p ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 => isCompat p.1 p.2 = true ∧ cellOf p = j.succ), f p) =
        ∑ p : Fin 4 × Fin 4, if isCompat p.1 p.2 = true ∧ p ≠ (0, 0) then f p else 0 := by
      intro f
      simp_rw [Finset.sum_filter, Fintype.sum_prod_type]
      simp [Fin.sum_univ_five, Fin.sum_univ_four, isCompat, cellOf]; ring
    rw [hpart]
    have hsplit : (∑ p : Fin 4 × Fin 4, if isCompat p.1 p.2 = true ∧ p ≠ (0, 0) then
          (J.p p * Real.log (k p) - if J.p p = 0 then 0 else J.p p * Real.log (J.p p)) else 0) =
        (∑ p : Fin 4 × Fin 4, if isCompat p.1 p.2 = true ∧ p ≠ (0, 0) then J.p p * Real.log (k p) else 0) -
        (∑ p : Fin 4 × Fin 4, if isCompat p.1 p.2 = true ∧ p ≠ (0, 0) then
          (if J.p p = 0 then 0 else J.p p * Real.log (J.p p)) else 0) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
    rw [hsplit]
    have hJent : J.ent - binEnt (J.p (0, 0)) =
        (if 1 - J.p (0, 0) = 0 then 0 else (1 - J.p (0, 0)) * Real.log (1 - J.p (0, 0))) -
        ∑ p : Fin 4 × Fin 4, if isCompat p.1 p.2 = true ∧ p ≠ (0, 0) then
          (if J.p p = 0 then 0 else J.p p * Real.log (J.p p)) else 0 := by
      unfold FinDist.ent binEnt
      simp only [Real.negMulLog_def, ite_mul_log]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0, 0))]
      have hrest : ∑ p ∈ Finset.univ.erase (0, 0), -J.p p * Real.log (J.p p) =
          -(∑ p : Fin 4 × Fin 4, if isCompat p.1 p.2 = true ∧ p ≠ (0, 0) then J.p p * Real.log (J.p p) else 0) := by
        have hneg : ∀ p : Fin 4 × Fin 4, -J.p p * Real.log (J.p p) = -(J.p p * Real.log (J.p p)) := fun _ => by ring
        simp_rw [hneg]; rw [Finset.sum_neg_distrib]; congr 1
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0, 0))]
        simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, add_zero]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hp0 : p ≠ (0, 0) := (Finset.mem_erase.mp hp).1
        cases hc : isCompat p.1 p.2
        · simp [hp0, hcompat p hc]
        · simp [hp0]
      rw [hrest]; ring
    linarith
  have hRHS_collapse :
      (∑ j : Fin 5, (P.p j.succ * Real.log (group6 k j.succ) -
        (if P.p j.succ = 0 then 0 else P.p j.succ * Real.log (P.p j.succ)))) =
      (∑ j : Fin 5, P.p j.succ * Real.log (group6 k j.succ)) +
      (P.ent - binEnt (P.p 0)) -
      (if 1 - P.p 0 = 0 then 0 else (1 - P.p 0) * Real.log (1 - P.p 0)) := by
    rw [Finset.sum_sub_distrib, fin6_ent_sub_binEnt P]; ring
  rw [hLHS_collapse, hRHS_collapse, hP0] at hsum_cells
  have htail_le :
      (∑ p : Fin 4 × Fin 4, if isCompat p.1 p.2 = true ∧ p ≠ (0, 0) then J.p p * Real.log (k p) else 0) +
      (J.ent - binEnt (J.p (0, 0))) ≤
      (∑ j : Fin 5, P.p j.succ * Real.log (group6 k j.succ)) + (P.ent - binEnt (J.p (0, 0))) := by
    linarith
  have htblP := htbl P
  rw [← W_table_eq_W_six J hcompat, hP0] at htblP
  have hmul := mul_le_mul_of_nonneg_left htail_le hβ.le
  change B * (J.p (0, 0) * Real.log (k (0, 0))) + _ ≤ _ at htblP ⊢
  linarith

/-- Exact expansion of `tailKL ρ J` in terms of `J.ent - binEnt (J.p (0, 0))` (no `1 - z` division). -/
lemma tailKL_eq_neg_tailEnt_sub_log (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2)
    (J : FinDist (Fin 4 × Fin 4))
    (hcompat : ∀ p : Fin 4 × Fin 4, isCompat p.1 p.2 = false → J.p p = 0) :
    tailKL ρ J =
      -(J.ent - binEnt (J.p (0, 0))) -
      ∑ p : Fin 4 × Fin 4, if isCompat p.1 p.2 = true ∧ p ≠ (0, 0) then
        J.p p * Real.log (tTail ρ p.1 * tTail ρ p.2) else 0 := by
  have htpos : ∀ d : Fin 4, d ≠ 0 → 0 < tTail ρ d := fun d hd => by
    fin_cases d
    · exact absurd rfl hd
    · simp [tTail]; linarith
    · simp [tTail]; linarith
    · simp [tTail]; linarith
  set z := J.p (0, 0)
  have htail_sum : ∑ p : Fin 4 × Fin 4, (if isCompat p.1 p.2 = true ∧ p ≠ (0, 0) then J.p p else 0) = 1 - z := by
    have hsum := J.sum_eq_one
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0, 0))] at hsum
    have hrest : ∑ p ∈ Finset.univ.erase (0, 0), J.p p =
        ∑ p : Fin 4 × Fin 4, if isCompat p.1 p.2 = true ∧ p ≠ (0, 0) then J.p p else 0 := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0, 0))]
      simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp0 : p ≠ (0, 0) := (Finset.mem_erase.mp hp).1
      cases hc : isCompat p.1 p.2
      · simp [hp0, hcompat p hc]
      · simp [hp0]
    linarith
  have hJent : J.ent - binEnt z =
      (if 1 - z = 0 then 0 else (1 - z) * Real.log (1 - z)) -
      ∑ p : Fin 4 × Fin 4, if isCompat p.1 p.2 = true ∧ p ≠ (0, 0) then
        (if J.p p = 0 then 0 else J.p p * Real.log (J.p p)) else 0 := by
    unfold FinDist.ent binEnt
    simp only [Real.negMulLog_def, ite_mul_log]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0, 0))]
    have hrest : ∑ p ∈ Finset.univ.erase (0, 0), -J.p p * Real.log (J.p p) =
        -(∑ p : Fin 4 × Fin 4, if isCompat p.1 p.2 = true ∧ p ≠ (0, 0) then J.p p * Real.log (J.p p) else 0) := by
      have hneg : ∀ p : Fin 4 × Fin 4, -J.p p * Real.log (J.p p) = -(J.p p * Real.log (J.p p)) := fun _ => by ring
      simp_rw [hneg]; rw [Finset.sum_neg_distrib]; congr 1
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0, 0))]
      simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp0 : p ≠ (0, 0) := (Finset.mem_erase.mp hp).1
      cases hc : isCompat p.1 p.2
      · simp [hp0, hcompat p hc]
      · simp [hp0]
    rw [hrest]; ring
  rw [hJent]
  unfold tailKL
  rw [← Fintype.sum_prod_type']
  by_cases h1z : 1 - z = 0
  · have hJp0 : ∀ p : Fin 4 × Fin 4, isCompat p.1 p.2 = true ∧ p ≠ (0, 0) → J.p p = 0 := by
      intro p hp
      have h0 : ∑ q : Fin 4 × Fin 4, (if isCompat q.1 q.2 = true ∧ q ≠ (0, 0) then J.p q else 0) = 0 := by
        linarith
      have hnn : ∀ q ∈ (Finset.univ : Finset (Fin 4 × Fin 4)),
          0 ≤ (if isCompat q.1 q.2 = true ∧ q ≠ (0, 0) then J.p q else 0) := fun q _ => by
        split_ifs; exact J.nonneg q; exact le_rfl
      have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0 p (Finset.mem_univ p)
      simpa [hp] using this
    have hL0 : (∑ p : Fin 4 × Fin 4, if p.1 = 0 ∨ p.2 = 0 ∨ J.p p = 0 then (0 : ℝ)
        else J.p p * Real.log (J.p p / ((1 - z) * tTail ρ p.1 * tTail ρ p.2))) = 0 := by
      refine Finset.sum_eq_zero fun p _ => ?_
      by_cases h1 : p.1 = 0 ∨ p.2 = 0
      · rcases h1 with h | h <;> simp [h]
      · push Not at h1
        have hp0 : p ≠ (0, 0) := fun h => h1.1 (congrArg Prod.fst h)
        cases hc : isCompat p.1 p.2
        · simp [hcompat p hc]
        · simp [hJp0 p ⟨hc, hp0⟩]
    have hR1 : (∑ p : Fin 4 × Fin 4, if isCompat p.1 p.2 = true ∧ p ≠ (0, 0) then
        (if J.p p = 0 then (0 : ℝ) else J.p p * Real.log (J.p p)) else 0) = 0 :=
      Finset.sum_eq_zero fun p _ => by
        by_cases h : isCompat p.1 p.2 = true ∧ p ≠ (0, 0)
        · simp [h, hJp0 p h]
        · simp [h]
    have hR2 : (∑ p : Fin 4 × Fin 4, if isCompat p.1 p.2 = true ∧ p ≠ (0, 0) then
        J.p p * Real.log (tTail ρ p.1 * tTail ρ p.2) else 0) = 0 :=
      Finset.sum_eq_zero fun p _ => by
        by_cases h : isCompat p.1 p.2 = true ∧ p ≠ (0, 0)
        · simp [h, hJp0 p h]
        · simp [h]
    rw [hL0, hR1, hR2, h1z]; simp
  · have h1z_pos : 0 < 1 - z := lt_of_le_of_ne (by linarith [J.le_one (0, 0)]) (Ne.symm h1z)
    simp only [h1z, ↓reduceIte]
    have h1z_sum : (1 - z) * Real.log (1 - z) =
        ∑ p : Fin 4 × Fin 4, if isCompat p.1 p.2 = true ∧ p ≠ (0, 0) then J.p p * Real.log (1 - z) else 0 := by
      rw [← htail_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
    rw [h1z_sum]
    have hRHS_comb :
        -((∑ p : Fin 4 × Fin 4, if isCompat p.1 p.2 = true ∧ p ≠ (0, 0) then J.p p * Real.log (1 - z) else 0) -
          ∑ p : Fin 4 × Fin 4, if isCompat p.1 p.2 = true ∧ p ≠ (0, 0) then
            (if J.p p = 0 then 0 else J.p p * Real.log (J.p p)) else 0) -
        (∑ p : Fin 4 × Fin 4, if isCompat p.1 p.2 = true ∧ p ≠ (0, 0) then
          J.p p * Real.log (tTail ρ p.1 * tTail ρ p.2) else 0) =
        ∑ p : Fin 4 × Fin 4, if isCompat p.1 p.2 = true ∧ p ≠ (0, 0) then
          ((if J.p p = 0 then 0 else J.p p * Real.log (J.p p)) -
           J.p p * Real.log (1 - z) - J.p p * Real.log (tTail ρ p.1 * tTail ρ p.2)) else 0 := by
      have h1 : ∀ a b c : ℝ, -(a - b) - c = b - a - c := fun _ _ _ => by ring
      rw [h1, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
    rw [hRHS_comb]
    refine Finset.sum_congr rfl fun p _ => ?_
    cases hc : isCompat p.1 p.2
    · have h0 := hcompat p hc; simp [h0]
    · by_cases hp0 : p = (0, 0)
      · subst hp0; simp
      · have hd0 : p.1 ≠ 0 := by
          revert hc hp0; rcases p with ⟨d, f⟩; fin_cases d <;> fin_cases f <;> decide
        have hf0 : p.2 ≠ 0 := by
          revert hc hp0; rcases p with ⟨d, f⟩; fin_cases d <;> fin_cases f <;> decide
        by_cases hJp : J.p p = 0
        · simp [hd0, hf0, hp0, hJp]
        · have hJp_pos : 0 < J.p p := lt_of_le_of_ne (J.nonneg p) (Ne.symm hJp)
          have htd := htpos p.1 hd0
          have htf := htpos p.2 hf0
          simp only [hd0, hf0, hp0, hJp, ne_eq, not_false_eq_true, or_self, true_and, ↓reduceIte]
          rw [mul_assoc (1 - z), Real.log_div hJp_pos.ne' (mul_pos h1z_pos (mul_pos htd htf)).ne',
              Real.log_mul h1z_pos.ne' (mul_pos htd htf).ne']
          ring

/-- Helper: `isMidPair d f` indicates `d ∈ {1, 2}` and `f ∈ {1, 2}`. -/
def isMidPair (d f : Fin 4) : Bool :=
  (d.val == 1 || d.val == 2) && (f.val == 1 || f.val == 2)

/-- Exact Eq. (13) cell weights for Mode L (`B = BMode false`, `β = B`). -/
noncomputable def kCellL (x y tx ty : Fin 4 → ℝ) (p : Fin 4 × Fin 4) : ℝ :=
  if p = (0, 0) then x 0 * y 0
  else x p.1 * y p.2 * Real.exp (tx p.1 * ty p.2)

/-- Exact Eq. (13) cell weights for Mode H (`B = b_v4`, `β = b_v4 - 2 α I`). -/
noncomputable def kCellH (sec : SecParams) (κ : ℝ) (isSpec : Bool)
    (x y tx ty : Fin 4 → ℝ) (p : Fin 4 × Fin 4) : ℝ :=
  let B := BMode true
  let a := alpha_v4
  let β := if isSpec then B - 2 * a else B
  let A_I := if isSpec then sec.A₁ else sec.A₀
  let C_I := if isSpec then sec.C₁ else sec.C₀
  if p = (0, 0) then x 0 * y 0 * A_I ^ (-(2 * a / B))
  else
    Real.exp ((B * Real.log (x p.1 * y p.2) + B * (tx p.1 * ty p.2) +
      (if isSpec then κ * (psiState p.1 * psiState p.2) else 0) -
      2 * a * Real.log C_I -
      (if isMidPair p.1 p.2 then (a / 2) * Real.log (A_I / C_I) else 0) -
      (if isSpec then 2 * a * Real.log (tTail sec.ρ p.1 * tTail sec.ρ p.2) else 0)) / β)

/-- Bridge theorem for **Mode L**: `TwoExpTable (BMode false) (BMode false) (group6 (kCellL ...))`
implies the exact `htable` inequality of `v4_band_site_bound_L`! -/
theorem twoExpTable_imp_table_L {x y tx ty : Fin 4 → ℝ}
    (hx : ∀ s, 0 < x s) (hy : ∀ s, 0 < y s) (htx0 : tx 0 = 0)
    (htbl : TwoExpTable (BMode false) (BMode false) (group6 (kCellL x y tx ty)))
    (J : FinDist (Fin 4 × Fin 4))
    (hcompat : ∀ p : Fin 4 × Fin 4, isCompat p.1 p.2 = false → J.p p = 0) :
    ∑ p : Fin 4 × Fin 4, J.p p *
      (BMode false * Real.log (x p.1 * y p.2) + BMode false * (tx p.1 * ty p.2)) ≤
    W_table J - BMode false * J.ent := by
  have hB : 0 < BMode false := BMode_pos false
  have hk_pos : ∀ p : Fin 4 × Fin 4, isCompat p.1 p.2 = true → 0 < kCellL x y tx ty p := by
    intro p _; unfold kCellL; split_ifs
    · exact mul_pos (hx 0) (hy 0)
    · exact mul_pos (mul_pos (hx p.1) (hy p.2)) (Real.exp_pos _)
  have h10 := TwoExpTable_imp_tenCell hB hk_pos htbl J hcompat
  have hLHS : ∑ p : Fin 4 × Fin 4, J.p p *
      (BMode false * Real.log (x p.1 * y p.2) + BMode false * (tx p.1 * ty p.2)) =
      BMode false * (J.p (0, 0) * Real.log (kCellL x y tx ty (0, 0))) +
      BMode false * (∑ p : Fin 4 × Fin 4,
        if isCompat p.1 p.2 = true ∧ p ≠ (0, 0) then J.p p * Real.log (kCellL x y tx ty p) else 0) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0, 0))]
    have h0 : J.p (0, 0) * (BMode false * Real.log (x 0 * y 0) + BMode false * (tx 0 * ty 0)) =
        BMode false * (J.p (0, 0) * Real.log (kCellL x y tx ty (0, 0))) := by
      simp [kCellL, htx0]; ring
    rw [h0]; congr 1
    rw [Finset.mul_sum, ← Finset.sum_erase_add _ _ (Finset.mem_univ (0, 0))]
    simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp0 : p ≠ (0, 0) := (Finset.mem_erase.mp hp).1
    cases hc : isCompat p.1 p.2
    · simp [hp0, hcompat p hc]
    · simp only [hp0, not_false_eq_true, and_self, ↓reduceIte, kCellL]
      rw [Real.log_mul (mul_pos (hx p.1) (hy p.2)).ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  rw [hLHS]
  linarith

/-- Bridge theorem for **Mode H**: `TwoExpTable B β (group6 (kCellH ...))`
implies the exact `htable` inequality of `v4_band_site_bound_H`! -/
theorem twoExpTable_imp_table_H (sec : SecParams) (κ : ℝ) (f₁ f₂ : Bool)
    {x y tx ty : Fin 4 → ℝ} (hx : ∀ s, 0 < x s) (hy : ∀ s, 0 < y s) (htx0 : tx 0 = 0)
    (htbl : TwoExpTable (BMode true) (if f₁ && f₂ then BMode true - 2 * alpha_v4 else BMode true)
      (group6 (kCellH sec κ (f₁ && f₂) x y tx ty)))
    (J : FinDist (Fin 4 × Fin 4))
    (hcompat : ∀ p : Fin 4 × Fin 4, isCompat p.1 p.2 = false → J.p p = 0) :
    ∑ p : Fin 4 × Fin 4, J.p p *
      (BMode true * Real.log (x p.1 * y p.2) + BMode true * (tx p.1 * ty p.2) +
       κ * ((if f₁ then (1 : ℝ) else 0) * (if f₂ then (1 : ℝ) else 0)) * (psiState p.1 * psiState p.2)) ≤
    W_table J - BMode true * J.ent + alpha_v4 * G_table sec (f₁ && f₂) J := by
  set isSpec := f₁ && f₂
  set B := BMode true
  set a := alpha_v4
  set β := if isSpec then B - 2 * a else B
  set A_I := if isSpec then sec.A₁ else sec.A₀
  set C_I := if isSpec then sec.C₁ else sec.C₀
  have hB : B = 778 / 1000 := by simp [B, BMode, cMode, b_v4]
  have ha : a = 36 / 1000 := rfl
  have hβ_pos : 0 < β := by
    dsimp only [β]; split_ifs <;> linarith
  have hA_pos : 0 < A_I := by dsimp only [A_I]; split_ifs; exact sec.hA₁; exact sec.hA₀
  have hC_pos : 0 < C_I := by dsimp only [C_I]; split_ifs; exact sec.hC₁; exact sec.hC₀
  have hk_pos : ∀ p : Fin 4 × Fin 4, isCompat p.1 p.2 = true → 0 < kCellH sec κ isSpec x y tx ty p := by
    intro p _; unfold kCellH
    by_cases hp0 : p = (0, 0)
    · simp only [hp0, ↓reduceIte]
      exact mul_pos (mul_pos (hx 0) (hy 0)) (Real.rpow_pos_of_pos hA_pos _)
    · simp only [hp0, ↓reduceIte]; exact Real.exp_pos _
  have h10 := TwoExpTable_imp_tenCell hβ_pos hk_pos htbl J hcompat
  -- Expand `G_table` as linear sum over cells plus `- 2 I tailKL`!
  have hG_lin :
      let z := J.p (0, 0)
      let pbar := z + (J.p (1, 1) + J.p (1, 2) + J.p (2, 1) + J.p (2, 2)) / 4
      2 * a * pbar * Real.log A_I + 2 * a * (1 - pbar) * Real.log C_I =
      J.p (0, 0) * (2 * a * Real.log A_I) +
      ∑ p : Fin 4 × Fin 4, if isCompat p.1 p.2 = true ∧ p ≠ (0, 0) then
        J.p p * (2 * a * Real.log C_I + if isMidPair p.1 p.2 then (a / 2) * Real.log (A_I / C_I) else 0)
      else 0 := by
    intro z pbar
    have h1mz : 1 - z = ∑ p : Fin 4 × Fin 4, if isCompat p.1 p.2 = true ∧ p ≠ (0, 0) then J.p p else 0 := by
      have hsum := J.sum_eq_one
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0, 0))] at hsum
      have hrest : ∑ p ∈ Finset.univ.erase (0, 0), J.p p =
          ∑ p : Fin 4 × Fin 4, if isCompat p.1 p.2 = true ∧ p ≠ (0, 0) then J.p p else 0 := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0, 0))]
        simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, add_zero]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hp0 : p ≠ (0, 0) := (Finset.mem_erase.mp hp).1
        cases hc : isCompat p.1 p.2
        · simp [hp0, hcompat p hc]
        · simp [hp0]
      linarith
    have hmid : (J.p (1, 1) + J.p (1, 2) + J.p (2, 1) + J.p (2, 2)) =
        ∑ p : Fin 4 × Fin 4, if isCompat p.1 p.2 = true ∧ p ≠ (0, 0) then
          (if isMidPair p.1 p.2 then J.p p else 0) else 0 := by
      rw [Fintype.sum_prod_type]
      simp [Fin.sum_univ_four, isCompat, isMidPair]; ring
    have hsum_split :
        (∑ p : Fin 4 × Fin 4, if isCompat p.1 p.2 = true ∧ p ≠ (0, 0) then
          J.p p * (2 * a * Real.log C_I + if isMidPair p.1 p.2 then (a / 2) * Real.log (A_I / C_I) else 0) else 0) =
        (1 - z) * (2 * a * Real.log C_I) +
        (J.p (1, 1) + J.p (1, 2) + J.p (2, 1) + J.p (2, 2)) * ((a / 2) * Real.log (A_I / C_I)) := by
      rw [h1mz, hmid, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
    rw [hsum_split, Real.log_div hA_pos.ne' hC_pos.ne']
    dsimp only [pbar]; ring
  -- Now compare the LHS and RHS of `h10` with our goal!
  have hflag_eq : ((if f₁ then (1 : ℝ) else 0) * (if f₂ then (1 : ℝ) else 0)) =
      if isSpec then 1 else 0 := by
    dsimp only [isSpec]; cases f₁ <;> cases f₂ <;> simp
  have hLHS_diff :
      (∑ p : Fin 4 × Fin 4, J.p p *
        (B * Real.log (x p.1 * y p.2) + B * (tx p.1 * ty p.2) +
         κ * ((if f₁ then (1 : ℝ) else 0) * (if f₂ then (1 : ℝ) else 0)) * (psiState p.1 * psiState p.2))) -
      (2 * a * (J.p (0, 0) + (J.p (1, 1) + J.p (1, 2) + J.p (2, 1) + J.p (2, 2)) / 4) * Real.log A_I +
       2 * a * (1 - (J.p (0, 0) + (J.p (1, 1) + J.p (1, 2) + J.p (2, 1) + J.p (2, 2)) / 4)) * Real.log C_I) -
      (if isSpec then 2 * a * (∑ p : Fin 4 × Fin 4, if isCompat p.1 p.2 = true ∧ p ≠ (0, 0) then
          J.p p * Real.log (tTail sec.ρ p.1 * tTail sec.ρ p.2) else 0) else 0) =
      B * (J.p (0, 0) * Real.log (kCellH sec κ isSpec x y tx ty (0, 0))) +
      β * (∑ p : Fin 4 × Fin 4, if isCompat p.1 p.2 = true ∧ p ≠ (0, 0) then
        J.p p * Real.log (kCellH sec κ isSpec x y tx ty p) else 0) := by
    rw [hG_lin, hflag_eq]
    have h0_log : B * Real.log (kCellH sec κ isSpec x y tx ty (0, 0)) =
        B * Real.log (x 0 * y 0) - 2 * a * Real.log A_I := by
      have hB_pos : 0 < B := by linarith
      unfold kCellH; simp only [↓reduceIte]
      change B * Real.log (x 0 * y 0 * A_I ^ (-(2 * a / B))) = _
      rw [Real.log_mul (mul_pos (hx 0) (hy 0)).ne' (Real.rpow_pos_of_pos hA_pos _).ne', Real.log_rpow hA_pos]
      field_simp [hB_pos.ne']; ring
    have htail_log : ∀ p : Fin 4 × Fin 4, p ≠ (0, 0) →
        β * Real.log (kCellH sec κ isSpec x y tx ty p) =
        B * Real.log (x p.1 * y p.2) + B * (tx p.1 * ty p.2) +
        (if isSpec then κ * (psiState p.1 * psiState p.2) else 0) -
        2 * a * Real.log C_I -
        (if isMidPair p.1 p.2 then (a / 2) * Real.log (A_I / C_I) else 0) -
        (if isSpec then 2 * a * Real.log (tTail sec.ρ p.1 * tTail sec.ρ p.2) else 0) := by
      intro p hp0
      unfold kCellH; simp only [hp0, ↓reduceIte, Real.log_exp]
      change β * (_ / β) = _
      rw [mul_div_cancel₀ _ hβ_pos.ne']
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0, 0))]
    have h0_pt : J.p (0, 0) * (B * Real.log (x 0 * y 0) + B * (tx 0 * ty 0) +
          κ * (if isSpec then (1 : ℝ) else 0) * (psiState 0 * psiState 0)) -
        J.p (0, 0) * (2 * a * Real.log A_I) =
        B * (J.p (0, 0) * Real.log (kCellH sec κ isSpec x y tx ty (0, 0))) := by
      have hpsi0 : psiState 0 = 0 := rfl
      simp only [htx0, hpsi0, zero_mul, mul_zero, add_zero]
      linarith [congrArg (fun t => J.p (0, 0) * t) h0_log]
    have hrest_eq :
        (∑ p ∈ Finset.univ.erase (0, 0), J.p p * (B * Real.log (x p.1 * y p.2) + B * (tx p.1 * ty p.2) +
          κ * (if isSpec then (1 : ℝ) else 0) * (psiState p.1 * psiState p.2))) -
        (∑ p : Fin 4 × Fin 4, if isCompat p.1 p.2 = true ∧ p ≠ (0, 0) then
          J.p p * (2 * a * Real.log C_I + if isMidPair p.1 p.2 then (a / 2) * Real.log (A_I / C_I) else 0) else 0) -
        (if isSpec then 2 * a * (∑ p : Fin 4 × Fin 4, if isCompat p.1 p.2 = true ∧ p ≠ (0, 0) then
          J.p p * Real.log (tTail sec.ρ p.1 * tTail sec.ρ p.2) else 0) else 0) =
        β * (∑ p : Fin 4 × Fin 4, if isCompat p.1 p.2 = true ∧ p ≠ (0, 0) then
          J.p p * Real.log (kCellH sec κ isSpec x y tx ty p) else 0) := by
      have h1 : (∑ p ∈ Finset.univ.erase (0, 0), J.p p * (B * Real.log (x p.1 * y p.2) + B * (tx p.1 * ty p.2) +
          κ * (if isSpec then (1 : ℝ) else 0) * (psiState p.1 * psiState p.2))) =
          ∑ p : Fin 4 × Fin 4, if isCompat p.1 p.2 = true ∧ p ≠ (0, 0) then
            J.p p * (B * Real.log (x p.1 * y p.2) + B * (tx p.1 * ty p.2) +
              (if isSpec then κ * (psiState p.1 * psiState p.2) else 0)) else 0 := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0, 0))]
        simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, add_zero]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hp0 : p ≠ (0, 0) := (Finset.mem_erase.mp hp).1
        cases hc : isCompat p.1 p.2
        · simp [hp0, hcompat p hc]
        · simp only [hp0, not_false_eq_true, and_self, ↓reduceIte]
          cases isSpec <;> simp
      have h2 : (if isSpec then 2 * a * (∑ p : Fin 4 × Fin 4, if isCompat p.1 p.2 = true ∧ p ≠ (0, 0) then
          J.p p * Real.log (tTail sec.ρ p.1 * tTail sec.ρ p.2) else 0) else 0) =
          ∑ p : Fin 4 × Fin 4, if isCompat p.1 p.2 = true ∧ p ≠ (0, 0) then
            J.p p * (if isSpec then 2 * a * Real.log (tTail sec.ρ p.1 * tTail sec.ρ p.2) else 0) else 0 := by
        cases isSpec
        · simp
        · simp only [↓reduceIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
      rw [h1, h2, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hcond : isCompat p.1 p.2 = true ∧ p ≠ (0, 0)
      · have h1c : isCompat p.1 p.2 = true := hcond.1
        have h2c : p ≠ (0, 0) := hcond.2
        simp only [h1c, h2c, ne_eq, not_false_eq_true, true_and, ↓reduceIte]
        have := htail_log p h2c
        calc _ = J.p p * (B * Real.log (x p.1 * y p.2) + B * (tx p.1 * ty p.2) +
              (if isSpec then κ * (psiState p.1 * psiState p.2) else 0) -
              2 * a * Real.log C_I -
              (if isMidPair p.1 p.2 then (a / 2) * Real.log (A_I / C_I) else 0) -
              (if isSpec then 2 * a * Real.log (tTail sec.ρ p.1 * tTail sec.ρ p.2) else 0)) := by ring
          _ = J.p p * (β * Real.log (kCellH sec κ isSpec x y tx ty p)) := by rw [this]
          _ = β * (J.p p * Real.log (kCellH sec κ isSpec x y tx ty p)) := by ring
      · simp [hcond]
    linarith
  -- Finally expand `a * G_table sec isSpec J` using `tailKL_eq_neg_tailEnt_sub_log`!
  have hRHS_eq :
      W_table J - B * binEnt (J.p (0, 0)) - β * (J.ent - binEnt (J.p (0, 0))) =
      W_table J - B * J.ent + a * G_table sec isSpec J -
      (2 * a * (J.p (0, 0) + (J.p (1, 1) + J.p (1, 2) + J.p (2, 1) + J.p (2, 2)) / 4) * Real.log A_I +
       2 * a * (1 - (J.p (0, 0) + (J.p (1, 1) + J.p (1, 2) + J.p (2, 1) + J.p (2, 2)) / 4)) * Real.log C_I) -
      (if isSpec then 2 * a * (∑ p : Fin 4 × Fin 4, if isCompat p.1 p.2 = true ∧ p ≠ (0, 0) then
          J.p p * Real.log (tTail sec.ρ p.1 * tTail sec.ρ p.2) else 0) else 0) := by
    unfold G_table
    dsimp only [β, A_I, C_I]
    cases isSpec
    · simp only [Bool.false_eq_true, ↓reduceIte]; ring
    · simp only [↓reduceIte]
      rw [tailKL_eq_neg_tailEnt_sub_log sec.ρ sec.hρ0 sec.hρ1 J hcompat]; ring
  linarith

/-! ### 3. Integer-Power Shortcut (Section 8) -/

/-- Sufficient rounded-down integer-power test for `TwoExpTable B β k`. -/
theorem twoExp_shortcut_sound {B β : ℝ} {k : Fin 6 → ℝ} {a b : ℕ}
    (hB34 : (3 / 4 : ℝ) < B) (hβ : 0 < β) (hk : ∀ c, 0 < k c)
    (ha : (a : ℝ) ≤ B / (B - 3 / 4)) (hb : (b : ℝ) ≤ β / (B - 3 / 4))
    (hpow : (k 0) ^ a + (∑ j : Fin 5, k j.succ) ^ b ≤ 1) :
    TwoExpTable B β k := by
  have hB34_pos : 0 < B - 3 / 4 := sub_pos.mpr hB34
  let S : ℝ := ∑ j : Fin 5, k j.succ
  have hS_pos : 0 < S := Finset.sum_pos (fun j _ => hk j.succ) ⟨0, Finset.mem_univ 0⟩
  have hk0_le1 : k 0 ≤ 1 := by
    by_contra h; push Not at h
    cases a with
    | zero =>
      have : (1 : ℝ) + S ^ b ≤ 1 := by simpa using hpow
      linarith [pow_pos hS_pos b]
    | succ n =>
      have h1 : 1 < (k 0) ^ (n + 1) := one_lt_pow₀ h (Nat.succ_ne_zero n)
      linarith [pow_pos hS_pos b]
  have hS_le1 : S ≤ 1 := by
    by_contra h; push Not at h
    cases b with
    | zero =>
      have : (k 0) ^ a + 1 ≤ 1 := by simpa using hpow
      linarith [pow_pos (hk 0) a]
    | succ n =>
      have h1 : 1 < S ^ (n + 1) := one_lt_pow₀ h (Nat.succ_ne_zero n)
      linarith [pow_pos (hk 0) a]
  let u0 : ℝ := (k 0) ^ (B / (B - 3 / 4))
  let u1 : ℝ := S ^ (β / (B - 3 / 4))
  have hu0_pos : 0 < u0 := Real.rpow_pos_of_pos (hk 0) _
  have hu1_pos : 0 < u1 := Real.rpow_pos_of_pos hS_pos _
  have hu0_le : u0 ≤ (k 0) ^ a := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (hk 0) hk0_le1 ha
  have hu1_le : u1 ≤ S ^ b := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hS_pos hS_le1 hb
  have hZ_le : u0 + u1 ≤ 1 := by linarith
  intro P
  have hW := W_six_ge_three_quarters_binEnt P
  -- Gibbs 1 on the 5 tail cells against `k j.succ`:
  have hg1 := gibbs_sum_le (Finset.univ : Finset (Fin 5)) (p := fun j => P.p j.succ) (w := fun j => k j.succ)
    (fun j _ => P.nonneg j.succ) (fun j _ => hk j.succ)
  dsimp only at hg1
  rw [fin6_tail_sum P] at hg1
  have hg1_rw : (∑ j : Fin 5, if P.p j.succ = 0 then 0 else P.p j.succ * Real.log (k j.succ / P.p j.succ)) =
      (∑ j : Fin 5, P.p j.succ * Real.log (k j.succ)) -
      ∑ j : Fin 5, if P.p j.succ = 0 then 0 else P.p j.succ * Real.log (P.p j.succ) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h0 : P.p j.succ = 0
    · simp [h0]
    · have hpos : 0 < P.p j.succ := lt_of_le_of_ne (P.nonneg j.succ) (Ne.symm h0)
      simp only [h0, ↓reduceIte, Real.log_div (hk j.succ).ne' hpos.ne']; ring
  have hg1_rhs : (if 1 - P.p 0 = 0 then (0 : ℝ) else (1 - P.p 0) * Real.log (S / (1 - P.p 0))) =
      (1 - P.p 0) * Real.log S - (if 1 - P.p 0 = 0 then 0 else (1 - P.p 0) * Real.log (1 - P.p 0)) := by
    by_cases h0 : 1 - P.p 0 = 0
    · simp [h0]
    · have hpos : 0 < 1 - P.p 0 := lt_of_le_of_ne (by linarith [P.le_one 0]) (Ne.symm h0)
      simp only [h0, ↓reduceIte, Real.log_div hS_pos.ne' hpos.ne']; ring
  have htail_le : (∑ j : Fin 5, P.p j.succ * Real.log (k j.succ)) + (P.ent - binEnt (P.p 0)) ≤
      (1 - P.p 0) * Real.log S := by
    rw [hg1_rw, hg1_rhs] at hg1; rw [fin6_ent_sub_binEnt P]; linarith
  -- Gibbs 2 on `{0, 1}` against `(u0, u1)`:
  have hg2 := gibbs_two_le (p0 := P.p 0) (p1 := 1 - P.p 0) (P.nonneg 0) (by linarith [P.le_one 0]) hu0_pos hu1_pos
  simp only [add_sub_cancel, one_ne_zero, ↓reduceIte, one_mul, div_one] at hg2
  have hlogZ : Real.log (u0 + u1) ≤ 0 := Real.log_nonpos (add_pos hu0_pos hu1_pos).le hZ_le
  have hg2_t0 : (if P.p 0 = 0 then (0 : ℝ) else P.p 0 * Real.log (u0 / P.p 0)) =
      (B / (B - 3 / 4)) * (P.p 0 * Real.log (k 0)) - P.p 0 * Real.log (P.p 0) := by
    by_cases h0 : P.p 0 = 0
    · simp [h0]
    · have hpos : 0 < P.p 0 := lt_of_le_of_ne (P.nonneg 0) (Ne.symm h0)
      simp only [h0, ↓reduceIte, Real.log_div hu0_pos.ne' hpos.ne', u0, Real.log_rpow (hk 0)]; ring
  have hg2_t1 : (if 1 - P.p 0 = 0 then (0 : ℝ) else (1 - P.p 0) * Real.log (u1 / (1 - P.p 0))) =
      (β / (B - 3 / 4)) * ((1 - P.p 0) * Real.log S) - (1 - P.p 0) * Real.log (1 - P.p 0) := by
    by_cases h1 : 1 - P.p 0 = 0
    · simp [h1]
    · have hpos : 0 < 1 - P.p 0 := lt_of_le_of_ne (by linarith [P.le_one 0]) (Ne.symm h1)
      simp only [h1, ↓reduceIte, Real.log_div hu1_pos.ne' hpos.ne', u1, Real.log_rpow hS_pos]; ring
  rw [hg2_t0, hg2_t1] at hg2
  have hbin_scaled := mul_le_mul_of_nonneg_left (hg2.trans hlogZ) hB34_pos.le
  have hc0 : (B - 3 / 4) * ((B / (B - 3 / 4)) * (P.p 0 * Real.log (k 0))) =
      B * (P.p 0 * Real.log (k 0)) := by rw [← mul_assoc, mul_div_cancel₀ _ hB34_pos.ne']
  have hc1 : (B - 3 / 4) * ((β / (B - 3 / 4)) * ((1 - P.p 0) * Real.log S)) =
      β * ((1 - P.p 0) * Real.log S) := by rw [← mul_assoc, mul_div_cancel₀ _ hB34_pos.ne']
  have htail_scaled := mul_le_mul_of_nonneg_left htail_le hβ.le
  unfold binEnt at hW htail_scaled ⊢
  simp only [Real.negMulLog_def] at hW htail_scaled ⊢
  linarith

/-! ### 4. Conditional Tail Contraction (Section 8, Equation (16)) -/

/-- Weighted Cauchy–Schwarz curvature lemma: on any interior simplex point `q` and zero-sum
tangent vector `v`, `∑ j, v_j^2 * (1 - 2 q_j) / (q_j (1 - q_j)) ≥ 0`. -/
lemma tail_curvature_nonneg {m : ℕ} {q v : Fin m → ℝ}
    (hq0 : ∀ j, 0 < q j) (hq1 : ∀ j, q j < 1) (hqsum : ∑ j, q j = 1) (hvsum : ∑ j, v j = 0) :
    0 ≤ ∑ j : Fin m, (v j) ^ 2 * ((1 - 2 * q j) / (q j * (1 - q j))) := by
  by_cases hall : ∀ j : Fin m, q j ≤ 1 / 2
  · refine Finset.sum_nonneg fun j _ => ?_
    refine mul_nonneg (sq_nonneg _) (div_nonneg (by linarith [hall j]) (mul_pos (hq0 j) (sub_pos.mpr (hq1 j))).le)
  · push Not at hall
    rcases hall with ⟨j₀, hj₀⟩
    let s := Finset.univ.erase j₀
    have hq_rest_sum : ∑ j ∈ s, q j = 1 - q j₀ := by
      have := Finset.add_sum_erase Finset.univ q (Finset.mem_univ j₀)
      linarith
    have hv_rest_sum : ∑ j ∈ s, v j = -v j₀ := by
      have := Finset.add_sum_erase Finset.univ v (Finset.mem_univ j₀)
      linarith
    have hq_lt : ∀ j ∈ s, q j ≤ 1 - q j₀ := fun j hj => by
      have := Finset.single_le_sum (f := q) (fun i _ => (hq0 i).le) hj
      linarith
    have h1mj0_pos : 0 < 1 - q j₀ := sub_pos.mpr (hq1 j₀)
    have h1m2_j0 : 0 < 1 - 2 * (1 - q j₀) := by linarith
    have h1m2_j : ∀ j ∈ s, 0 < 1 - 2 * q j := fun j hj => by linarith [hq_lt j hj]
    let f : ℝ → ℝ := fun x => x * (1 - x) / (1 - 2 * x)
    have hf_pos : ∀ j ∈ s, 0 < f (q j) := fun j hj =>
      div_pos (mul_pos (hq0 j) (sub_pos.mpr (hq1 j))) (h1m2_j j hj)
    have hf0_pos : 0 < f (1 - q j₀) := by
      dsimp only [f]
      exact div_pos (mul_pos h1mj0_pos (by linarith [hq0 j₀])) h1m2_j0
    -- Key monotonicity: `f(x)/x = (1 - x)/(1 - 2x)` is increasing on `(0, 1/2)`.
    have hf_sum_le : ∑ j ∈ s, f (q j) ≤ f (1 - q j₀) := by
      have hpt : ∀ j ∈ s, f (q j) ≤ q j * (f (1 - q j₀) / (1 - q j₀)) := by
        intro j hj
        have hle := hq_lt j hj
        have h1 : (1 - q j) / (1 - 2 * q j) ≤ (1 - (1 - q j₀)) / (1 - 2 * (1 - q j₀)) := by
          rw [div_le_div_iff₀ (h1m2_j j hj) h1m2_j0]
          nlinarith
        have hmul := mul_le_mul_of_nonneg_left h1 (hq0 j).le
        have hL : q j * ((1 - q j) / (1 - 2 * q j)) = f (q j) := by dsimp only [f]; ring
        have hR : q j * ((1 - (1 - q j₀)) / (1 - 2 * (1 - q j₀))) = q j * (f (1 - q j₀) / (1 - q j₀)) := by
          dsimp only [f]; field_simp [h1mj0_pos.ne']
        linarith
      calc ∑ j ∈ s, f (q j)
          ≤ ∑ j ∈ s, q j * (f (1 - q j₀) / (1 - q j₀)) := Finset.sum_le_sum hpt
        _ = (∑ j ∈ s, q j) * (f (1 - q j₀) / (1 - q j₀)) := (Finset.sum_mul _ _ _).symm
        _ = f (1 - q j₀) := by rw [hq_rest_sum, mul_div_cancel₀ _ h1mj0_pos.ne']
    -- Cauchy–Schwarz: `(∑ v_j)^2 ≤ (∑ v_j^2 / f(q j)) * (∑ f(q j))`!
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
      (fun j => v j / Real.sqrt (f (q j))) (fun j => Real.sqrt (f (q j)))
    have hcs_L : (∑ j ∈ s, (v j / Real.sqrt (f (q j))) * Real.sqrt (f (q j))) ^ 2 = (v j₀) ^ 2 := by
      have hpt : ∀ j ∈ s, (v j / Real.sqrt (f (q j))) * Real.sqrt (f (q j)) = v j := fun j hj =>
        div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hf_pos j hj)).ne'
      rw [Finset.sum_congr rfl hpt, hv_rest_sum, neg_sq]
    have hcs_R1 : ∑ j ∈ s, (v j / Real.sqrt (f (q j))) ^ 2 =
        ∑ j ∈ s, (v j) ^ 2 * ((1 - 2 * q j) / (q j * (1 - q j))) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [div_pow, Real.sq_sqrt (hf_pos j hj).le]
      dsimp only [f]; field_simp [(hq0 j).ne', (sub_pos.mpr (hq1 j)).ne', (h1m2_j j hj).ne']
    have hcs_R2 : ∑ j ∈ s, (Real.sqrt (f (q j))) ^ 2 = ∑ j ∈ s, f (q j) :=
      Finset.sum_congr rfl fun j hj => Real.sq_sqrt (hf_pos j hj).le
    rw [hcs_L, hcs_R1, hcs_R2] at hcs
    have hrest_nn : 0 ≤ ∑ j ∈ s, (v j) ^ 2 * ((1 - 2 * q j) / (q j * (1 - q j))) :=
      Finset.sum_nonneg fun j hj =>
        mul_nonneg (sq_nonneg _) (div_nonneg (h1m2_j j hj).le (mul_pos (hq0 j) (sub_pos.mpr (hq1 j))).le)
    have hmul_le : (v j₀) ^ 2 ≤
        (∑ j ∈ s, (v j) ^ 2 * ((1 - 2 * q j) / (q j * (1 - q j)))) * f (1 - q j₀) :=
      hcs.trans (mul_le_mul_of_nonneg_left hf_sum_le hrest_nn)
    have hdiv_le : (v j₀) ^ 2 / f (1 - q j₀) ≤
        ∑ j ∈ s, (v j) ^ 2 * ((1 - 2 * q j) / (q j * (1 - q j))) :=
      (div_le_iff₀ hf0_pos).mpr hmul_le
    have hj0_eq : (v j₀) ^ 2 * ((1 - 2 * q j₀) / (q j₀ * (1 - q j₀))) = -((v j₀) ^ 2 / f (1 - q j₀)) := by
      dsimp only [f]
      field_simp [(hq0 j₀).ne', h1mj0_pos.ne', h1m2_j0.ne']
      ring
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), hj0_eq]
    linarith

/-- **Equation (16) (Conditional Tail Contraction)**:
`∑ j : Fin 5, klBin (p j) (R j) ≤ 2 * D_KL(p || R)` for any `p` on the 5-simplex and strictly positive `R`. -/
theorem tail_klBin_sum_le_two_kl {p R : Fin 5 → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hpsum : ∑ j, p j = 1)
    (hR0 : ∀ j, 0 < R j) (hRsum : ∑ j, R j = 1) :
    ∑ j : Fin 5, klBin (p j) (R j) ≤
      2 * ∑ j : Fin 5, (if p j = 0 then 0 else p j * Real.log (p j / R j)) := by
  have hR1 : ∀ j : Fin 5, R j < 1 := fun j => by
    have hex : ∃ k : Fin 5, k ≠ j := by
      fin_cases j
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
    rcases hex with ⟨k, hkj⟩
    have hsub : ({j, k} : Finset (Fin 5)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => (hR0 i).le)
    rw [Finset.sum_pair hkj.symm, hRsum] at hle
    linarith [hR0 k]
  have hp1 : ∀ j : Fin 5, p j ≤ 1 := fun j => by
    have := Finset.single_le_sum (f := p) (fun i _ => hp0 i) (Finset.mem_univ j)
    linarith
  let v : Fin 5 → ℝ := fun j => p j - R j
  have hvsum : ∑ j : Fin 5, v j = 0 := by
    simp only [v, Finset.sum_sub_distrib, hpsum, hRsum, sub_self]
  let q : ℝ → Fin 5 → ℝ := fun t j => (1 - t) * R j + t * p j
  let φ : ℝ → ℝ := fun x => x * Real.log x - (1 - x) * Real.log (1 - x)
  let F : (Fin 5 → ℝ) → ℝ := fun u => ∑ j : Fin 5, φ (u j)
  let g : ℝ → ℝ := fun t => F (q t) - F R - t * ∑ j : Fin 5, v j * (Real.log (R j) + Real.log (1 - R j))
  let g' : ℝ → ℝ := fun t => ∑ j : Fin 5, v j * (Real.log (q t j) + Real.log (1 - q t j) - Real.log (R j) - Real.log (1 - R j))
  have hq_bounds : ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ j : Fin 5, 0 < q t j ∧ q t j < 1 := by
    intro t ht j
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t < 1 := ht.2
    dsimp only [q]
    constructor
    · nlinarith [hR0 j, hp0 j]
    · nlinarith [hR1 j, hp1 j]
  have hq_sum : ∀ t : ℝ, ∑ j : Fin 5, q t j = 1 := fun t => by
    simp only [q, Finset.sum_add_distrib, ← Finset.mul_sum, hRsum, hpsum]; ring
  have hderiv_φ : ∀ x : ℝ, 0 < x → x < 1 →
      HasDerivAt φ (Real.log x + Real.log (1 - x) + 2) x := by
    intro x hx0 hx1
    have h1x : 0 < 1 - x := sub_pos.mpr hx1
    have hd1 : HasDerivAt (fun y : ℝ => y * Real.log y) (1 * Real.log x + x * x⁻¹) x :=
      (hasDerivAt_id x).mul (Real.hasDerivAt_log hx0.ne')
    have hd2 : HasDerivAt (fun y : ℝ => (1 - y) * Real.log (1 - y))
        ((-1) * Real.log (1 - x) + (1 - x) * ((1 - x)⁻¹ * (-1))) x := by
      have hsub : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
      have hlog : HasDerivAt (fun y : ℝ => Real.log (1 - y)) ((1 - x)⁻¹ * (-1)) x :=
        HasDerivAt.comp x (Real.hasDerivAt_log h1x.ne') hsub
      exact hsub.mul hlog
    convert hd1.fun_sub hd2 using 1
    field_simp [hx0.ne', h1x.ne']; ring
  have hderiv_g : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivAt g (g' t) t := by
    intro t ht
    have hqt := hq_bounds t ht
    have hd_q : ∀ j : Fin 5, HasDerivAt (fun s : ℝ => q s j) (v j) t := fun j => by
      have h1 : (fun s : ℝ => q s j) = (fun s : ℝ => R j + s * v j) := funext fun s => by dsimp only [q, v]; ring
      rw [h1]
      simpa using (hasDerivAt_const t (R j)).fun_add ((hasDerivAt_id t).mul_const (v j))
    have hd_F : HasDerivAt (fun s : ℝ => F (q s))
        (∑ j : Fin 5, (Real.log (q t j) + Real.log (1 - q t j) + 2) * v j) t :=
      HasDerivAt.fun_sum fun j _ => by
        simpa only [Function.comp_def] using
          HasDerivAt.comp t (hderiv_φ (q t j) (hqt j).1 (hqt j).2) (hd_q j)
    have hd_lin : HasDerivAt (fun s : ℝ => s * ∑ j : Fin 5, v j * (Real.log (R j) + Real.log (1 - R j)))
        (∑ j : Fin 5, v j * (Real.log (R j) + Real.log (1 - R j))) t := by
      simpa using (hasDerivAt_id t).mul_const (∑ j : Fin 5, v j * (Real.log (R j) + Real.log (1 - R j)))
    convert (hd_F.sub_const (F R)).fun_sub hd_lin using 1
    dsimp only [g']
    rw [← Finset.sum_sub_distrib]
    have h2v : ∑ j : Fin 5, (2 : ℝ) * v j = 0 := by rw [← Finset.mul_sum, hvsum, mul_zero]
    have hsplit : (∑ j : Fin 5, ((Real.log (q t j) + Real.log (1 - q t j) + 2) * v j -
          v j * (Real.log (R j) + Real.log (1 - R j)))) =
        (∑ j : Fin 5, v j * (Real.log (q t j) + Real.log (1 - q t j) - Real.log (R j) - Real.log (1 - R j))) +
        ∑ j : Fin 5, 2 * v j := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
    linarith
  have hderiv_g' : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt g' (∑ j : Fin 5, (v j) ^ 2 * ((1 - 2 * q t j) / (q t j * (1 - q t j)))) t := by
    intro t ht
    have hqt := hq_bounds t ht
    have hd_q : ∀ j : Fin 5, HasDerivAt (fun s : ℝ => q s j) (v j) t := fun j => by
      have h1 : (fun s : ℝ => q s j) = (fun s : ℝ => R j + s * v j) := funext fun s => by dsimp only [q, v]; ring
      rw [h1]
      simpa using (hasDerivAt_const t (R j)).fun_add ((hasDerivAt_id t).mul_const (v j))
    have hd_term : ∀ j : Fin 5,
        HasDerivAt (fun s : ℝ => v j * (Real.log (q s j) + Real.log (1 - q s j) - Real.log (R j) - Real.log (1 - R j)))
          ((v j) ^ 2 * ((1 - 2 * q t j) / (q t j * (1 - q t j)))) t := by
      intro j
      have h1q : 0 < 1 - q t j := sub_pos.mpr (hqt j).2
      have h1 : HasDerivAt (fun s : ℝ => Real.log (q s j)) ((q t j)⁻¹ * v j) t :=
        HasDerivAt.comp t (Real.hasDerivAt_log (hqt j).1.ne') (hd_q j)
      have hsub1 : HasDerivAt (fun s : ℝ => 1 - q s j) (-v j) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hd_q j)
      have h2 : HasDerivAt (fun s : ℝ => Real.log (1 - q s j)) ((1 - q t j)⁻¹ * (-v j)) t :=
        HasDerivAt.comp t (Real.hasDerivAt_log h1q.ne') hsub1
      have hcomb := (((h1.fun_add h2).sub_const (Real.log (R j))).sub_const (Real.log (1 - R j))).const_mul (v j)
      convert hcomb using 1
      field_simp [(hqt j).1.ne', h1q.ne']; ring
    exact HasDerivAt.fun_sum fun j _ => hd_term j
  -- Step 1: `g'` is monotone on `[0, 1)` since `g'' ≥ 0` on `[0, 1)`, hence `g'(t) ≥ g'(0) = 0`.
  have hg'_nonneg : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 ≤ g' t := by
    have hmono : MonotoneOn g' (Set.Ico 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_ ?_ ?_
      · exact fun t ht => (hderiv_g' t ht).continuousAt.continuousWithinAt
      · intro t ht; rw [interior_Ico] at ht
        exact (hderiv_g' t (Set.Ioo_subset_Ico_self ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' : t ∈ Set.Ico (0 : ℝ) 1 := by
          rw [interior_Ico] at ht; exact Set.Ioo_subset_Ico_self ht
        rw [(hderiv_g' t ht').deriv]
        exact tail_curvature_nonneg (fun j => (hq_bounds t ht' j).1) (fun j => (hq_bounds t ht' j).2)
          (hq_sum t) hvsum
    have hg'0 : g' 0 = 0 := by simp [g', q]
    intro t ht
    rw [← hg'0]
    exact hmono ⟨le_rfl, zero_lt_one⟩ ht ht.1
  -- Step 2: `g` is continuous on `[0, 1]` and has `deriv g ≥ 0` on `(0, 1)`, hence `g(1) ≥ g(0) = 0`.
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
    have hcont : Continuous g := by
      dsimp only [g, F, φ, q]
      refine Continuous.sub (Continuous.sub ?_ continuous_const) (continuous_id.mul continuous_const)
      have hterm : ∀ j : Fin 5, Continuous (fun t : ℝ =>
          ((1 - t) * R j + t * p j) * Real.log ((1 - t) * R j + t * p j) -
          (1 - ((1 - t) * R j + t * p j)) * Real.log (1 - ((1 - t) * R j + t * p j))) := fun j => by
        have hq_cont : Continuous (fun t : ℝ => (1 - t) * R j + t * p j) := by fun_prop
        exact (Real.continuous_mul_log.comp hq_cont).sub
          (Real.continuous_mul_log.comp (continuous_const.sub hq_cont))
      simp_rw [Fin.sum_univ_five]
      exact ((((hterm 0).add (hterm 1)).add (hterm 2)).add (hterm 3)).add (hterm 4)
    exact hcont.continuousOn
  have hg_mono : MonotoneOn g (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hg_cont ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      exact (hderiv_g t (Set.Ioo_subset_Ico_self ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hderiv_g t (Set.Ioo_subset_Ico_self ht)).deriv]
      exact hg'_nonneg t (Set.Ioo_subset_Ico_self ht)
  have hg0 : g 0 = 0 := by simp [g, q]
  have hg1_nonneg : 0 ≤ g 1 := by
    rw [← hg0]
    exact hg_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  -- Step 3: Algebraically identify `g 1 = D_KL(p || R) - ∑ (1 - p j) log ((1 - p j) / (1 - R j))`!
  have hg1_eq : g 1 =
      (∑ j : Fin 5, if p j = 0 then 0 else p j * Real.log (p j / R j)) -
      (∑ j : Fin 5, if p j = 1 then 0 else (1 - p j) * Real.log ((1 - p j) / (1 - R j))) := by
    dsimp only [g, F, φ, q, v]
    simp only [sub_self, zero_mul, zero_add, one_mul]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : (if p j = 0 then (0 : ℝ) else p j * Real.log (p j / R j)) =
        p j * Real.log (p j) - p j * Real.log (R j) := by
      by_cases h : p j = 0
      · simp [h]
      · have hpj : 0 < p j := lt_of_le_of_ne (hp0 j) (Ne.symm h)
        simp only [h, ↓reduceIte, Real.log_div hpj.ne' (hR0 j).ne']; ring
    have h2 : (if p j = 1 then (0 : ℝ) else (1 - p j) * Real.log ((1 - p j) / (1 - R j))) =
        (1 - p j) * Real.log (1 - p j) - (1 - p j) * Real.log (1 - R j) := by
      by_cases h : p j = 1
      · simp [h]
      · have h1p : 0 < 1 - p j := sub_pos.mpr (lt_of_le_of_ne (hp1 j) h)
        have h1R : 0 < 1 - R j := sub_pos.mpr (hR1 j)
        simp only [h, ↓reduceIte, Real.log_div h1p.ne' h1R.ne']; ring
    rw [h1, h2]; ring
  have hkl_split : ∑ j : Fin 5, klBin (p j) (R j) =
      (∑ j : Fin 5, if p j = 0 then 0 else p j * Real.log (p j / R j)) +
      (∑ j : Fin 5, if p j = 1 then 0 else (1 - p j) * Real.log ((1 - p j) / (1 - R j))) := by
    unfold klBin; rw [Finset.sum_add_distrib]
  linarith

/-! ### 5. Reference Segment Bound (Eq. (17)) & Dyadic Tree Checker -/

/-- 3-state bit divergence contraction:
`klBin (z + (1 - z) p_m) (r + (1 - r) R_m) ≤ klBin z r + (1 - z) klBin p_m R_m`. -/
lemma bit_kl_le_zero_add_tail {z p_m r R_m : ℝ}
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hp0 : 0 ≤ p_m) (hp1 : p_m ≤ 1)
    (hr0 : 0 < r) (hr1 : r < 1) (hR0 : 0 < R_m) (hR1 : R_m < 1) :
    klBin (z + (1 - z) * p_m) (r + (1 - r) * R_m) ≤
      klBin z r + (1 - z) * klBin p_m R_m := by
  set q := z + (1 - z) * p_m
  set r_m := r + (1 - r) * R_m
  have hr_m0 : 0 < r_m := by nlinarith
  have hr_m1 : r_m < 1 := by nlinarith
  have h1mrm : 1 - r_m = (1 - r) * (1 - R_m) := by dsimp only [r_m]; ring
  have h1mq : 1 - q = (1 - z) * (1 - p_m) := by dsimp only [q]; ring
  by_cases hz_eq1 : z = 1
  · subst hz_eq1
    have hq1 : q = 1 := by dsimp only [q]; ring
    rw [hq1]; unfold klBin
    simp only [one_ne_zero, ↓reduceIte, one_mul, add_zero]
    rw [Real.log_div one_ne_zero hr_m0.ne', Real.log_div one_ne_zero hr0.ne']
    have hle : r ≤ r_m := by dsimp only [r_m]; nlinarith
    linarith [Real.log_le_log hr0 hle]
  · have h1z_pos : 0 < 1 - z := sub_pos.mpr (lt_of_le_of_ne hz1 hz_eq1)
    have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
    have h1R_pos : 0 < 1 - R_m := sub_pos.mpr hR1
    -- 2-term log-sum on `(z, (1 - z) p_m)` vs `(r, (1 - r) R_m)`:
    have hls : (if q = 0 then (0 : ℝ) else q * Real.log (q / r_m)) ≤
        (if z = 0 then 0 else z * Real.log (z / r)) +
        (if (1 - z) * p_m = 0 then 0 else ((1 - z) * p_m) * Real.log (((1 - z) * p_m) / ((1 - r) * R_m))) := by
      have hg := gibbs_two_le hz0 (mul_nonneg h1z_pos.le hp0) hr0 (mul_pos h1r_pos hR0)
      have hneg : ∀ (a b : ℝ), 0 ≤ a → 0 < b →
          (if a = 0 then (0 : ℝ) else a * Real.log (b / a)) =
          -(if a = 0 then 0 else a * Real.log (a / b)) := fun a b ha hb => by
        by_cases h : a = 0
        · simp [h]
        · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm h)
          simp only [h, ↓reduceIte, Real.log_div hb.ne' hap.ne', Real.log_div hap.ne' hb.ne']; ring
      have hq_nn : 0 ≤ q := by dsimp only [q]; positivity
      change _ ≤ if q = 0 then 0 else q * Real.log (r_m / q) at hg
      rw [hneg z r hz0 hr0, hneg ((1 - z) * p_m) ((1 - r) * R_m) (mul_nonneg h1z_pos.le hp0) (mul_pos h1r_pos hR0),
          hneg q r_m hq_nn hr_m0] at hg
      linarith
    have hterm_pm : (if (1 - z) * p_m = 0 then (0 : ℝ)
        else ((1 - z) * p_m) * Real.log (((1 - z) * p_m) / ((1 - r) * R_m))) =
        (1 - z) * p_m * Real.log ((1 - z) / (1 - r)) +
        (1 - z) * (if p_m = 0 then 0 else p_m * Real.log (p_m / R_m)) := by
      by_cases hpm : p_m = 0
      · simp [hpm]
      · have hpm_pos : 0 < p_m := lt_of_le_of_ne hp0 (Ne.symm hpm)
        have hne : (1 - z) * p_m ≠ 0 := mul_ne_zero h1z_pos.ne' hpm_pos.ne'
        simp only [hpm, hne, ↓reduceIte]
        rw [show ((1 - z) * p_m) / ((1 - r) * R_m) = ((1 - z) / (1 - r)) * (p_m / R_m) by
              field_simp [h1r_pos.ne', hR0.ne'],
            Real.log_mul (div_pos h1z_pos h1r_pos).ne' (div_pos hpm_pos hR0).ne']; ring
    have hterm_1mq : (if q = 1 then (0 : ℝ) else (1 - q) * Real.log ((1 - q) / (1 - r_m))) =
        (1 - z) * (1 - p_m) * Real.log ((1 - z) / (1 - r)) +
        (1 - z) * (if p_m = 1 then 0 else (1 - p_m) * Real.log ((1 - p_m) / (1 - R_m))) := by
      have hiff : q = 1 ↔ p_m = 1 := by
        constructor <;> intro h
        · have : (1 - z) * (1 - p_m) = 0 := by linarith
          rcases mul_eq_zero.mp this with h1 | h2
          · exact absurd h1 h1z_pos.ne'
          · linarith
        · subst h; dsimp only [q]; ring
      by_cases hpm1 : p_m = 1
      · have hq1 := hiff.mpr hpm1; simp [hq1, hpm1]
      · have hqne1 : q ≠ 1 := fun h => hpm1 (hiff.mp h)
        have h1pm_pos : 0 < 1 - p_m := sub_pos.mpr (lt_of_le_of_ne hp1 hpm1)
        simp only [hqne1, hpm1, ↓reduceIte, h1mq, h1mrm]
        rw [show ((1 - z) * (1 - p_m)) / ((1 - r) * (1 - R_m)) = ((1 - z) / (1 - r)) * ((1 - p_m) / (1 - R_m)) by
              field_simp [h1r_pos.ne', h1R_pos.ne'],
            Real.log_mul (div_pos h1z_pos h1r_pos).ne' (div_pos h1pm_pos h1R_pos).ne']; ring
    unfold klBin
    simp only [hz_eq1, ↓reduceIte]
    linarith

/-- **Equation (17) + concavity in `z` (`segment_real_sound`)**:
If `a Y + (1 - a) T - (1 - B) klBin a r ≥ 0` and `b Y + (1 - b) T - (1 - B) klBin b r ≥ 0`,
then Eq. (14) holds for EVERY `P : FinDist (Fin 6)` with `a ≤ P.p 0 ≤ b`! -/
theorem segment_real_sound {B β : ℝ} {k : Fin 6 → ℝ} {a b r : ℝ} {R : Fin 5 → ℝ}
    (hβ12 : (1 / 2 : ℝ) ≤ β) (hB1 : B ≤ 1)
    (hk : ∀ c, 0 < k c)
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (hr0 : 0 < r) (hr1 : r < 1)
    (hR0 : ∀ j, 0 < R j) (hRsum : ∑ j, R j = 1)
    {Y T : ℝ}
    (hY : Y ≤ B * Real.log (r / k 0) - Real.log (geomPred (fun m => r + (1 - r) * R m.castSucc) 0))
    (hT : ∀ j : Fin 5, T ≤ B * Real.log (1 - r) + β * Real.log (R j / k j.succ) -
      Real.log (geomPred (fun m => r + (1 - r) * R m.castSucc) j.succ))
    (hEndA : 0 ≤ a * Y + (1 - a) * T - (1 - B) * klBin a r)
    (hEndB : 0 ≤ b * Y + (1 - b) * T - (1 - B) * klBin b r) :
    ∀ P : FinDist (Fin 6), a ≤ P.p 0 → P.p 0 ≤ b →
      B * (P.p 0 * Real.log (k 0)) + β * ∑ j : Fin 5, P.p j.succ * Real.log (k j.succ) ≤
        W_six P - B * binEnt (P.p 0) - β * (P.ent - binEnt (P.p 0)) := by
  let rVec : Fin 4 → ℝ := fun m => r + (1 - r) * R m.castSucc
  have hR1 : ∀ j : Fin 5, R j < 1 := fun j => by
    have hex : ∃ l : Fin 5, l ≠ j := by
      fin_cases j
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
    rcases hex with ⟨l, hlj⟩
    have hsub : ({j, l} : Finset (Fin 5)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => (hR0 i).le)
    rw [Finset.sum_pair hlj.symm, hRsum] at hle
    linarith [hR0 l]
  have hrVec : ∀ m : Fin 4, 0 < rVec m ∧ rVec m < 1 := fun m => by
    dsimp only [rVec]; constructor <;> nlinarith [hR0 m.castSucc, hR1 m.castSucc]
  intro P hPa hPb
  set z := P.p 0
  have hz0 : 0 ≤ z := P.nonneg 0
  have hz1 : z ≤ 1 := P.le_one 0
  -- Step 1: Concavity of `z ↦ z Y + (1 - z) T - (1 - B) klBin z r` gives nonnegativity at `z ∈ [a, b]`!
  have hconc_z : 0 ≤ z * Y + (1 - z) * T - (1 - B) * klBin z r := by
    by_cases heq : a = b
    · have hz_eq : z = a := by linarith
      rw [hz_eq]; exact hEndA
    · have hba : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne hab heq)
      set t : ℝ := (z - a) / (b - a)
      have ht0 : 0 ≤ t := div_nonneg (by linarith) hba.le
      have ht1 : t ≤ 1 := (div_le_one hba).mpr (by linarith)
      have h1mt : 0 ≤ 1 - t := sub_nonneg.mpr ht1
      have hz_mix : z = (1 - t) * a + t * b := by dsimp only [t]; field_simp [hba.ne']; ring
      have hbin_conc := binEnt_concaveOn.2 ⟨ha0, by linarith⟩ ⟨by linarith, hb1⟩ h1mt ht0 (by ring)
      simp only [smul_eq_mul] at hbin_conc
      rw [← hz_mix] at hbin_conc
      have hkl_conv : klBin z r ≤ (1 - t) * klBin a r + t * klBin b r := by
        rw [show klBin z r = -(z * Real.log r + (1 - z) * Real.log (1 - r)) - binEnt z by
              linarith [binEnt_eq_crossEnt_sub_klBin hz0 hz1 hr0 hr1],
            show klBin a r = -(a * Real.log r + (1 - a) * Real.log (1 - r)) - binEnt a by
              linarith [binEnt_eq_crossEnt_sub_klBin ha0 (by linarith) hr0 hr1],
            show klBin b r = -(b * Real.log r + (1 - b) * Real.log (1 - r)) - binEnt b by
              linarith [binEnt_eq_crossEnt_sub_klBin (by linarith) hb1 hr0 hr1]]
        have hlin : z * Real.log r + (1 - z) * Real.log (1 - r) =
            (1 - t) * (a * Real.log r + (1 - a) * Real.log (1 - r)) +
            t * (b * Real.log r + (1 - b) * Real.log (1 - r)) := by rw [hz_mix]; ring
        linarith
      have hcomb : (1 - t) * (a * Y + (1 - a) * T - (1 - B) * klBin a r) +
          t * (b * Y + (1 - b) * T - (1 - B) * klBin b r) ≤
          z * Y + (1 - z) * T - (1 - B) * klBin z r := by
        have hmul := mul_le_mul_of_nonneg_left hkl_conv (sub_nonneg.mpr hB1)
        have hlin : (1 - t) * (a * Y + (1 - a) * T) + t * (b * Y + (1 - b) * T) = z * Y + (1 - z) * T := by
          rw [hz_mix]; ring
        linarith
      linarith [mul_nonneg h1mt hEndA, mul_nonneg ht0 hEndB]
  -- Step 2: Bound `W_six P` from below using Eq. (16) and 3-state bit KL contraction!
  have hW_eq := W_six_eq_neg_log_geomPred_sub_kl P hrVec
  have hq_eq : ∀ m : Fin 4, (P.map (cellBit m)).p false = z + P.p m.castSucc.succ := fun m => by
    change (∑ c : Fin 6, if cellBit m c = false then P.p c else 0) = P.p 0 + P.p m.castSucc.succ
    fin_cases m <;> simp [Fin.sum_univ_six, cellBit]
  by_cases hz_eq1 : z = 1
  · -- Degenerate boundary `z = 1`: all tail probabilities are 0!
    have hPj0 : ∀ j : Fin 5, P.p j.succ = 0 := fun j => by
      have hsum := fin6_tail_sum P
      have h0 : ∑ i : Fin 5, P.p i.succ = 0 := by linarith
      exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => P.nonneg i.succ).mp h0 j (Finset.mem_univ j)
    have hW_ge : -Real.log (geomPred rVec 0) - klBin 1 r ≤ W_six P := by
      rw [hW_eq]
      have hg_sum : ∑ c : Fin 6, P.p c * Real.log (geomPred rVec c) = Real.log (geomPred rVec 0) := by
        simp only [Fin.sum_univ_six]
        have h0 : P.p 0 = 1 := hz_eq1
        have h1 : P.p 1 = 0 := hPj0 0
        have h2 : P.p 2 = 0 := hPj0 1
        have h3 : P.p 3 = 0 := hPj0 2
        have h4 : P.p 4 = 0 := hPj0 3
        have h5 : P.p 5 = 0 := hPj0 4
        rw [h0, h1, h2, h3, h4, h5]; ring
      have hkl_le : ∀ m : Fin 4, klBin ((P.map (cellBit m)).p false) (rVec m) ≤ klBin 1 r := fun m => by
        rw [hq_eq m, hPj0 m.castSucc, add_zero, hz_eq1]
        have := bit_kl_le_zero_add_tail (z := 1) (p_m := 0) (r := r) (R_m := R m.castSucc)
          zero_le_one le_rfl le_rfl zero_le_one hr0 hr1 (hR0 _) (hR1 _)
        simpa [rVec] using this
      have hsum_kl : ∑ m : Fin 4, klBin ((P.map (cellBit m)).p false) (rVec m) ≤ 4 * klBin 1 r := by
        have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4))) fun m _ => hkl_le m
        simpa using this
      linarith
    have hbin1 : binEnt 1 = 0 := by simp [binEnt]
    have hPent : P.ent = 0 := by
      unfold FinDist.ent
      simp only [Fin.sum_univ_six, Real.negMulLog_def]
      have h0 : P.p 0 = 1 := hz_eq1
      have h1 : P.p 1 = 0 := hPj0 0
      have h2 : P.p 2 = 0 := hPj0 1
      have h3 : P.p 3 = 0 := hPj0 2
      have h4 : P.p 4 = 0 := hPj0 3
      have h5 : P.p 5 = 0 := hPj0 4
      rw [h0, h1, h2, h3, h4, h5]; simp
    have hkl1 : klBin 1 r = -Real.log r := by
      unfold klBin; simp
    have htail0 : ∑ j : Fin 5, P.p j.succ * Real.log (k j.succ) = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [hPj0 j]
    have hY' : Y ≤ B * (Real.log r - Real.log (k 0)) - Real.log (geomPred rVec 0) := by
      rwa [Real.log_div hr0.ne' (hk 0).ne'] at hY
    change B * (z * Real.log (k 0)) + β * _ ≤ W_six P - B * binEnt z - β * (P.ent - binEnt z)
    rw [hz_eq1] at hconc_z ⊢
    rw [htail0, hbin1, hPent]
    rw [hkl1] at hconc_z hW_ge
    nlinarith
  · -- Main case `z < 1`: define normalized tail `p : Fin 5 → ℝ`, `p j = P.p j.succ / (1 - z)`.
    have h1z_pos : 0 < 1 - z := sub_pos.mpr (lt_of_le_of_ne hz1 hz_eq1)
    let p : Fin 5 → ℝ := fun j => P.p j.succ / (1 - z)
    have hp0 : ∀ j : Fin 5, 0 ≤ p j := fun j => div_nonneg (P.nonneg j.succ) h1z_pos.le
    have hpsum : ∑ j : Fin 5, p j = 1 := by
      simp only [p, ← Finset.sum_div, fin6_tail_sum P]
      change (1 - z) / (1 - z) = 1
      exact div_self h1z_pos.ne'
    have hp1 : ∀ j : Fin 5, p j ≤ 1 := fun j => by
      have := Finset.single_le_sum (f := p) (fun i _ => hp0 i) (Finset.mem_univ j); linarith
    have hkl_tail := tail_klBin_sum_le_two_kl hp0 hpsum hR0 hRsum
    let Dkl : ℝ := ∑ j : Fin 5, if p j = 0 then 0 else p j * Real.log (p j / R j)
    have hDkl_nn : 0 ≤ Dkl := by
      have hsum_nn : 0 ≤ ∑ j : Fin 5, klBin (p j) (R j) :=
        Finset.sum_nonneg fun j _ => klBin_nonneg_real (hp0 j) (hp1 j) (hR0 j) (hR1 j)
      linarith
    have hkl4_le : ∑ m : Fin 4, klBin ((P.map (cellBit m)).p false) (rVec m) ≤
        4 * klBin z r + (1 - z) * (2 * Dkl) := by
      have hpt : ∀ m : Fin 4, klBin ((P.map (cellBit m)).p false) (rVec m) ≤
          klBin z r + (1 - z) * klBin (p m.castSucc) (R m.castSucc) := fun m => by
        rw [hq_eq m]
        have heq : z + P.p m.castSucc.succ = z + (1 - z) * p m.castSucc := by
          dsimp only [p]; rw [mul_div_cancel₀ _ h1z_pos.ne']
        rw [heq]
        exact bit_kl_le_zero_add_tail hz0 hz1 (hp0 _) (hp1 _) hr0 hr1 (hR0 _) (hR1 _)
      have hsum4 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4))) fun m _ => hpt m
      rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum4
      have h4_le_5 : ∑ m : Fin 4, klBin (p m.castSucc) (R m.castSucc) ≤ ∑ j : Fin 5, klBin (p j) (R j) := by
        simp only [Fin.sum_univ_four, Fin.sum_univ_five]
        change klBin (p 0) (R 0) + klBin (p 1) (R 1) + klBin (p 2) (R 2) + klBin (p 3) (R 3) ≤ _
        have hlast := klBin_nonneg_real (hp0 4) (hp1 4) (hR0 4) (hR1 4)
        linarith
      have hmul := mul_le_mul_of_nonneg_left (h4_le_5.trans hkl_tail) h1z_pos.le
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum4
      push_cast at hsum4
      linarith
    have hW_ge : -(∑ c : Fin 6, P.p c * Real.log (geomPred rVec c)) - klBin z r - (1 / 2 : ℝ) * (1 - z) * Dkl ≤ W_six P := by
      linarith
    -- Rewrite `- B * binEnt z` and `- β * (P.ent - binEnt z)` in terms of `r, R, klBin z r, Dkl`!
    have hbin_rw : -binEnt z = z * Real.log r + (1 - z) * Real.log (1 - r) + klBin z r := by
      linarith [binEnt_eq_crossEnt_sub_klBin hz0 hz1 hr0 hr1]
    have htailEnt_rw : -(P.ent - binEnt z) =
        (∑ j : Fin 5, P.p j.succ * Real.log (R j)) + (1 - z) * Dkl := by
      change -(P.ent - binEnt (P.p 0)) = _
      rw [fin6_ent_sub_binEnt P]
      have h1z_ne : 1 - P.p 0 ≠ 0 := h1z_pos.ne'
      simp only [h1z_ne, ↓reduceIte]
      have hD_expand : (1 - z) * Dkl =
          (∑ j : Fin 5, if P.p j.succ = 0 then 0 else P.p j.succ * Real.log (P.p j.succ)) -
          (1 - z) * Real.log (1 - z) - ∑ j : Fin 5, P.p j.succ * Real.log (R j) := by
        dsimp only [Dkl]
        rw [Finset.mul_sum]
        have h1z_split : (1 - z) * Real.log (1 - z) = ∑ j : Fin 5, P.p j.succ * Real.log (1 - z) := by
          rw [← Finset.sum_mul, fin6_tail_sum P]
        rw [h1z_split, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hPj : P.p j.succ = 0
        · have hpj : p j = 0 := by simp [p, hPj]
          simp [hPj, hpj]
        · have hPj_pos : 0 < P.p j.succ := lt_of_le_of_ne (P.nonneg j.succ) (Ne.symm hPj)
          have hpj_pos : 0 < p j := div_pos hPj_pos h1z_pos
          simp only [hPj, hpj_pos.ne', ↓reduceIte]
          have hlog : Real.log (p j / R j) = Real.log (P.p j.succ) - Real.log (1 - z) - Real.log (R j) := by
            dsimp only [p]
            rw [Real.log_div hpj_pos.ne' (hR0 j).ne', Real.log_div hPj_pos.ne' h1z_pos.ne']
          rw [hlog]; dsimp only [p]; field_simp [h1z_pos.ne']
      linarith
    -- Now combine everything with `hY`, `hT`, `hconc_z`, and `(β - 1/2) (1 - z) Dkl ≥ 0`!
    have hsum_g : ∑ c : Fin 6, P.p c * Real.log (geomPred rVec c) =
        z * Real.log (geomPred rVec 0) + ∑ j : Fin 5, P.p j.succ * Real.log (geomPred rVec j.succ) := by
      simp [Fin.sum_univ_six, Fin.sum_univ_five, z]; ring
    have htail_T : (1 - z) * (T - B * Real.log (1 - r)) ≤
        ∑ j : Fin 5, P.p j.succ * (β * Real.log (R j / k j.succ) - Real.log (geomPred rVec j.succ)) := by
      have h1 : (1 - z) * (T - B * Real.log (1 - r)) =
          ∑ j : Fin 5, P.p j.succ * (T - B * Real.log (1 - r)) := by
        rw [← Finset.sum_mul, fin6_tail_sum P]
      rw [h1]
      refine Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (by linarith [hT j]) (P.nonneg j.succ)
    have htail_T_rw :
        (∑ j : Fin 5, P.p j.succ * (β * Real.log (R j / k j.succ) - Real.log (geomPred rVec j.succ))) =
        β * (∑ j : Fin 5, P.p j.succ * Real.log (R j)) -
        β * (∑ j : Fin 5, P.p j.succ * Real.log (k j.succ)) -
        (∑ j : Fin 5, P.p j.succ * Real.log (geomPred rVec j.succ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by
        rw [Real.log_div (hR0 j).ne' (hk j.succ).ne']; ring
    have hY_z : z * Y ≤ z * (B * (Real.log r - Real.log (k 0)) - Real.log (geomPred rVec 0)) := by
      rw [Real.log_div hr0.ne' (hk 0).ne'] at hY
      exact mul_le_mul_of_nonneg_left hY hz0
    have hdrop : 0 ≤ (β - 1 / 2) * ((1 - z) * Dkl) :=
      mul_nonneg (sub_nonneg.mpr hβ12) (mul_nonneg h1z_pos.le hDkl_nn)
    rw [hsum_g] at hW_ge
    rw [htail_T_rw] at htail_T
    change B * (z * Real.log (k 0)) + β * _ ≤ W_six P - B * binEnt z - β * (P.ent - binEnt z)
    have hB_bin : -B * binEnt z = B * z * Real.log r + B * (1 - z) * Real.log (1 - r) + B * klBin z r := by
      linarith [congrArg (fun t => B * t) hbin_rw]
    have hβ_tail : -β * (P.ent - binEnt z) = β * (∑ j : Fin 5, P.p j.succ * Real.log (R j)) + β * ((1 - z) * Dkl) := by
      linarith [congrArg (fun t => β * t) htailEnt_rw]
    linarith

/-- Soundness of `segmentInt`: when `segmentInt logTab4096 ... = true`, Eq. (14) holds on `[i/d, (i+1)/d]`. -/
theorem segmentInt_sound {i d w0 w1 w2 w3 w4 w5 a b c e f B T N : ℕ}
    (hN4 : 4 * (N / 4) = N) (hT_lo : N ≤ 2 * T) (hB_hi : B ≤ N)
    (hchk : segmentInt logTab4096 i d w0 w1 w2 w3 w4 w5 a b c e f B T N = true) :
    let k : Fin 6 → ℝ := ![(w0 : ℝ) / (D2 : ℝ), (w1 : ℝ) / (D2 : ℝ), (w2 : ℝ) / (D2 : ℝ),
      (w3 : ℝ) / (D2 : ℝ), (w4 : ℝ) / (D2 : ℝ), (w5 : ℝ) / (D2 : ℝ)]
    ∀ P : FinDist (Fin 6), (i : ℝ) / (d : ℝ) ≤ P.p 0 → P.p 0 ≤ ((i + 1 : ℕ) : ℝ) / (d : ℝ) →
      ((B : ℝ) / (N : ℝ)) * (P.p 0 * Real.log (k 0)) +
        ((T : ℝ) / (N : ℝ)) * ∑ j : Fin 5, P.p j.succ * Real.log (k j.succ) ≤
      W_six P - ((B : ℝ) / (N : ℝ)) * binEnt (P.p 0) -
        ((T : ℝ) / (N : ℝ)) * (P.ent - binEnt (P.p 0)) := by
  intro k
  unfold segmentInt at hchk
  by_cases hbad : d = 0 ∨ i ≥ d ∨ a = 0 ∨ b = 0 ∨ c = 0 ∨ e = 0 ∨ f = 0 ∨
      w0 = 0 ∨ w1 = 0 ∨ w2 = 0 ∨ w3 = 0 ∨ w4 = 0 ∨ w5 = 0 ∨ N = 0
  · simp [hbad] at hchk
  simp only [hbad, ↓reduceIte] at hchk
  push Not at hbad
  rcases hbad with ⟨hd0, hid, ha0, hb0, hc0, he0, hf0, hw0, hw1, hw2, hw3, hw4, hw5, hN0⟩
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
  have ha_pos : 0 < a := Nat.pos_of_ne_zero ha0
  have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0
  have hc_pos : 0 < c := Nat.pos_of_ne_zero hc0
  have he_pos : 0 < e := Nat.pos_of_ne_zero he0
  have hf_pos : 0 < f := Nat.pos_of_ne_zero hf0
  have hw0_pos : 0 < w0 := Nat.pos_of_ne_zero hw0
  have hw1_pos : 0 < w1 := Nat.pos_of_ne_zero hw1
  have hw2_pos : 0 < w2 := Nat.pos_of_ne_zero hw2
  have hw3_pos : 0 < w3 := Nat.pos_of_ne_zero hw3
  have hw4_pos : 0 < w4 := Nat.pos_of_ne_zero hw4
  have hw5_pos : 0 < w5 := Nat.pos_of_ne_zero hw5
  have hN_pos : 0 < N := Nat.pos_of_ne_zero hN0
  have hD2_pos : (0 : ℝ) < (D2 : ℝ) := by norm_num [D2, DEN]
  have hU_pos : (0 : ℝ) < (UNIT : ℝ) := by norm_num [UNIT]
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  set rN : ℕ := 2 * i + 1
  set sN : ℕ := 2 * d - rN
  set den : ℕ := a + b + c + e + f
  set zN : ℕ := rN * den
  set nN : ℕ := 2 * d * den
  set A : ℕ := zN + sN * a
  set C : ℕ := zN + sN * b
  set E : ℕ := zN + sN * c
  set G : ℕ := zN + sN * e
  set H : ℕ := nN - A
  set J : ℕ := nN - C
  set K : ℕ := nN - E
  set L : ℕ := nN - G
  set D : ℕ := nN * nN * nN * nN
  have hrN_pos : 0 < rN := by omega
  have hsN_pos : 0 < sN := by omega
  have hden_pos : 0 < den := by omega
  have hnN_pos : 0 < nN := by positivity
  have hA_lt : A < nN := by
    have : rN + sN = 2 * d := by omega
    have ha_lt : a < den := by omega
    have h1 : nN = rN * den + sN * den := by simp only [nN]; rw [← this, Nat.add_mul]
    have h2 : sN * a < sN * den := Nat.mul_lt_mul_of_pos_left ha_lt hsN_pos
    omega
  have hC_lt : C < nN := by
    have : rN + sN = 2 * d := by omega
    have h1 : nN = rN * den + sN * den := by simp only [nN]; rw [← this, Nat.add_mul]
    have h2 : sN * b < sN * den := Nat.mul_lt_mul_of_pos_left (by omega) hsN_pos
    omega
  have hE_lt : E < nN := by
    have : rN + sN = 2 * d := by omega
    have h1 : nN = rN * den + sN * den := by simp only [nN]; rw [← this, Nat.add_mul]
    have h2 : sN * c < sN * den := Nat.mul_lt_mul_of_pos_left (by omega) hsN_pos
    omega
  have hG_lt : G < nN := by
    have : rN + sN = 2 * d := by omega
    have h1 : nN = rN * den + sN * den := by simp only [nN]; rw [← this, Nat.add_mul]
    have h2 : sN * e < sN * den := Nat.mul_lt_mul_of_pos_left (by omega) hsN_pos
    omega
  have hA_pos : 0 < A := by positivity
  have hC_pos : 0 < C := by positivity
  have hE_pos : 0 < E := by positivity
  have hG_pos : 0 < G := by positivity
  have hH_pos : 0 < H := by omega
  have hJ_pos : 0 < J := by omega
  have hK_pos : 0 < K := by omega
  have hL_pos : 0 < L := by omega
  have hD_pos : 0 < D := by positivity
  -- Define real reference `(r, R)`!
  let r : ℝ := (rN : ℝ) / ((2 * d : ℕ) : ℝ)
  let R : Fin 5 → ℝ := ![(a : ℝ) / (den : ℝ), (b : ℝ) / (den : ℝ), (c : ℝ) / (den : ℝ),
    (e : ℝ) / (den : ℝ), (f : ℝ) / (den : ℝ)]
  have hr0 : 0 < r := div_pos (Nat.cast_pos.mpr hrN_pos) (by positivity)
  have h1mr : 1 - r = (sN : ℝ) / ((2 * d : ℕ) : ℝ) := by
    dsimp only [r, sN]; rw [Nat.cast_sub (by omega : rN ≤ 2 * d), sub_div, div_self (by positivity)]
  have hr1 : r < 1 := by linarith [div_pos (Nat.cast_pos.mpr hsN_pos) (by positivity : (0 : ℝ) < ((2 * d : ℕ) : ℝ))]
  have hR0 : ∀ j : Fin 5, 0 < R j := fun j => by
    fin_cases j <;> exact div_pos (Nat.cast_pos.mpr (by assumption)) (Nat.cast_pos.mpr hden_pos)
  have hRsum : ∑ j : Fin 5, R j = 1 := by
    simp only [Fin.sum_univ_five, R, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [← add_div, ← add_div, ← add_div, ← add_div]
    have hcast : (a : ℝ) + b + c + e + f = (den : ℝ) := by simp only [den]; push_cast; ring
    rw [hcast, div_self (Nat.cast_pos.mpr hden_pos).ne']
  -- Relate `geomPred` factors to `A, C, E, G, H, J, K, L, nN`!
  let rVec : Fin 4 → ℝ := fun m => r + (1 - r) * R m.castSucc
  have hrVec_eq :
      rVec 0 = (A : ℝ) / (nN : ℝ) ∧ rVec 1 = (C : ℝ) / (nN : ℝ) ∧
      rVec 2 = (E : ℝ) / (nN : ℝ) ∧ rVec 3 = (G : ℝ) / (nN : ℝ) := by
    have hdenR : (den : ℝ) ≠ 0 := (Nat.cast_pos.mpr hden_pos).ne'
    have h2dR : ((2 * d : ℕ) : ℝ) ≠ 0 := by positivity
    refine ⟨?_, ?_, ?_, ?_⟩
    · change r + (1 - r) * ((a : ℝ) / (den : ℝ)) = (A : ℝ) / (nN : ℝ)
      rw [h1mr]; dsimp only [r, A, zN, nN]; push_cast; field_simp [hdenR, h2dR]
    · change r + (1 - r) * ((b : ℝ) / (den : ℝ)) = (C : ℝ) / (nN : ℝ)
      rw [h1mr]; dsimp only [r, C, zN, nN]; push_cast; field_simp [hdenR, h2dR]
    · change r + (1 - r) * ((c : ℝ) / (den : ℝ)) = (E : ℝ) / (nN : ℝ)
      rw [h1mr]; dsimp only [r, E, zN, nN]; push_cast; field_simp [hdenR, h2dR]
    · change r + (1 - r) * ((e : ℝ) / (den : ℝ)) = (G : ℝ) / (nN : ℝ)
      rw [h1mr]; dsimp only [r, G, zN, nN]; push_cast; field_simp [hdenR, h2dR]
  have h1mrVec_eq :
      1 - rVec 0 = (H : ℝ) / (nN : ℝ) ∧ 1 - rVec 1 = (J : ℝ) / (nN : ℝ) ∧
      1 - rVec 2 = (K : ℝ) / (nN : ℝ) ∧ 1 - rVec 3 = (L : ℝ) / (nN : ℝ) := by
    have hnR : (nN : ℝ) ≠ 0 := (Nat.cast_pos.mpr hnN_pos).ne'
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hrVec_eq.1]; dsimp only [H]; rw [Nat.cast_sub hA_lt.le, sub_div, div_self hnR]
    · rw [hrVec_eq.2.1]; dsimp only [J]; rw [Nat.cast_sub hC_lt.le, sub_div, div_self hnR]
    · rw [hrVec_eq.2.2.1]; dsimp only [K]; rw [Nat.cast_sub hE_lt.le, sub_div, div_self hnR]
    · rw [hrVec_eq.2.2.2]; dsimp only [L]; rw [Nat.cast_sub hG_lt.le, sub_div, div_self hnR]
  have hlog_g : ∀ (cIdx : Fin 6) (P4 : ℕ), 0 < P4 →
      (∏ m : Fin 4, predFactor rVec m cIdx) = (P4 : ℝ) / (D : ℝ) →
      ((N / 4 : ℕ) : ℝ) * ((quicklogLoWith logTab4096 D P4 : ℝ) / (UNIT : ℝ)) / (N : ℝ) ≤
        -Real.log (geomPred rVec cIdx) := by
    intro cIdx P4 hP4 hprod
    have hql : ((quicklogLoWith logTab4096 D P4 : ℝ) / (UNIT : ℝ)) ≤ Real.log ((D : ℝ) / (P4 : ℝ)) :=
      quicklogLo_le_log hD_pos hP4
    have hDR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
    have hP4R : (0 : ℝ) < (P4 : ℝ) := Nat.cast_pos.mpr hP4
    have hN4R : ((N / 4 : ℕ) : ℝ) / (N : ℝ) = 1 / 4 := by
      have hcast : 4 * ((N / 4 : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast hN4
      field_simp [hNR.ne']; linarith
    have hlg : -Real.log (geomPred rVec cIdx) = (1 / 4 : ℝ) * Real.log ((D : ℝ) / (P4 : ℝ)) := by
      unfold geomPred
      rw [hprod, Real.log_rpow (div_pos hP4R hDR), Real.log_div hP4R.ne' hDR.ne', Real.log_div hDR.ne' hP4R.ne']
      ring
    rw [hlg]
    calc ((N / 4 : ℕ) : ℝ) * ((quicklogLoWith logTab4096 D P4 : ℝ) / (UNIT : ℝ)) / (N : ℝ)
        = (((N / 4 : ℕ) : ℝ) / (N : ℝ)) * ((quicklogLoWith logTab4096 D P4 : ℝ) / (UNIT : ℝ)) := by ring
      _ = (1 / 4 : ℝ) * ((quicklogLoWith logTab4096 D P4 : ℝ) / (UNIT : ℝ)) := by rw [hN4R]
      _ ≤ (1 / 4 : ℝ) * Real.log ((D : ℝ) / (P4 : ℝ)) := mul_le_mul_of_nonneg_left hql (by norm_num)
  have hprod_cells :
      (∏ m : Fin 4, predFactor rVec m 0) = ((A * C * E * G : ℕ) : ℝ) / (D : ℝ) ∧
      (∏ m : Fin 4, predFactor rVec m 1) = ((A * J * K * L : ℕ) : ℝ) / (D : ℝ) ∧
      (∏ m : Fin 4, predFactor rVec m 2) = ((H * C * K * L : ℕ) : ℝ) / (D : ℝ) ∧
      (∏ m : Fin 4, predFactor rVec m 3) = ((H * J * E * L : ℕ) : ℝ) / (D : ℝ) ∧
      (∏ m : Fin 4, predFactor rVec m 4) = ((H * J * K * G : ℕ) : ℝ) / (D : ℝ) ∧
      (∏ m : Fin 4, predFactor rVec m 5) = ((H * J * K * L : ℕ) : ℝ) / (D : ℝ) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Fin.prod_univ_four, predFactor, cellBit]; norm_num
      rw [hrVec_eq.1, hrVec_eq.2.1, hrVec_eq.2.2.1, hrVec_eq.2.2.2]; dsimp only [D]; push_cast; ring
    · simp only [Fin.prod_univ_four, predFactor, cellBit]; norm_num
      rw [hrVec_eq.1, h1mrVec_eq.2.1, h1mrVec_eq.2.2.1, h1mrVec_eq.2.2.2]; dsimp only [D]; push_cast; ring
    · simp only [Fin.prod_univ_four, predFactor, cellBit]; norm_num
      rw [h1mrVec_eq.1, hrVec_eq.2.1, h1mrVec_eq.2.2.1, h1mrVec_eq.2.2.2]; dsimp only [D]; push_cast; ring
    · simp only [Fin.prod_univ_four, predFactor, cellBit]; norm_num
      rw [h1mrVec_eq.1, h1mrVec_eq.2.1, hrVec_eq.2.2.1, h1mrVec_eq.2.2.2]; dsimp only [D]; push_cast; ring
    · simp only [Fin.prod_univ_four, predFactor, cellBit]; norm_num
      rw [h1mrVec_eq.1, h1mrVec_eq.2.1, h1mrVec_eq.2.2.1, hrVec_eq.2.2.2]; dsimp only [D]; push_cast; ring
    · simp only [Fin.prod_univ_four, predFactor, cellBit]; norm_num
      rw [h1mrVec_eq.1, h1mrVec_eq.2.1, h1mrVec_eq.2.2.1, h1mrVec_eq.2.2.2]; dsimp only [D]; push_cast; ring
  -- Define `yI, t0I..t4I, tI` matching `segmentInt` and bound `Y := yI / (N * UNIT)`, `T_real := tI / (N * UNIT)`!
  set N4 : ℤ := ((N / 4 : ℕ) : ℤ)
  set yI : ℤ := (B : ℤ) * quicklogLoWith logTab4096 (rN * D2) (2 * d * w0) + N4 * quicklogLoWith logTab4096 D (A * C * E * G)
  set t0I : ℤ := (T : ℤ) * quicklogLoWith logTab4096 (a * D2) (den * w1) + N4 * quicklogLoWith logTab4096 D (A * J * K * L)
  set t1I : ℤ := (T : ℤ) * quicklogLoWith logTab4096 (b * D2) (den * w2) + N4 * quicklogLoWith logTab4096 D (H * C * K * L)
  set t2I : ℤ := (T : ℤ) * quicklogLoWith logTab4096 (c * D2) (den * w3) + N4 * quicklogLoWith logTab4096 D (H * J * E * L)
  set t3I : ℤ := (T : ℤ) * quicklogLoWith logTab4096 (e * D2) (den * w4) + N4 * quicklogLoWith logTab4096 D (H * J * K * G)
  set t4I : ℤ := (T : ℤ) * quicklogLoWith logTab4096 (f * D2) (den * w5) + N4 * quicklogLoWith logTab4096 D (H * J * K * L)
  set tI : ℤ := (B : ℤ) * quicklogLoWith logTab4096 sN (2 * d) + min t0I (min t1I (min t2I (min t3I t4I)))
  let Y : ℝ := (yI : ℝ) / ((N : ℝ) * (UNIT : ℝ))
  let Tval : ℝ := (tI : ℝ) / ((N : ℝ) * (UNIT : ℝ))
  have hD2_nat : 0 < D2 := by decide
  have hY_le : Y ≤ ((B : ℝ) / (N : ℝ)) * Real.log (r / k 0) - Real.log (geomPred rVec 0) := by
    have h1 : (quicklogLoWith logTab4096 (rN * D2) (2 * d * w0) : ℝ) / (UNIT : ℝ) ≤
        Real.log (((rN * D2 : ℕ) : ℝ) / ((2 * d * w0 : ℕ) : ℝ)) :=
      quicklogLo_le_log (Nat.mul_pos hrN_pos hD2_nat) (by positivity : 0 < 2 * d * w0)
    have hrat : ((rN * D2 : ℕ) : ℝ) / ((2 * d * w0 : ℕ) : ℝ) = r / k 0 := by
      dsimp only [r, k]; simp only [Matrix.cons_val_zero]; push_cast
      field_simp [hD2_pos.ne', (Nat.cast_pos.mpr hw0_pos).ne', hdR.ne']
    rw [hrat] at h1
    have h2 := hlog_g 0 (A * C * E * G) (by positivity) hprod_cells.1
    have hY_split : Y = ((B : ℝ) / (N : ℝ)) * ((quicklogLoWith logTab4096 (rN * D2) (2 * d * w0) : ℝ) / (UNIT : ℝ)) +
        ((N / 4 : ℕ) : ℝ) * ((quicklogLoWith logTab4096 D (A * C * E * G) : ℝ) / (UNIT : ℝ)) / (N : ℝ) := by
      dsimp only [Y, yI, N4]; simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
      field_simp [hNR.ne', hU_pos.ne']
    rw [hY_split]
    exact add_le_add (mul_le_mul_of_nonneg_left h1 (div_nonneg (Nat.cast_nonneg B) hNR.le)) h2
  have hT_le : ∀ j : Fin 5, Tval ≤ ((B : ℝ) / (N : ℝ)) * Real.log (1 - r) +
      ((T : ℝ) / (N : ℝ)) * Real.log (R j / k j.succ) - Real.log (geomPred rVec j.succ) := by
    have hBs : (quicklogLoWith logTab4096 sN (2 * d) : ℝ) / (UNIT : ℝ) ≤ Real.log ((sN : ℝ) / ((2 * d : ℕ) : ℝ)) :=
      quicklogLo_le_log hsN_pos (by positivity : 0 < 2 * d)
    have hBs_rat : (sN : ℝ) / ((2 * d : ℕ) : ℝ) = 1 - r := h1mr.symm
    rw [hBs_rat] at hBs
    have hterm_t : ∀ (j : Fin 5) (xj wj P4 : ℕ) (hxj : 0 < xj) (hwj : 0 < wj) (hP4 : 0 < P4),
        R j = (xj : ℝ) / (den : ℝ) → k j.succ = (wj : ℝ) / (D2 : ℝ) →
        (∏ m : Fin 4, predFactor rVec m j.succ) = (P4 : ℝ) / (D : ℝ) →
        (((T : ℤ) * quicklogLoWith logTab4096 (xj * D2) (den * wj) + N4 * quicklogLoWith logTab4096 D P4 : ℤ) : ℝ) /
          ((N : ℝ) * (UNIT : ℝ)) ≤
        ((T : ℝ) / (N : ℝ)) * Real.log (R j / k j.succ) - Real.log (geomPred rVec j.succ) := by
      intro j xj wj P4 hxj hwj hP4 hRj hkj hpr
      have h1 : (quicklogLoWith logTab4096 (xj * D2) (den * wj) : ℝ) / (UNIT : ℝ) ≤
          Real.log (((xj * D2 : ℕ) : ℝ) / ((den * wj : ℕ) : ℝ)) :=
        quicklogLo_le_log (Nat.mul_pos hxj hD2_nat) (by positivity : 0 < den * wj)
      have hrat : ((xj * D2 : ℕ) : ℝ) / ((den * wj : ℕ) : ℝ) = R j / k j.succ := by
        rw [hRj, hkj]; push_cast; field_simp [hD2_pos.ne', (Nat.cast_pos.mpr hwj).ne', (Nat.cast_pos.mpr hden_pos).ne']
      rw [hrat] at h1
      have h2 := hlog_g j.succ P4 hP4 hpr
      have hsp : (((T : ℤ) * quicklogLoWith logTab4096 (xj * D2) (den * wj) + N4 * quicklogLoWith logTab4096 D P4 : ℤ) : ℝ) /
            ((N : ℝ) * (UNIT : ℝ)) =
          ((T : ℝ) / (N : ℝ)) * ((quicklogLoWith logTab4096 (xj * D2) (den * wj) : ℝ) / (UNIT : ℝ)) +
          ((N / 4 : ℕ) : ℝ) * ((quicklogLoWith logTab4096 D P4 : ℝ) / (UNIT : ℝ)) / (N : ℝ) := by
        dsimp only [N4]; simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
        field_simp [hNR.ne', hU_pos.ne']
      rw [hsp]
      exact add_le_add (mul_le_mul_of_nonneg_left h1 (div_nonneg (Nat.cast_nonneg T) hNR.le)) h2
    intro j
    have hT_split : ∀ tJ : ℤ, min t0I (min t1I (min t2I (min t3I t4I))) ≤ tJ →
        Tval ≤ ((B : ℝ) / (N : ℝ)) * Real.log (1 - r) + (tJ : ℝ) / ((N : ℝ) * (UNIT : ℝ)) := by
      intro tJ hmin
      have hle_int : (tI : ℝ) ≤ (B : ℝ) * (quicklogLoWith logTab4096 sN (2 * d) : ℝ) + (tJ : ℝ) := by
        have h1 : tI ≤ (B : ℤ) * quicklogLoWith logTab4096 sN (2 * d) + tJ := by dsimp only [tI]; linarith
        exact_mod_cast h1
      have hdiv := div_le_div_of_nonneg_right hle_int (mul_pos hNR hU_pos).le
      have hR_sp : ((B : ℝ) * (quicklogLoWith logTab4096 sN (2 * d) : ℝ) + (tJ : ℝ)) / ((N : ℝ) * (UNIT : ℝ)) =
          ((B : ℝ) / (N : ℝ)) * ((quicklogLoWith logTab4096 sN (2 * d) : ℝ) / (UNIT : ℝ)) +
          (tJ : ℝ) / ((N : ℝ) * (UNIT : ℝ)) := by field_simp [hNR.ne', hU_pos.ne']
      have hB_le := mul_le_mul_of_nonneg_left hBs (div_nonneg (Nat.cast_nonneg B) hNR.le)
      dsimp only [Tval]; linarith
    match j with
    | ⟨0, hlt⟩ =>
      have hj : (⟨0, hlt⟩ : Fin 5) = 0 := rfl
      rw [hj]
      refine (hT_split t0I (min_le_left _ _)).trans ?_
      have h := hterm_t 0 a w1 (A * J * K * L) ha_pos hw1_pos (by positivity) rfl rfl hprod_cells.2.1
      simpa only [add_sub_assoc, t0I] using add_le_add (le_refl (((B : ℝ) / (N : ℝ)) * Real.log (1 - r))) h
    | ⟨1, hlt⟩ =>
      have hj : (⟨1, hlt⟩ : Fin 5) = 1 := rfl
      rw [hj]
      refine (hT_split t1I ((min_le_right _ _).trans (min_le_left _ _))).trans ?_
      have h := hterm_t 1 b w2 (H * C * K * L) hb_pos hw2_pos (by positivity) rfl rfl hprod_cells.2.2.1
      simpa only [add_sub_assoc, t1I] using add_le_add (le_refl (((B : ℝ) / (N : ℝ)) * Real.log (1 - r))) h
    | ⟨2, hlt⟩ =>
      have hj : (⟨2, hlt⟩ : Fin 5) = 2 := rfl
      rw [hj]
      refine (hT_split t2I ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))).trans ?_
      have h := hterm_t 2 c w3 (H * J * E * L) hc_pos hw3_pos (by positivity) rfl rfl hprod_cells.2.2.2.1
      simpa only [add_sub_assoc, t2I] using add_le_add (le_refl (((B : ℝ) / (N : ℝ)) * Real.log (1 - r))) h
    | ⟨3, hlt⟩ =>
      have hj : (⟨3, hlt⟩ : Fin 5) = 3 := rfl
      rw [hj]
      refine (hT_split t3I ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))).trans ?_
      have h := hterm_t 3 e w4 (H * J * K * G) he_pos hw4_pos (by positivity) rfl rfl hprod_cells.2.2.2.2.1
      simpa only [add_sub_assoc, t3I] using add_le_add (le_refl (((B : ℝ) / (N : ℝ)) * Real.log (1 - r))) h
    | ⟨4, hlt⟩ =>
      have hj : (⟨4, hlt⟩ : Fin 5) = 4 := rfl
      rw [hj]
      refine (hT_split t4I ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))).trans ?_
      have h := hterm_t 4 f w5 (H * J * K * L) hf_pos hw5_pos (by positivity) rfl rfl hprod_cells.2.2.2.2.2
      simpa only [add_sub_assoc, t4I] using add_le_add (le_refl (((B : ℝ) / (N : ℝ)) * Real.log (1 - r))) h
  -- Convert the two checked integer endpoint inequalities to `hEndA` and `hEndB`!
  rcases of_decide_eq_true hchk with ⟨hend1, hend2⟩
  have hbp := binaryPenaltyFast_sound hd_pos hid
  have h1mB : 1 - (B : ℝ) / (N : ℝ) = ((N - B : ℕ) : ℝ) / (N : ℝ) := by
    rw [Nat.cast_sub hB_hi, sub_div, div_self hNR.ne']
  have hEndA : 0 ≤ ((i : ℝ) / (d : ℝ)) * Y + (1 - (i : ℝ) / (d : ℝ)) * Tval -
      (1 - (B : ℝ) / (N : ℝ)) * klBin ((i : ℝ) / (d : ℝ)) r := by
    have h1 : (((N - B : ℕ) : ℝ) * ((binaryPenaltyFast logTab4096 i d).1 : ℝ)) ≤
        (i : ℝ) * (yI : ℝ) + ((d - i : ℕ) : ℝ) * (tI : ℝ) := by exact_mod_cast hend1
    have hdiv := div_le_div_of_nonneg_right h1 (mul_pos (mul_pos hdR hNR) hU_pos).le
    have hL : (((N - B : ℕ) : ℝ) * ((binaryPenaltyFast logTab4096 i d).1 : ℝ)) / ((d : ℝ) * (N : ℝ) * (UNIT : ℝ)) =
        (((N - B : ℕ) : ℝ) / (N : ℝ)) * (((binaryPenaltyFast logTab4096 i d).1 : ℝ) / (UNIT : ℝ) / (d : ℝ)) := by
      field_simp [hdR.ne', hNR.ne', hU_pos.ne']
    have hR : ((i : ℝ) * (yI : ℝ) + ((d - i : ℕ) : ℝ) * (tI : ℝ)) / ((d : ℝ) * (N : ℝ) * (UNIT : ℝ)) =
        ((i : ℝ) / (d : ℝ)) * Y + (1 - (i : ℝ) / (d : ℝ)) * Tval := by
      rw [Nat.cast_sub hid.le]; dsimp only [Y, Tval]; field_simp [hdR.ne', hNR.ne', hU_pos.ne']
    have hkl_le : klBin ((i : ℝ) / (d : ℝ)) r ≤ ((binaryPenaltyFast logTab4096 i d).1 : ℝ) / (UNIT : ℝ) / (d : ℝ) :=
      (le_div_iff₀ hdR).mpr (by rw [mul_comm]; exact hbp.1)
    have hmul := mul_le_mul_of_nonneg_left hkl_le (div_nonneg (Nat.cast_nonneg (N - B)) hNR.le)
    rw [h1mB]; linarith
  have hEndB : 0 ≤ (((i + 1 : ℕ) : ℝ) / (d : ℝ)) * Y + (1 - ((i + 1 : ℕ) : ℝ) / (d : ℝ)) * Tval -
      (1 - (B : ℝ) / (N : ℝ)) * klBin (((i + 1 : ℕ) : ℝ) / (d : ℝ)) r := by
    have h1 : (((N - B : ℕ) : ℝ) * ((binaryPenaltyFast logTab4096 i d).2 : ℝ)) ≤
        ((i + 1 : ℕ) : ℝ) * (yI : ℝ) + ((d - i - 1 : ℕ) : ℝ) * (tI : ℝ) := by exact_mod_cast hend2
    have hdiv := div_le_div_of_nonneg_right h1 (mul_pos (mul_pos hdR hNR) hU_pos).le
    have hL : (((N - B : ℕ) : ℝ) * ((binaryPenaltyFast logTab4096 i d).2 : ℝ)) / ((d : ℝ) * (N : ℝ) * (UNIT : ℝ)) =
        (((N - B : ℕ) : ℝ) / (N : ℝ)) * (((binaryPenaltyFast logTab4096 i d).2 : ℝ) / (UNIT : ℝ) / (d : ℝ)) := by
      field_simp [hdR.ne', hNR.ne', hU_pos.ne']
    have hR : (((i + 1 : ℕ) : ℝ) * (yI : ℝ) + ((d - i - 1 : ℕ) : ℝ) * (tI : ℝ)) / ((d : ℝ) * (N : ℝ) * (UNIT : ℝ)) =
        (((i + 1 : ℕ) : ℝ) / (d : ℝ)) * Y + (1 - ((i + 1 : ℕ) : ℝ) / (d : ℝ)) * Tval := by
      have hsub : d - i - 1 = d - (i + 1) := by omega
      rw [hsub, Nat.cast_sub hid]; dsimp only [Y, Tval]; field_simp [hdR.ne', hNR.ne', hU_pos.ne']
    have hkl_le : klBin (((i + 1 : ℕ) : ℝ) / (d : ℝ)) r ≤ ((binaryPenaltyFast logTab4096 i d).2 : ℝ) / (UNIT : ℝ) / (d : ℝ) :=
      (le_div_iff₀ hdR).mpr (by rw [mul_comm]; exact hbp.2)
    have hmul := mul_le_mul_of_nonneg_left hkl_le (div_nonneg (Nat.cast_nonneg (N - B)) hNR.le)
    rw [h1mB]; linarith
  refine segment_real_sound (β := (T : ℝ) / (N : ℝ)) (B := (B : ℝ) / (N : ℝ)) (k := k)
    (a := (i : ℝ) / (d : ℝ)) (b := ((i + 1 : ℕ) : ℝ) / (d : ℝ)) (r := r) (R := R)
    ?_ ?_ ?_ ?_ ?_ ?_ hr0 hr1 hR0 hRsum hY_le hT_le hEndA hEndB
  · rw [le_div_iff₀ hNR]; have : (N : ℝ) ≤ 2 * (T : ℝ) := by exact_mod_cast hT_lo
    linarith
  · exact (div_le_one hNR).mpr (Nat.cast_le.mpr hB_hi)
  · intro cIdx; fin_cases cIdx <;> exact div_pos (Nat.cast_pos.mpr (by assumption)) hD2_pos
  · positivity
  · exact div_le_div_of_nonneg_right (by push_cast; linarith) hdR.le
  · exact (div_le_one hdR).mpr (by exact_mod_cast hid)

/-- **Soundness of `check6Try`** by induction on `rem` — completely independent of `step`! -/
theorem check6Try_sound {σ : Type} {i d w0 w1 w2 w3 w4 w5 B T N : ℕ}
    {step : σ → Option ((ℕ × ℕ × ℕ × ℕ × ℕ) × σ)}
    (hN4 : 4 * (N / 4) = N) (hT_lo : N ≤ 2 * T) (hB_hi : B ≤ N) :
    ∀ (rem : ℕ) (st : σ),
      check6Try logTab4096 i d w0 w1 w2 w3 w4 w5 B T N step rem st = true →
      let k : Fin 6 → ℝ := ![(w0 : ℝ) / (D2 : ℝ), (w1 : ℝ) / (D2 : ℝ), (w2 : ℝ) / (D2 : ℝ),
        (w3 : ℝ) / (D2 : ℝ), (w4 : ℝ) / (D2 : ℝ), (w5 : ℝ) / (D2 : ℝ)]
      ∀ P : FinDist (Fin 6), (i : ℝ) / (d : ℝ) ≤ P.p 0 → P.p 0 ≤ ((i + 1 : ℕ) : ℝ) / (d : ℝ) →
        ((B : ℝ) / (N : ℝ)) * (P.p 0 * Real.log (k 0)) +
          ((T : ℝ) / (N : ℝ)) * ∑ j : Fin 5, P.p j.succ * Real.log (k j.succ) ≤
        W_six P - ((B : ℝ) / (N : ℝ)) * binEnt (P.p 0) -
          ((T : ℝ) / (N : ℝ)) * (P.ent - binEnt (P.p 0))
  | 0, _, h => by simp [check6Try] at h
  | rem + 1, st, h => by
    unfold check6Try at h
    match hs : step st with
    | none => rw [hs] at h; simp at h
    | some ((a, b, c, e, f), st') =>
      rw [hs] at h; dsimp only at h
      split_ifs at h with hseg
      · exact segmentInt_sound hN4 hT_lo hB_hi hseg
      · exact check6Try_sound hN4 hT_lo hB_hi rem st' h

/-- **Soundness of `check6Tree`** by structural induction on `fuel` — completely independent of `init, step`! -/
theorem check6Tree_sound {σ : Type} {w0 w1 w2 w3 w4 w5 B T N : ℕ}
    {init : ℕ → ℕ → σ}
    {step : ℕ → ℕ → σ → Option ((ℕ × ℕ × ℕ × ℕ × ℕ) × σ)}
    (hN4 : 4 * (N / 4) = N) (hT_lo : N ≤ 2 * T) (hB_hi : B ≤ N) :
    ∀ (fuel i d : ℕ), 0 < d →
      check6Tree logTab4096 w0 w1 w2 w3 w4 w5 B T N init step fuel i d = true →
      let k : Fin 6 → ℝ := ![(w0 : ℝ) / (D2 : ℝ), (w1 : ℝ) / (D2 : ℝ), (w2 : ℝ) / (D2 : ℝ),
        (w3 : ℝ) / (D2 : ℝ), (w4 : ℝ) / (D2 : ℝ), (w5 : ℝ) / (D2 : ℝ)]
      ∀ P : FinDist (Fin 6), (i : ℝ) / (d : ℝ) ≤ P.p 0 → P.p 0 ≤ ((i + 1 : ℕ) : ℝ) / (d : ℝ) →
        ((B : ℝ) / (N : ℝ)) * (P.p 0 * Real.log (k 0)) +
          ((T : ℝ) / (N : ℝ)) * ∑ j : Fin 5, P.p j.succ * Real.log (k j.succ) ≤
        W_six P - ((B : ℝ) / (N : ℝ)) * binEnt (P.p 0) -
          ((T : ℝ) / (N : ℝ)) * (P.ent - binEnt (P.p 0))
  | 0, _, _, _, h => by simp [check6Tree] at h
  | fuel + 1, i, d, hd, h => by
    intro k P hlo hhi
    unfold check6Tree at h
    split_ifs at h with htry
    · exact check6Try_sound hN4 hT_lo hB_hi 5 (init i d) htry P hlo hhi
    · rcases Bool.and_eq_true_iff.mp h with ⟨hL, hR⟩
      have hd2 : 0 < 2 * d := by omega
      have hmid_L : ((2 * i : ℕ) : ℝ) / ((2 * d : ℕ) : ℝ) = (i : ℝ) / (d : ℝ) := by push_cast; ring
      have hmid_R : (((2 * i + 1 + 1 : ℕ) : ℝ)) / ((2 * d : ℕ) : ℝ) = ((i + 1 : ℕ) : ℝ) / (d : ℝ) := by
        push_cast; ring
      by_cases hmid : P.p 0 ≤ ((2 * i + 1 : ℕ) : ℝ) / ((2 * d : ℕ) : ℝ)
      · exact check6Tree_sound hN4 hT_lo hB_hi fuel (2 * i) (2 * d) hd2 hL P (by linarith) hmid
      · exact check6Tree_sound hN4 hT_lo hB_hi fuel (2 * i + 1) (2 * d) hd2 hR P (le_of_not_ge hmid) (by linarith)

/-- Top-level `check6` acceptance (shortcut OR dyadic cover) implies `TwoExpTable (B/N) (T/N) (w / D2)`! -/
theorem check6_core_sound {σ : Type} {w0 w1 w2 w3 w4 w5 B T N fuel : ℕ}
    {init : ℕ → ℕ → σ}
    {step : ℕ → ℕ → σ → Option ((ℕ × ℕ × ℕ × ℕ × ℕ) × σ)}
    (hw : 0 < w0 ∧ 0 < w1 ∧ 0 < w2 ∧ 0 < w3 ∧ 0 < w4 ∧ 0 < w5)
    (hN4 : 4 * (N / 4) = N) (hT_lo : N ≤ 2 * T) (hB_lo : 3 * (N / 4) < B) (hB_hi : B ≤ N)
    (hchk :
      (let a := B / (B - 3 * (N / 4))
       let b := T / (B - 3 * (N / 4))
       let tt := w1 + w2 + w3 + w4 + w5
       decide (b ≤ a ∧ w0 ^ a + tt ^ b * D2 ^ (a - b) ≤ D2 ^ a)) ||
      check6Tree logTab4096 w0 w1 w2 w3 w4 w5 B T N init step fuel 0 1 = true) :
    TwoExpTable ((B : ℝ) / (N : ℝ)) ((T : ℝ) / (N : ℝ))
      ![(w0 : ℝ) / (D2 : ℝ), (w1 : ℝ) / (D2 : ℝ), (w2 : ℝ) / (D2 : ℝ),
        (w3 : ℝ) / (D2 : ℝ), (w4 : ℝ) / (D2 : ℝ), (w5 : ℝ) / (D2 : ℝ)] := by
  have hN_pos : 0 < N := by omega
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hD2_pos : (0 : ℝ) < (D2 : ℝ) := by norm_num [D2, DEN]
  rcases Bool.or_eq_true_iff.mp hchk with hshort | htree
  · rcases of_decide_eq_true hshort with ⟨hba, hpowN⟩
    set denom : ℕ := B - 3 * (N / 4)
    have hdenom_pos : 0 < denom := by omega
    have hB34 : (3 / 4 : ℝ) < (B : ℝ) / (N : ℝ) := by
      rw [div_lt_div_iff₀ (by norm_num) hNR]
      have : 3 * N < B * 4 := by omega
      exact_mod_cast this
    have hβ_pos : (0 : ℝ) < (T : ℝ) / (N : ℝ) := div_pos (by exact_mod_cast (by omega : 0 < T)) hNR
    have hsub_eq : (B : ℝ) / (N : ℝ) - 3 / 4 = (denom : ℝ) / (N : ℝ) := by
      have h3N : 4 * (3 * (N / 4)) = 3 * N := by omega
      have hcast : ((3 * (N / 4) : ℕ) : ℝ) = (3 / 4 : ℝ) * (N : ℝ) := by
        have : 4 * ((3 * (N / 4) : ℕ) : ℝ) = 3 * (N : ℝ) := by exact_mod_cast h3N
        linarith
      dsimp only [denom]
      rw [Nat.cast_sub hB_lo.le, hcast]; field_simp [hNR.ne']
    have ha_le : ((B / denom : ℕ) : ℝ) ≤ ((B : ℝ) / (N : ℝ)) / ((B : ℝ) / (N : ℝ) - 3 / 4) := by
      rw [hsub_eq, div_div_div_cancel_right₀ hNR.ne', le_div_iff₀ (Nat.cast_pos.mpr hdenom_pos)]
      exact_mod_cast Nat.div_mul_le_self B denom
    have hb_le : ((T / denom : ℕ) : ℝ) ≤ ((T : ℝ) / (N : ℝ)) / ((B : ℝ) / (N : ℝ) - 3 / 4) := by
      rw [hsub_eq, div_div_div_cancel_right₀ hNR.ne', le_div_iff₀ (Nat.cast_pos.mpr hdenom_pos)]
      exact_mod_cast Nat.div_mul_le_self T denom
    have hpowR : ((w0 : ℝ) / (D2 : ℝ)) ^ (B / denom) +
        (∑ j : Fin 5, (![(w0 : ℝ) / (D2 : ℝ), (w1 : ℝ) / (D2 : ℝ), (w2 : ℝ) / (D2 : ℝ),
          (w3 : ℝ) / (D2 : ℝ), (w4 : ℝ) / (D2 : ℝ), (w5 : ℝ) / (D2 : ℝ)] j.succ)) ^ (T / denom) ≤ 1 := by
      set a := B / denom
      set b := T / denom
      set tt := w1 + w2 + w3 + w4 + w5
      have hsum_tt : (∑ j : Fin 5, (![(w0 : ℝ) / (D2 : ℝ), (w1 : ℝ) / (D2 : ℝ), (w2 : ℝ) / (D2 : ℝ),
          (w3 : ℝ) / (D2 : ℝ), (w4 : ℝ) / (D2 : ℝ), (w5 : ℝ) / (D2 : ℝ)] j.succ)) = (tt : ℝ) / (D2 : ℝ) := by
        simp [Fin.sum_univ_five, tt, ← add_div]
      rw [hsum_tt]
      have hcast : (w0 : ℝ) ^ a + (tt : ℝ) ^ b * (D2 : ℝ) ^ (a - b) ≤ (D2 : ℝ) ^ a := by
        exact_mod_cast hpowN
      have hdiv := div_le_div_of_nonneg_right hcast (pow_pos hD2_pos a).le
      have hD2_split : (D2 : ℝ) ^ a = (D2 : ℝ) ^ b * (D2 : ℝ) ^ (a - b) := by
        rw [← pow_add, Nat.add_sub_of_le hba]
      rw [add_div, div_self (pow_pos hD2_pos a).ne'] at hdiv
      rw [div_pow, div_pow]
      have hterm2 : (tt : ℝ) ^ b * (D2 : ℝ) ^ (a - b) / (D2 : ℝ) ^ a = (tt : ℝ) ^ b / (D2 : ℝ) ^ b := by
        rw [hD2_split]; field_simp [(pow_pos hD2_pos b).ne', (pow_pos hD2_pos (a - b)).ne']
      linarith
    refine twoExp_shortcut_sound hB34 hβ_pos ?_ ha_le hb_le hpowR
    intro cIdx; fin_cases cIdx
    · exact div_pos (Nat.cast_pos.mpr hw.1) hD2_pos
    · exact div_pos (Nat.cast_pos.mpr hw.2.1) hD2_pos
    · exact div_pos (Nat.cast_pos.mpr hw.2.2.1) hD2_pos
    · exact div_pos (Nat.cast_pos.mpr hw.2.2.2.1) hD2_pos
    · exact div_pos (Nat.cast_pos.mpr hw.2.2.2.2.1) hD2_pos
    · exact div_pos (Nat.cast_pos.mpr hw.2.2.2.2.2) hD2_pos
  · intro P
    have h := check6Tree_sound hN4 hT_lo hB_hi fuel 0 1 zero_lt_one htree P
      (by simp [P.nonneg 0]) (by simp [P.le_one 0])
    exact h

end C6V4
