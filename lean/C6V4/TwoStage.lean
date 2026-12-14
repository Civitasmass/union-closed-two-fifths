/-
Copyright (c) 2026 Jing Qian. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import C6V4.Entropy
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Two-Stage Posterior Resampling and Coordinate Accounting (`C6V4.TwoStage`)

Formalizes §§1–2 of the two-stage posterior resampling proof (`C_6 ≥ 3556098190011/8890000000000 > 2/5`):
1. Generic common-receipt resampling `pairResamp R` for any exchangeable pair law `R` on `(Word n)^2`,
   proving `H(J*) = 2 H(R) - H(T)`, `(2)` `j_R ≤ v_R + 2(h_R - u_R)`, `(4)` `W(J) ≥ (3/4) h(z)`,
   and `L_2 ≥ (7/4) u_R`.
2. Stage-1 (`R₁ = μ × μ`) and Stage-2 (`R₂ = P`, exchangeable selected cross-pair) specialization,
   proving `(5)` `L_2 ≥ (7/4) w₁` and the master word accounting inequality `(3)`:
   `∑ i, S_site_v4 μ i ≤ (1 - α) H(U) + α H(V) + b H(Z) - (1 + b) H(X)`.
3. Single-return forecast formulas (`omitForecast`, `e_site`, `u_site`, `wR_site`, `vR_site`).
-/

@[expose] public section

open scoped BigOperators

namespace C6V4

/-- Exact v4 parameters matching `verify.py`. -/
noncomputable def s_v4 : ℝ := 599989 / 1000000
noncomputable def b_v4 : ℝ := 778 / 1000
noncomputable def alpha_v4 : ℝ := 36 / 1000
noncomputable def delta_v4 : ℝ := 2 / 10000000
noncomputable def cL_v4 : ℝ := 1 - alpha_v4 / 4

/-- Binary word of length `n`, with `false` = omitted (`0`) and `true` = present (`1`). -/
abbrev Word (n : ℕ) := Fin n → Bool

/-- Coordinatewise union (logical OR). -/
def bitOr {n : ℕ} (x y : Word n) : Word n := fun i => x i || y i

lemma bitOr_comm {n : ℕ} (x y : Word n) : bitOr x y = bitOr y x := by
  funext i; simp [bitOr, Bool.or_comm]

/-- Four-arm word tuple `(X₁, Y₁, X₂, Y₂)` representing returns `A₁ = (X₁, Y₁)` and `A₂ = (X₂, Y₂)`. -/
abbrev Quad (n : ℕ) := Word n × Word n × Word n × Word n

/-- Encode a single return's bit pair `(a, b)` into `Fin 4`:
`0 = (false, false)`, `1 = (false, true)`, `2 = (true, false)`, `3 = (true, true)`. -/
def pairState (a b : Bool) : Fin 4 :=
  match a, b with
  | false, false => 0
  | false, true  => 1
  | true,  false => 2
  | true,  true  => 3

def statePair (s : Fin 4) : Bool × Bool :=
  match s.val with
  | 0 => (false, false)
  | 1 => (false, true)
  | 2 => (true, false)
  | _ => (true, true)

def pairStateEquiv : Bool × Bool ≃ Fin 4 where
  toFun p := pairState p.1 p.2
  invFun := statePair
  left_inv := fun ⟨a, b⟩ => by cases a <;> cases b <;> rfl
  right_inv := fun s => by fin_cases s <;> rfl

lemma statePair_pairState (a b : Bool) : statePair (pairState a b) = (a, b) :=
  pairStateEquiv.left_inv (a, b)

lemma pairState_or_eq_false (a b : Bool) : (a || b) = false ↔ pairState a b = 0 := by
  cases a <;> cases b <;> decide

/-- Whether two return states `(d, f) : Fin 4 × Fin 4` share the same union receipt. -/
def isCompat (d f : Fin 4) : Bool := (d == 0) == (f == 0)

lemma isCompat_pairState (a₁ b₁ a₂ b₂ : Bool) :
    isCompat (pairState a₁ b₁) (pairState a₂ b₂) = true ↔ (a₁ || b₁) = (a₂ || b₂) := by
  cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> decide

/-- The `k`-th cross-union bit (`U₁₁, U₁₂, U₂₁, U₂₂`) from state pair `(d, f)`. -/
def crossBit (k : Fin 4) (d f : Fin 4) : Bool :=
  let p := statePair d
  let q := statePair f
  match k.val with
  | 0 => p.1 || q.1
  | 1 => p.1 || q.2
  | 2 => p.2 || q.1
  | _ => p.2 || q.2

lemma crossBit_pairState (k : Fin 4) (a₁ b₁ a₂ b₂ : Bool) :
    crossBit k (pairState a₁ b₁) (pairState a₂ b₂) =
      match k.val with
      | 0 => a₁ || a₂
      | 1 => a₁ || b₂
      | 2 => b₁ || a₂
      | _ => b₁ || b₂ := by
  fin_cases k <;> cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> rfl

/-- Mean binary entropy `W(J)` of the four cross-union outputs of a joint table `J`. -/
noncomputable def W_table (J : FinDist (Fin 4 × Fin 4)) : ℝ :=
  (1 / 4 : ℝ) * ∑ k : Fin 4, J.H (fun p => crossBit k p.1 p.2)

/-! ### Concavity of `binEnt` and Equation (4): `W(J) ≥ (3/4) h(z)` -/

lemma binEnt_concaveOn : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) binEnt := by
  have h1 : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) Real.negMulLog :=
    Real.concaveOn_negMulLog.subset (fun _ hx => hx.1) (convex_Icc 0 1)
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hx' : 1 - x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hy' : 1 - y ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hcomb : 1 - (a * x + b * y) = a * (1 - x) + b * (1 - y) := by nlinarith
  have hc1 := h1.2 hx hy ha hb hab
  have hc2 := h1.2 hx' hy' ha hb hab
  simp only [smul_eq_mul] at hc1 hc2 ⊢
  unfold binEnt
  rw [hcomb]
  linarith

/-- Equation (4): for every compatible table `J`, `W(J) ≥ (3/4) h(J(0,0))`. -/
lemma W_table_ge_three_quarters_binEnt (J : FinDist (Fin 4 × Fin 4))
    (hcompat : ∀ p : Fin 4 × Fin 4, isCompat p.1 p.2 = false → J.p p = 0) :
    (3 / 4 : ℝ) * binEnt (J.p (0, 0)) ≤ W_table J := by
  set z := J.p (0, 0)
  have hz0 : 0 ≤ z := J.nonneg (0, 0)
  have hz1 : z ≤ 1 := by
    calc z ≤ ∑ p : Fin 4 × Fin 4, J.p p :=
          Finset.single_le_sum (fun p _ => J.nonneg p) (Finset.mem_univ (0, 0))
      _ = 1 := J.sum_eq_one
  let tailMass : Fin 4 → ℝ := fun k =>
    if k = 0 then J.p (1, 1) else if k = 1 then J.p (1, 2) else if k = 2 then J.p (2, 1) else J.p (2, 2)
  have hp_k : ∀ k : Fin 4, (J.map (fun p => crossBit k p.1 p.2)).p false = z + tailMass k := by
    intro k
    simp only [FinDist.map, Fintype.sum_prod_type]
    have hzero : ∀ a b : Fin 4, isCompat a b = false → J.p (a, b) = 0 := fun a b h => hcompat (a, b) h
    fin_cases k <;>
    · simp only [Fin.sum_univ_four, crossBit, statePair, Bool.or_eq_false_iff,
        hzero 0 1 (by decide), hzero 0 2 (by decide), hzero 0 3 (by decide),
        hzero 1 0 (by decide), hzero 2 0 (by decide), hzero 3 0 (by decide)]
      simp [z, tailMass]
  have hsum_rem : J.p (1, 1) + J.p (1, 2) + J.p (2, 1) + J.p (2, 2) ≤ 1 - z := by
    have htot := J.sum_eq_one
    rw [Fintype.sum_prod_type] at htot
    simp only [Fin.sum_univ_four] at htot
    have hnn := J.nonneg
    linarith [hnn (0, 1), hnn (0, 2), hnn (0, 3), hnn (1, 0), hnn (1, 3),
              hnn (2, 0), hnn (2, 3), hnn (3, 0), hnn (3, 1), hnn (3, 2), hnn (3, 3)]
  have hchord : ∀ c : ℝ, 0 ≤ c → z + c ≤ 1 → (1 - c / (1 - z)) * binEnt z ≤ binEnt (z + c) := by
    intro c hc hzc
    by_cases hz_eq : z = 1
    · rw [hz_eq] at hzc ⊢
      rw [binEnt_one, mul_zero]; exact binEnt_nonneg (by linarith) hzc
    · have h1mz : 0 < 1 - z := lt_of_le_of_ne (by linarith) (Ne.symm (sub_ne_zero.mpr (Ne.symm hz_eq)))
      set t := c / (1 - z)
      have ht0 : 0 ≤ t := div_nonneg hc h1mz.le
      have ht1 : t ≤ 1 := (div_le_one h1mz).mpr (by linarith)
      have hcomb : (1 - t) • z + t • (1 : ℝ) = z + c := by
        simp only [smul_eq_mul, t]; field_simp [h1mz.ne']; ring
      have hcave := binEnt_concaveOn.2 ⟨hz0, hz1⟩ ⟨by norm_num, le_rfl⟩
        (show (0 : ℝ) ≤ 1 - t by linarith) ht0 (by ring)
      rw [hcomb, binEnt_one, smul_eq_mul, smul_eq_mul, mul_zero, add_zero] at hcave
      exact hcave
  have hk_bound : ∀ k : Fin 4,
      (1 - tailMass k / (1 - z)) * binEnt z ≤ J.H (fun p => crossBit k p.1 p.2) := by
    intro k
    rw [FinDist.H, FinDist.ent_bool, hp_k k]
    have hnn : 0 ≤ tailMass k := by
      fin_cases k
      · exact J.nonneg (1, 1)
      · exact J.nonneg (1, 2)
      · exact J.nonneg (2, 1)
      · exact J.nonneg (2, 2)
    have hle1 : z + tailMass k ≤ 1 := by
      fin_cases k
      · change z + J.p (1, 1) ≤ 1; linarith [J.nonneg (1, 2), J.nonneg (2, 1), J.nonneg (2, 2)]
      · change z + J.p (1, 2) ≤ 1; linarith [J.nonneg (1, 1), J.nonneg (2, 1), J.nonneg (2, 2)]
      · change z + J.p (2, 1) ≤ 1; linarith [J.nonneg (1, 1), J.nonneg (1, 2), J.nonneg (2, 2)]
      · change z + J.p (2, 2) ≤ 1; linarith [J.nonneg (1, 1), J.nonneg (1, 2), J.nonneg (2, 1)]
    exact hchord _ hnn hle1
  have hsum4 : ∑ k : Fin 4, (1 - tailMass k / (1 - z)) * binEnt z ≤
      ∑ k : Fin 4, J.H (fun p => crossBit k p.1 p.2) :=
    Finset.sum_le_sum fun k _ => hk_bound k
  have hcoef : (3 : ℝ) * binEnt z ≤ ∑ k : Fin 4, (1 - tailMass k / (1 - z)) * binEnt z := by
    simp only [Fin.sum_univ_four, tailMass, Fin.isValue, ↓reduceIte, Fin.reduceEq]
    by_cases hz_eq : z = 1
    · rw [hz_eq, binEnt_one]; ring_nf; exact le_rfl
    · have h1mz : 0 < 1 - z := lt_of_le_of_ne (by linarith) (Ne.symm (sub_ne_zero.mpr (Ne.symm hz_eq)))
      have hdiv : (J.p (1, 1) + J.p (1, 2) + J.p (2, 1) + J.p (2, 2)) / (1 - z) ≤ 1 :=
        (div_le_one h1mz).mpr hsum_rem
      have hfact :
          (1 - J.p (1, 1) / (1 - z)) * binEnt z + (1 - J.p (1, 2) / (1 - z)) * binEnt z +
          (1 - J.p (2, 1) / (1 - z)) * binEnt z + (1 - J.p (2, 2) / (1 - z)) * binEnt z =
          (4 - (J.p (1, 1) + J.p (1, 2) + J.p (2, 1) + J.p (2, 2)) / (1 - z)) * binEnt z := by ring
      rw [hfact]
      exact mul_le_mul_of_nonneg_right (by linarith) (binEnt_nonneg hz0 hz1)
  unfold W_table
  linarith

/-! ### Generic Exchangeable Pair Resampling (`pairResamp R`) -/

section GenericPair

variable {n : ℕ}

/-- Distribution of the receipt `T = X ∨ Y` for an arbitrary pair law `R` on `(Word n)^2`. -/
noncomputable def pairUnion (R : FinDist (Word n × Word n)) : FinDist (Word n) :=
  R.map (fun p => bitOr p.1 p.2)

lemma pairUnion_p (R : FinDist (Word n × Word n)) (z : Word n) :
    (pairUnion R).p z = ∑ x : Word n, ∑ y : Word n, if bitOr x y = z then R.p (x, y) else 0 := by
  simp only [pairUnion, FinDist.map, Fintype.sum_prod_type]

lemma pair_eq_zero_of_union_eq_zero (R : FinDist (Word n × Word n)) {x y : Word n}
    (hz : (pairUnion R).p (bitOr x y) = 0) : R.p (x, y) = 0 := by
  have hle : R.p (x, y) ≤ (pairUnion R).p (bitOr x y) := by
    rw [pairUnion_p]
    have h1 : R.p (x, y) ≤ ∑ y' : Word n, if bitOr x y' = bitOr x y then R.p (x, y') else 0 := by
      calc R.p (x, y) = (if bitOr x y = bitOr x y then R.p (x, y) else 0) := by simp
        _ ≤ _ := Finset.single_le_sum
            (f := fun y' => if bitOr x y' = bitOr x y then R.p (x, y') else 0)
            (fun y' _ => by split_ifs; exact R.nonneg (x, y'); exact le_rfl)
            (Finset.mem_univ y)
    have h2 : (∑ y' : Word n, if bitOr x y' = bitOr x y then R.p (x, y') else 0) ≤
        ∑ x' : Word n, ∑ y' : Word n, if bitOr x' y' = bitOr x y then R.p (x', y') else 0 :=
      Finset.single_le_sum
        (f := fun x' => ∑ y' : Word n, if bitOr x' y' = bitOr x y then R.p (x', y') else 0)
        (fun x' _ => Finset.sum_nonneg fun y' _ => by
          split_ifs; exact R.nonneg (x', y'); exact le_rfl)
        (Finset.mem_univ x)
    exact h1.trans h2
  linarith [R.nonneg (x, y)]

/-- Two conditionally independent returns `(A₁, A₂)` drawn from `R | T` where `T = A₁.1 ∨ A₁.2`. -/
noncomputable def pairResamp (R : FinDist (Word n × Word n)) : FinDist (Quad n) where
  p ω :=
    let z := bitOr ω.1 ω.2.1
    if z = bitOr ω.2.2.1 ω.2.2.2 ∧ 0 < (pairUnion R).p z then
      R.p (ω.1, ω.2.1) * R.p (ω.2.2.1, ω.2.2.2) / (pairUnion R).p z
    else 0
  nonneg ω := by
    dsimp only
    split_ifs with h
    · exact div_nonneg (mul_nonneg (R.nonneg _) (R.nonneg _)) h.2.le
    · exact le_rfl
  sum_eq_one := by
    have hsplit : ∀ ω : Quad n,
        (if bitOr ω.1 ω.2.1 = bitOr ω.2.2.1 ω.2.2.2 ∧ 0 < (pairUnion R).p (bitOr ω.1 ω.2.1) then
          R.p (ω.1, ω.2.1) * R.p (ω.2.2.1, ω.2.2.2) / (pairUnion R).p (bitOr ω.1 ω.2.1) else 0) =
        ∑ z : Word n, if bitOr ω.1 ω.2.1 = z ∧ bitOr ω.2.2.1 ω.2.2.2 = z ∧ 0 < (pairUnion R).p z then
          R.p (ω.1, ω.2.1) * R.p (ω.2.2.1, ω.2.2.2) / (pairUnion R).p z else 0 := by
      intro ω
      have h1 : ∀ z : Word n,
          (if bitOr ω.1 ω.2.1 = z ∧ bitOr ω.2.2.1 ω.2.2.2 = z ∧ 0 < (pairUnion R).p z then
            R.p (ω.1, ω.2.1) * R.p (ω.2.2.1, ω.2.2.2) / (pairUnion R).p z else 0) =
          (if z = bitOr ω.1 ω.2.1 then
            (if bitOr ω.1 ω.2.1 = bitOr ω.2.2.1 ω.2.2.2 ∧ 0 < (pairUnion R).p (bitOr ω.1 ω.2.1) then
              R.p (ω.1, ω.2.1) * R.p (ω.2.2.1, ω.2.2.2) / (pairUnion R).p (bitOr ω.1 ω.2.1) else 0)
          else 0) := by
        intro z
        by_cases hz : z = bitOr ω.1 ω.2.1
        · subst hz; simp [eq_comm]
        · have hz' : ¬ bitOr ω.1 ω.2.1 = z := fun h => hz h.symm
          simp [hz, hz']
      simp_rw [h1]; simp
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    have hfib : ∀ z : Word n,
        (∑ ω : Quad n, if bitOr ω.1 ω.2.1 = z ∧ bitOr ω.2.2.1 ω.2.2.2 = z ∧ 0 < (pairUnion R).p z then
          R.p (ω.1, ω.2.1) * R.p (ω.2.2.1, ω.2.2.2) / (pairUnion R).p z else 0) = (pairUnion R).p z := by
      intro z
      by_cases hz : 0 < (pairUnion R).p z
      · simp only [hz, and_true]
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        have hfac : ∀ x₁ y₁ x₂ y₂ : Word n,
            (if bitOr x₁ y₁ = z ∧ bitOr x₂ y₂ = z then
              R.p (x₁, y₁) * R.p (x₂, y₂) / (pairUnion R).p z else 0) =
            (if bitOr x₁ y₁ = z then R.p (x₁, y₁) else 0) *
            ((if bitOr x₂ y₂ = z then R.p (x₂, y₂) else 0) / (pairUnion R).p z) := by
          intro x₁ y₁ x₂ y₂
          by_cases h1 : bitOr x₁ y₁ = z <;> by_cases h2 : bitOr x₂ y₂ = z <;> simp [h1, h2]
          ring
        simp_rw [hfac, ← Finset.mul_sum, ← Finset.sum_div, ← pairUnion_p]
        have h1 : ∑ x₁ : Word n, ∑ y₁ : Word n,
            (if bitOr x₁ y₁ = z then R.p (x₁, y₁) else 0) * ((pairUnion R).p z / (pairUnion R).p z) =
            (∑ x₁ : Word n, ∑ y₁ : Word n, if bitOr x₁ y₁ = z then R.p (x₁, y₁) else 0) *
            ((pairUnion R).p z / (pairUnion R).p z) := by simp_rw [← Finset.sum_mul]
        rw [h1, ← pairUnion_p, div_self hz.ne', mul_one]
      · simp only [hz, and_false, ↓reduceIte, Finset.sum_const_zero]
        exact (le_antisymm (le_of_not_gt hz) ((pairUnion R).nonneg z)).symm
    simp_rw [hfib]
    exact (pairUnion R).sum_eq_one

lemma pairResamp_support_compat (R : FinDist (Word n × Word n)) {ω : Quad n}
    (hω : 0 < (pairResamp R).p ω) : bitOr ω.1 ω.2.1 = bitOr ω.2.2.1 ω.2.2.2 := by
  by_contra hne
  simp only [pairResamp, hne, false_and, ↓reduceIte] at hω
  exact lt_irrefl 0 hω

lemma pairResamp_map_ret1 (R : FinDist (Word n × Word n)) :
    (pairResamp R).map (fun ω => (ω.1, ω.2.1)) = R := by
  ext ⟨x₁, y₁⟩
  simp only [FinDist.map, pairResamp]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have h1 : ∀ a b c d : Word n,
      (if (a, b) = (x₁, y₁) then
        if bitOr a b = bitOr c d ∧ 0 < (pairUnion R).p (bitOr a b) then
          R.p (a, b) * R.p (c, d) / (pairUnion R).p (bitOr a b) else 0 else 0) =
      if a = x₁ then if b = y₁ then
        if bitOr x₁ y₁ = bitOr c d ∧ 0 < (pairUnion R).p (bitOr x₁ y₁) then
          R.p (x₁, y₁) * R.p (c, d) / (pairUnion R).p (bitOr x₁ y₁) else 0 else 0 else 0 := by
    intro a b c d
    by_cases ha : a = x₁ <;> by_cases hb : b = y₁
    · subst ha; subst hb; simp
    · simp [ha, hb]
    · simp [ha, hb]
    · simp [ha, hb]
  simp_rw [h1]
  have hcollapse : ∀ (g : Word n → Word n → ℝ),
      (∑ a : Word n, ∑ b : Word n, ∑ c : Word n, ∑ d : Word n,
        if a = x₁ then if b = y₁ then g c d else 0 else 0) = ∑ c : Word n, ∑ d : Word n, g c d := by
    intro g
    have s1 : ∀ a : Word n,
        (∑ b : Word n, ∑ c : Word n, ∑ d : Word n, if a = x₁ then if b = y₁ then g c d else 0 else 0) =
        if a = x₁ then ∑ c : Word n, ∑ d : Word n, g c d else 0 := by
      intro a; split_ifs
      · have s2 : ∀ b : Word n, (∑ c : Word n, ∑ d : Word n, if b = y₁ then g c d else 0) =
            if b = y₁ then ∑ c : Word n, ∑ d : Word n, g c d else 0 := fun b => by split_ifs <;> simp
        simp_rw [s2]; simp
      · simp
    simp_rw [s1]; simp
  rw [hcollapse]
  by_cases hz : 0 < (pairUnion R).p (bitOr x₁ y₁)
  · simp only [hz, and_true]
    have hfac : ∀ c d : Word n,
        (if bitOr x₁ y₁ = bitOr c d then R.p (x₁, y₁) * R.p (c, d) / (pairUnion R).p (bitOr x₁ y₁) else 0) =
        R.p (x₁, y₁) * ((if bitOr c d = bitOr x₁ y₁ then R.p (c, d) else 0) / (pairUnion R).p (bitOr x₁ y₁)) := by
      intro c d; by_cases h : bitOr c d = bitOr x₁ y₁
      · simp [h]; ring
      · have h' : ¬ bitOr x₁ y₁ = bitOr c d := fun he => h he.symm
        simp [h, h']
    simp_rw [hfac, ← Finset.mul_sum, ← Finset.sum_div, ← pairUnion_p, div_self hz.ne', mul_one]
  · simp only [hz, and_false, ↓reduceIte, Finset.sum_const_zero]
    have hz0 : (pairUnion R).p (bitOr x₁ y₁) = 0 :=
      le_antisymm (le_of_not_gt hz) ((pairUnion R).nonneg _)
    exact (pair_eq_zero_of_union_eq_zero R hz0).symm

lemma pairResamp_swap_returns_p (R : FinDist (Word n × Word n)) (ω : Quad n) :
    (pairResamp R).p (ω.2.2.1, ω.2.2.2, ω.1, ω.2.1) = (pairResamp R).p ω := by
  simp only [pairResamp]
  by_cases h : bitOr ω.1 ω.2.1 = bitOr ω.2.2.1 ω.2.2.2
  · simp only [h, true_and, eq_comm]; split_ifs <;> ring
  · have h' : ¬ bitOr ω.2.2.1 ω.2.2.2 = bitOr ω.1 ω.2.1 := fun he => h he.symm
    simp [h, h']

lemma pairResamp_swap_ret1_p (R : FinDist (Word n × Word n))
    (hEx : ∀ x y, R.p (y, x) = R.p (x, y)) (ω : Quad n) :
    (pairResamp R).p (ω.2.1, ω.1, ω.2.2.1, ω.2.2.2) = (pairResamp R).p ω := by
  simp only [pairResamp, bitOr_comm ω.2.1 ω.1, hEx ω.1 ω.2.1]

lemma pairResamp_swap_ret2_p (R : FinDist (Word n × Word n))
    (hEx : ∀ x y, R.p (y, x) = R.p (x, y)) (ω : Quad n) :
    (pairResamp R).p (ω.1, ω.2.1, ω.2.2.2, ω.2.2.1) = (pairResamp R).p ω := by
  simp only [pairResamp, bitOr_comm ω.2.2.2 ω.2.2.1, hEx ω.2.2.1 ω.2.2.2]

lemma pairResamp_map_ret2 (R : FinDist (Word n × Word n)) :
    (pairResamp R).map (fun ω => (ω.2.2.1, ω.2.2.2)) = R := by
  let e : Quad n ≃ Quad n :=
    { toFun := fun ω => (ω.2.2.1, ω.2.2.2, ω.1, ω.2.1)
      invFun := fun ω => (ω.2.2.1, ω.2.2.2, ω.1, ω.2.1)
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }
  have hinv : (pairResamp R).map e = pairResamp R := by
    ext ω; simp only [FinDist.map]
    rw [← Equiv.sum_comp e.symm]
    simp only [Equiv.apply_symm_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact pairResamp_swap_returns_p R ω
  calc (pairResamp R).map (fun ω => (ω.2.2.1, ω.2.2.2))
      = ((pairResamp R).map e).map (fun ω => (ω.1, ω.2.1)) := by rw [FinDist.map_comp]; rfl
    _ = (pairResamp R).map (fun ω => (ω.1, ω.2.1)) := by rw [hinv]
    _ = R := pairResamp_map_ret1 R

lemma pairResamp_map_union (R : FinDist (Word n × Word n)) :
    (pairResamp R).map (fun ω => bitOr ω.1 ω.2.1) = pairUnion R := by
  calc (pairResamp R).map (fun ω => bitOr ω.1 ω.2.1)
      = ((pairResamp R).map (fun ω => (ω.1, ω.2.1))).map (fun p => bitOr p.1 p.2) := by
          rw [FinDist.map_comp]; rfl
    _ = pairUnion R := by rw [pairResamp_map_ret1]; rfl

/-- Selected cross-pair `P_k` for `k ∈ {0, 1, 2, 3}`: `(X₁, X₂)`, `(X₁, Y₂)`, `(Y₁, X₂)`, `(Y₁, Y₂)`. -/
def crossPair (k : Fin 4) (ω : Quad n) : Word n × Word n :=
  match k.val with
  | 0 => (ω.1, ω.2.2.1)
  | 1 => (ω.1, ω.2.2.2)
  | 2 => (ω.2.1, ω.2.2.1)
  | _ => (ω.2.1, ω.2.2.2)

/-- Cross-union `U_k = bitOr (crossPair k ω).1 (crossPair k ω).2`. -/
def crossUnion (k : Fin 4) (ω : Quad n) : Word n :=
  bitOr (crossPair k ω).1 (crossPair k ω).2

lemma pairResamp_map_crossPair (R : FinDist (Word n × Word n))
    (hEx : ∀ x y, R.p (y, x) = R.p (x, y)) (k : Fin 4) :
    (pairResamp R).map (crossPair k) = (pairResamp R).map (crossPair 0) := by
  have hmap_equiv : ∀ (e : Quad n ≃ Quad n), (∀ ω, (pairResamp R).p (e.symm ω) = (pairResamp R).p ω) →
      (pairResamp R).map e = pairResamp R := by
    intro e he; ext ω; simp only [FinDist.map]
    rw [← Equiv.sum_comp e.symm]
    simp only [Equiv.apply_symm_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact he ω
  fin_cases k
  · rfl
  · let e : Quad n ≃ Quad n :=
      { toFun := fun ω => (ω.1, ω.2.1, ω.2.2.2, ω.2.2.1)
        invFun := fun ω => (ω.1, ω.2.1, ω.2.2.2, ω.2.2.1)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    have hinv := hmap_equiv e (pairResamp_swap_ret2_p R hEx)
    calc (pairResamp R).map (crossPair 1)
        = ((pairResamp R).map e).map (crossPair 0) := by rw [FinDist.map_comp]; rfl
      _ = (pairResamp R).map (crossPair 0) := by rw [hinv]
  · let e : Quad n ≃ Quad n :=
      { toFun := fun ω => (ω.2.1, ω.1, ω.2.2.1, ω.2.2.2)
        invFun := fun ω => (ω.2.1, ω.1, ω.2.2.1, ω.2.2.2)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    have hinv := hmap_equiv e (pairResamp_swap_ret1_p R hEx)
    calc (pairResamp R).map (crossPair 2)
        = ((pairResamp R).map e).map (crossPair 0) := by rw [FinDist.map_comp]; rfl
      _ = (pairResamp R).map (crossPair 0) := by rw [hinv]
  · let e : Quad n ≃ Quad n :=
      { toFun := fun ω => (ω.2.1, ω.1, ω.2.2.2, ω.2.2.1)
        invFun := fun ω => (ω.2.1, ω.1, ω.2.2.2, ω.2.2.1)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    have hinv := hmap_equiv e fun ω => by
      change (pairResamp R).p (ω.2.1, ω.1, ω.2.2.2, ω.2.2.1) = (pairResamp R).p ω
      rw [pairResamp_swap_ret2_p R hEx (ω.2.1, ω.1, ω.2.2.1, ω.2.2.2)]
      exact pairResamp_swap_ret1_p R hEx ω
    calc (pairResamp R).map (crossPair 3)
        = ((pairResamp R).map e).map (crossPair 0) := by rw [FinDist.map_comp]; rfl
      _ = (pairResamp R).map (crossPair 0) := by rw [hinv]

/-- Exchanging the two returns makes `crossPair 0` exchangeable! -/
lemma crossPair_exch (R : FinDist (Word n × Word n)) (x y : Word n) :
    ((pairResamp R).map (crossPair 0)).p (y, x) = ((pairResamp R).map (crossPair 0)).p (x, y) := by
  let e : Quad n ≃ Quad n :=
    { toFun := fun ω => (ω.2.2.1, ω.2.2.2, ω.1, ω.2.1)
      invFun := fun ω => (ω.2.2.1, ω.2.2.2, ω.1, ω.2.1)
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }
  simp only [FinDist.map]
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have h1 : crossPair 0 (e ω) = (y, x) ↔ crossPair 0 ω = (x, y) := by
    change ((e ω).1, (e ω).2.2.1) = (y, x) ↔ (ω.1, ω.2.2.1) = (x, y)
    simp only [e, Equiv.coe_fn_mk, Prod.mk.injEq]; tauto
  have h2 : (pairResamp R).p (e ω) = (pairResamp R).p ω := pairResamp_swap_returns_p R ω
  exact if_congr h1 h2 rfl

lemma pairResamp_map_crossUnion (R : FinDist (Word n × Word n))
    (hEx : ∀ x y, R.p (y, x) = R.p (x, y)) (k : Fin 4) :
    (pairResamp R).map (crossUnion k) = (pairResamp R).map (crossUnion 0) := by
  calc (pairResamp R).map (crossUnion k)
      = ((pairResamp R).map (crossPair k)).map (fun p => bitOr p.1 p.2) := by
          rw [FinDist.map_comp]; rfl
    _ = ((pairResamp R).map (crossPair 0)).map (fun p => bitOr p.1 p.2) := by
          rw [pairResamp_map_crossPair R hEx k]
    _ = (pairResamp R).map (crossUnion 0) := by rw [FinDist.map_comp]; rfl

lemma expect_map_eq {Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]
    (D : FinDist Ω) (f : Ω → α) (g : α → ℝ) :
    ∑ a : α, (D.map f).p a * g a = ∑ ω : Ω, D.p ω * g (f ω) := by
  simp only [FinDist.map, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have h1 : ∀ a : α, (if f ω = a then D.p ω else 0) * g a =
      if a = f ω then D.p ω * g a else 0 := fun a => by
    by_cases h : a = f ω
    · subst h; simp
    · have h' : f ω ≠ a := fun he => h he.symm
      simp [h, h']
  simp_rw [h1]; simp

lemma condDist_map_eq {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (μ : FinDist Ω) (f : Ω → α) (g : Ω → β) (φ : α → γ)
    (y : β) (hy : 0 < (μ.map g).p y) :
    (FinDist.condDist μ f g y hy).map φ =
      FinDist.condDist μ (fun ω => φ (f ω)) g y hy := by
  ext c
  change (∑ a : α, if φ a = c then (μ.map (fun ω => (f ω, g ω))).p (a, y) / (μ.map g).p y else 0) =
    (μ.map (fun ω => (φ (f ω), g ω))).p (c, y) / (μ.map g).p y
  have h1 : ∀ a : α,
      (if φ a = c then (μ.map (fun ω => (f ω, g ω))).p (a, y) / (μ.map g).p y else 0) =
      (if φ a = c then (μ.map (fun ω => (f ω, g ω))).p (a, y) else 0) / (μ.map g).p y := fun a => by
    split_ifs <;> simp
  simp_rw [h1, ← Finset.sum_div]
  congr 1
  simp only [FinDist.map]
  have h2 : ∀ a : α,
      (if φ a = c then ∑ ω : Ω, if (f ω, g ω) = (a, y) then μ.p ω else 0 else 0) =
      ∑ ω : Ω, if φ a = c then (if (f ω, g ω) = (a, y) then μ.p ω else 0) else 0 := fun a => by
    split_ifs <;> simp
  simp_rw [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have h3 : ∀ a : α,
      (if φ a = c then if (f ω, g ω) = (a, y) then μ.p ω else 0 else 0) =
      if a = f ω then (if (φ (f ω), g ω) = (c, y) then μ.p ω else 0) else 0 := fun a => by
    by_cases ha : a = f ω
    · subst ha
      by_cases hc : φ (f ω) = c <;> by_cases hg : g ω = y <;> simp [hc, hg]
    · have hne : f ω ≠ a := fun h => ha h.symm
      simp [ha, hne]
  simp_rw [h3]; simp

/-- Exact entropy identity: `H(pairResamp R) = 2 H(R) - H(pairUnion R)`. -/
theorem pairResamp_ent (R : FinDist (Word n × Word n)) :
    (pairResamp R).ent = 2 * R.ent - (pairUnion R).ent := by
  set D := pairResamp R
  set U := pairUnion R
  have hterm : ∀ ω : Quad n, Real.negMulLog (D.p ω) =
      -(D.p ω * Real.log (R.p (ω.1, ω.2.1))) -
      D.p ω * Real.log (R.p (ω.2.2.1, ω.2.2.2)) +
      D.p ω * Real.log (U.p (bitOr ω.1 ω.2.1)) := by
    intro ω
    by_cases hD : D.p ω = 0
    · simp [hD]
    · have hcond : bitOr ω.1 ω.2.1 = bitOr ω.2.2.1 ω.2.2.2 ∧ 0 < U.p (bitOr ω.1 ω.2.1) := by
        by_contra hc
        apply hD
        change (if bitOr ω.1 ω.2.1 = bitOr ω.2.2.1 ω.2.2.2 ∧ 0 < U.p (bitOr ω.1 ω.2.1) then _ else 0) = 0
        exact ite_eq_right_iff.mpr fun h => absurd h hc
      have hDp_eq : D.p ω = R.p (ω.1, ω.2.1) * R.p (ω.2.2.1, ω.2.2.2) / U.p (bitOr ω.1 ω.2.1) := by
        change (if bitOr ω.1 ω.2.1 = bitOr ω.2.2.1 ω.2.2.2 ∧ 0 < U.p (bitOr ω.1 ω.2.1) then _ else 0) = _
        exact ite_eq_left_iff.mpr fun h => absurd hcond h
      have hR1 : 0 < R.p (ω.1, ω.2.1) := by
        by_contra h0
        have heq : R.p (ω.1, ω.2.1) = 0 := le_antisymm (le_of_not_gt h0) (R.nonneg _)
        rw [heq, zero_mul, zero_div] at hDp_eq; exact hD hDp_eq
      have hR2 : 0 < R.p (ω.2.2.1, ω.2.2.2) := by
        by_contra h0
        have heq : R.p (ω.2.2.1, ω.2.2.2) = 0 := le_antisymm (le_of_not_gt h0) (R.nonneg _)
        rw [heq, mul_zero, zero_div] at hDp_eq; exact hD hDp_eq
      rw [Real.negMulLog, hDp_eq, Real.log_div (mul_pos hR1 hR2).ne' hcond.2.ne',
          Real.log_mul hR1.ne' hR2.ne', ← hDp_eq]
      ring
  have h1 : ∑ ω : Quad n, D.p ω * Real.log (R.p (ω.1, ω.2.1)) = -R.ent := by
    have hpush := expect_map_eq D (fun ω => (ω.1, ω.2.1)) (fun p => Real.log (R.p p))
    rw [pairResamp_map_ret1 R] at hpush
    rw [← hpush, FinDist.ent, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => by simp [Real.negMulLog]
  have h2 : ∑ ω : Quad n, D.p ω * Real.log (R.p (ω.2.2.1, ω.2.2.2)) = -R.ent := by
    have hpush := expect_map_eq D (fun ω => (ω.2.2.1, ω.2.2.2)) (fun p => Real.log (R.p p))
    rw [pairResamp_map_ret2 R] at hpush
    rw [← hpush, FinDist.ent, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => by simp [Real.negMulLog]
  have h3 : ∑ ω : Quad n, D.p ω * Real.log (U.p (bitOr ω.1 ω.2.1)) = -U.ent := by
    have hpush := expect_map_eq D (fun ω => bitOr ω.1 ω.2.1) (fun z => Real.log (U.p z))
    rw [pairResamp_map_union R] at hpush
    rw [← hpush, FinDist.ent, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun z _ => by simp [U, Real.negMulLog]
  change ∑ ω : Quad n, Real.negMulLog (D.p ω) = 2 * R.ent - U.ent
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, h1, h2, h3]
  ring

/-! ### Coordinatewise Decomposition for Generic Exchangeable `R` -/

/-- State-pair word encoding a quadruple `ω` at every coordinate `i`. -/
def quadWord (ω : Quad n) : Fin n → Fin 4 × Fin 4 :=
  fun i => (pairState (ω.1 i) (ω.2.1 i), pairState (ω.2.2.1 i) (ω.2.2.2 i))

def pastQuad (i : Fin n) (ω : Quad n) : Fin n → Fin 4 × Fin 4 :=
  FinDist.prefMask i.val (quadWord ω)

def pastPair (i : Fin n) (p : Word n × Word n) : Word n × Word n :=
  (FinDist.prefMask i.val p.1, FinDist.prefMask i.val p.2)

def pastRet1 (i : Fin n) (ω : Quad n) : Word n × Word n := pastPair i (ω.1, ω.2.1)
def pastRet2 (i : Fin n) (ω : Quad n) : Word n × Word n := pastPair i (ω.2.2.1, ω.2.2.2)

/-- Extract the four masked words from `pastQuad i ω`. -/
def extractPasts (i : Fin n) (f : Fin n → Fin 4 × Fin 4) : Quad n :=
  (fun j => if j.val < i.val then (statePair (f j).1).1 else false,
   fun j => if j.val < i.val then (statePair (f j).1).2 else false,
   fun j => if j.val < i.val then (statePair (f j).2).1 else false,
   fun j => if j.val < i.val then (statePair (f j).2).2 else false)

lemma extractPasts_pastQuad (i : Fin n) (ω : Quad n) :
    extractPasts i (pastQuad i ω) =
      (FinDist.prefMask i.val ω.1, FinDist.prefMask i.val ω.2.1,
       FinDist.prefMask i.val ω.2.2.1, FinDist.prefMask i.val ω.2.2.2) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
  · funext j; simp only [extractPasts, pastQuad, quadWord, FinDist.prefMask]
    split_ifs <;> simp [statePair_pairState]

lemma pastRet1_from_pastQuad (i : Fin n) (ω : Quad n) :
    pastRet1 i ω = ((extractPasts i (pastQuad i ω)).1, (extractPasts i (pastQuad i ω)).2.1) := by
  rw [extractPasts_pastQuad]; rfl

lemma pastRet2_from_pastQuad (i : Fin n) (ω : Quad n) :
    pastRet2 i ω = ((extractPasts i (pastQuad i ω)).2.2.1, (extractPasts i (pastQuad i ω)).2.2.2) := by
  rw [extractPasts_pastQuad]; rfl

lemma pastCrossPair_from_pastQuad (k : Fin 4) (i : Fin n) (ω : Quad n) :
    pastPair i (crossPair k ω) = crossPair k (extractPasts i (pastQuad i ω)) := by
  rw [extractPasts_pastQuad]; fin_cases k <;> rfl

/-- Generic sitewise quantities for a pair distribution `R`. -/
noncomputable def hR_site (R : FinDist (Word n × Word n)) (i : Fin n) : ℝ :=
  R.Hcond (fun p => pairState (p.1 i) (p.2 i)) (pastPair i)

noncomputable def uR_site (R : FinDist (Word n × Word n)) (i : Fin n) : ℝ :=
  R.Hcond (fun p => p.1 i || p.2 i) (pastPair i)

noncomputable def jR_site (R : FinDist (Word n × Word n)) (i : Fin n) : ℝ :=
  (pairResamp R).Hcond (fun ω => quadWord ω i) (pastQuad i)

noncomputable def vR_site (R : FinDist (Word n × Word n)) (i : Fin n) : ℝ :=
  (pairResamp R).Hcond (fun ω => ω.1 i || ω.2.1 i) (pastQuad i)

noncomputable def wR_site (R : FinDist (Word n × Word n)) (i : Fin n) : ℝ :=
  (1 / 4 : ℝ) * ∑ k : Fin 4,
    (pairResamp R).Hcond (fun ω => crossBit k (quadWord ω i).1 (quadWord ω i).2) (pastQuad i)

noncomputable def L2_site (R : FinDist (Word n × Word n)) (i : Fin n) : ℝ :=
  2 * hR_site R i + wR_site R i - jR_site R i

/-- Pair word encoding `Word n × Word n → (Fin n → Fin 4)`. -/
def pairWord (p : Word n × Word n) : Fin n → Fin 4 := fun i => pairState (p.1 i) (p.2 i)

lemma pairWord_injective : Function.Injective (pairWord (n := n)) := by
  intro p q h
  have hcoord : ∀ i : Fin n, p.1 i = q.1 i ∧ p.2 i = q.2 i := by
    intro i
    have hi := congrArg statePair (congrFun h i)
    simp only [pairWord, statePair_pairState, Prod.mk.injEq] at hi
    exact hi
  exact Prod.ext (funext fun i => (hcoord i).1) (funext fun i => (hcoord i).2)

lemma pastPair_equiv_prefMask (i : Fin n) :
    ∃ (e : (Word n × Word n) ≃ (Fin n → Fin 4)),
      ∀ p : Word n × Word n, FinDist.prefMask i.val (pairWord p) = e (pastPair i p) := by
  refine ⟨{ toFun := pairWord
            invFun := fun f => (fun j => (statePair (f j)).1, fun j => (statePair (f j)).2)
            left_inv := fun ⟨a, b⟩ => by
              apply Prod.ext <;> funext j <;> simp [pairWord, statePair_pairState]
            right_inv := fun f => by
              funext j; simp only [pairWord]
              exact pairStateEquiv.right_inv (f j) }, ?_⟩
  intro p; funext j
  change FinDist.prefMask i.val (pairWord p) j = pairWord (pastPair i p) j
  simp only [FinDist.prefMask, pairWord, pastPair]
  split_ifs <;> rfl

lemma sum_hR_site (R : FinDist (Word n × Word n)) : ∑ i : Fin n, hR_site R i = R.ent := by
  have hchain := FinDist.H_word_chain_rule R (pairWord (n := n))
  have hH : R.H (pairWord (n := n)) = R.ent := FinDist.ent_map_of_injective R pairWord_injective
  rw [← hH, hchain]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases pastPair_equiv_prefMask (n := n) i with ⟨e, he⟩
  have h1 : (fun p : Word n × Word n => FinDist.prefMask i.val (pairWord p)) = fun p => e (pastPair i p) :=
    funext he
  unfold hR_site
  rw [h1]
  exact (FinDist.Hcond_comp_right_equiv R (fun p => pairState (p.1 i) (p.2 i)) (pastPair i) e).symm

lemma sum_jR_site (R : FinDist (Word n × Word n)) :
    ∑ i : Fin n, jR_site R i = 2 * R.ent - (pairUnion R).ent := by
  have hchain := FinDist.H_word_chain_rule (pairResamp R) (quadWord (n := n))
  have hinj : Function.Injective (quadWord (n := n)) := by
    intro ω₁ ω₂ h
    have hcoord : ∀ i : Fin n,
        (ω₁.1 i = ω₂.1 i) ∧ (ω₁.2.1 i = ω₂.2.1 i) ∧
        (ω₁.2.2.1 i = ω₂.2.2.1 i) ∧ (ω₁.2.2.2 i = ω₂.2.2.2 i) := by
      intro i
      have hi := congrFun h i
      simp only [quadWord, Prod.mk.injEq] at hi
      have h1 := congrArg statePair hi.1
      have h2 := congrArg statePair hi.2
      simp only [statePair_pairState, Prod.mk.injEq] at h1 h2
      exact ⟨h1.1, h1.2, h2.1, h2.2⟩
    cases ω₁ with | mk a₁ r₁ => cases r₁ with | mk b₁ r₂ => cases r₂ with | mk c₁ d₁ =>
    cases ω₂ with | mk a₂ r₁' => cases r₁' with | mk b₂ r₂' => cases r₂' with | mk c₂ d₂ =>
    simp only [Prod.mk.injEq]
    refine ⟨funext fun i => (hcoord i).1, funext fun i => (hcoord i).2.1,
            funext fun i => (hcoord i).2.2.1, funext fun i => (hcoord i).2.2.2⟩
  have hH : (pairResamp R).H (quadWord (n := n)) = (pairResamp R).ent :=
    FinDist.ent_map_of_injective (pairResamp R) hinj
  rw [← pairResamp_ent R, ← hH]
  exact hchain.symm

lemma sum_wR_site_le (R : FinDist (Word n × Word n))
    (hEx : ∀ x y, R.p (y, x) = R.p (x, y)) :
    ∑ i : Fin n, wR_site R i ≤ (pairResamp R).H (crossUnion 0) := by
  have hw_le : ∀ i : Fin n, ∀ k : Fin 4,
      (pairResamp R).Hcond (fun ω => crossBit k (quadWord ω i).1 (quadWord ω i).2) (pastQuad i) ≤
      (pairResamp R).Hcond (fun ω => crossUnion k ω i) (fun ω => FinDist.prefMask i.val (crossUnion k ω)) := by
    intro i k
    have hbit : (fun ω : Quad n => crossBit k (quadWord ω i).1 (quadWord ω i).2) =
        (fun ω : Quad n => crossUnion k ω i) := by
      funext ω; fin_cases k <;> simp [quadWord, crossUnion, crossPair, bitOr, crossBit_pairState]
    rw [hbit]
    let φ : (Fin n → Fin 4 × Fin 4) → Word n :=
      fun f j => if j.val < i.val then crossBit k (f j).1 (f j).2 else false
    have hcomp : (fun ω : Quad n => FinDist.prefMask i.val (crossUnion k ω)) =
        fun ω => φ (pastQuad i ω) := by
      funext ω j
      simp only [φ, pastQuad, FinDist.prefMask, quadWord]
      split_ifs
      · fin_cases k <;> simp [crossUnion, crossPair, bitOr, crossBit_pairState]
      · rfl
    rw [hcomp]
    exact FinDist.Hcond_le_Hcond_comp (pairResamp R) _ (pastQuad i) φ
  have hsum_k : ∀ k : Fin 4,
      ∑ i : Fin n, (pairResamp R).Hcond (fun ω => crossBit k (quadWord ω i).1 (quadWord ω i).2) (pastQuad i) ≤
      (pairResamp R).H (crossUnion 0) := by
    intro k
    calc ∑ i : Fin n, (pairResamp R).Hcond (fun ω => crossBit k (quadWord ω i).1 (quadWord ω i).2) (pastQuad i)
        ≤ ∑ i : Fin n, (pairResamp R).Hcond (fun ω => crossUnion k ω i)
            (fun ω => FinDist.prefMask i.val (crossUnion k ω)) :=
          Finset.sum_le_sum fun i _ => hw_le i k
      _ = (pairResamp R).H (crossUnion k) := (FinDist.H_word_chain_rule (pairResamp R) (crossUnion k)).symm
      _ = (pairResamp R).H (crossUnion 0) := by
          unfold FinDist.H; rw [pairResamp_map_crossUnion R hEx k]
  unfold wR_site
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h4 : ∑ k : Fin 4, ∑ i : Fin n,
      (pairResamp R).Hcond (fun ω => crossBit k (quadWord ω i).1 (quadWord ω i).2) (pastQuad i) ≤
      ∑ _k : Fin 4, (pairResamp R).H (crossUnion 0) :=
    Finset.sum_le_sum fun k _ => hsum_k k
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h4
  linarith

lemma sum_L2_site_le (R : FinDist (Word n × Word n))
    (hEx : ∀ x y, R.p (y, x) = R.p (x, y)) :
    ∑ i : Fin n, L2_site R i ≤ (pairUnion R).ent + (pairResamp R).H (crossUnion 0) := by
  unfold L2_site
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith [sum_hR_site R, sum_jR_site R, sum_wR_site_le R hEx]

lemma vR_site_le_uR_site (R : FinDist (Word n × Word n)) (i : Fin n) :
    vR_site R i ≤ uR_site R i := by
  unfold vR_site uR_site
  have hret1 : (pairResamp R).Hcond (fun ω => ω.1 i || ω.2.1 i) (pastRet1 i) =
      R.Hcond (fun p => p.1 i || p.2 i) (pastPair i) := by
    have h1 := FinDist.Hcond_map (pairResamp R) (fun ω => (ω.1, ω.2.1))
      (fun p : Word n × Word n => p.1 i || p.2 i) (pastPair i)
    rw [pairResamp_map_ret1 R] at h1
    exact h1.symm
  rw [← hret1]
  have hcomp : pastRet1 i = fun ω => ((extractPasts i (pastQuad i ω)).1, (extractPasts i (pastQuad i ω)).2.1) :=
    funext (pastRet1_from_pastQuad i)
  rw [hcomp]
  exact FinDist.Hcond_le_Hcond_comp (pairResamp R) (fun ω => ω.1 i || ω.2.1 i) (pastQuad i)
    (fun f => ((extractPasts i f).1, (extractPasts i f).2.1))

/-- Equation (2): `j_R ≤ v_R + 2(h_R - u_R)` for every pair law `R`. -/
lemma jR_site_le_low (R : FinDist (Word n × Word n)) (i : Fin n) :
    jR_site R i ≤ vR_site R i + 2 * (hR_site R i - uR_site R i) := by
  set D := pairResamp R
  let z_bit : Quad n → Bool := fun ω => ω.1 i || ω.2.1 i
  have hsplit : jR_site R i =
      vR_site R i + D.Hcond (fun ω => quadWord ω i) (fun ω => (z_bit ω, pastQuad i ω)) := by
    have h := FinDist.Hcond_split_comp D (fun ω => quadWord ω i)
      (fun p : Fin 4 × Fin 4 => (statePair p.1).1 || (statePair p.1).2) (pastQuad i)
    have hz_pt : ∀ ω : Quad n,
        ((statePair (quadWord ω i).1).1 || (statePair (quadWord ω i).1).2) = z_bit ω := by
      intro ω; simp only [quadWord, z_bit, statePair_pairState]
    have hz1 : (fun ω : Quad n => (statePair (quadWord ω i).1).1 || (statePair (quadWord ω i).1).2) = z_bit :=
      funext hz_pt
    have hz2 : (fun ω : Quad n => ((statePair (quadWord ω i).1).1 || (statePair (quadWord ω i).1).2, pastQuad i ω)) =
        fun ω => (z_bit ω, pastQuad i ω) := funext fun ω => by rw [hz_pt ω]
    rw [hz1, hz2] at h
    exact h
  have hsub : D.Hcond (fun ω => quadWord ω i) (fun ω => (z_bit ω, pastQuad i ω)) ≤
      D.Hcond (fun ω => (quadWord ω i).1) (fun ω => (z_bit ω, pastQuad i ω)) +
      D.Hcond (fun ω => (quadWord ω i).2) (fun ω => (z_bit ω, pastQuad i ω)) :=
    FinDist.Hcond_pair_le D (fun ω => (quadWord ω i).1) (fun ω => (quadWord ω i).2)
      (fun ω => (z_bit ω, pastQuad i ω))
  have h1 : D.Hcond (fun ω => (quadWord ω i).1) (fun ω => (z_bit ω, pastQuad i ω)) ≤
      hR_site R i - uR_site R i := by
    let φ₁ : Bool × (Fin n → Fin 4 × Fin 4) → Bool × (Word n × Word n) :=
      fun p => (p.1, ((extractPasts i p.2).1, (extractPasts i p.2).2.1))
    have hcomp : (fun ω : Quad n => (z_bit ω, pastRet1 i ω)) =
        fun ω => φ₁ (z_bit ω, pastQuad i ω) := by
      funext ω; simp [φ₁, pastRet1_from_pastQuad]
    have hdrop : D.Hcond (fun ω => (quadWord ω i).1) (fun ω => (z_bit ω, pastQuad i ω)) ≤
        D.Hcond (fun ω => (quadWord ω i).1) (fun ω => (z_bit ω, pastRet1 i ω)) := by
      rw [hcomp]
      exact FinDist.Hcond_le_Hcond_comp D (fun ω => (quadWord ω i).1)
        (fun ω => (z_bit ω, pastQuad i ω)) φ₁
    have hmap : D.Hcond (fun ω => (quadWord ω i).1) (fun ω => (z_bit ω, pastRet1 i ω)) =
        R.Hcond (fun p => pairState (p.1 i) (p.2 i)) (fun p => (p.1 i || p.2 i, pastPair i p)) := by
      have hm := FinDist.Hcond_map D (fun ω => (ω.1, ω.2.1))
        (fun p : Word n × Word n => pairState (p.1 i) (p.2 i))
        (fun p : Word n × Word n => (p.1 i || p.2 i, pastPair i p))
      rw [pairResamp_map_ret1 R] at hm
      exact hm.symm
    have hsp := FinDist.Hcond_split_comp R (fun p => pairState (p.1 i) (p.2 i))
      (fun s : Fin 4 => (statePair s).1 || (statePair s).2) (pastPair i)
    have hsp' : hR_site R i = uR_site R i +
        R.Hcond (fun p => pairState (p.1 i) (p.2 i)) (fun p => (p.1 i || p.2 i, pastPair i p)) := by
      simpa [hR_site, uR_site, statePair_pairState] using hsp
    linarith
  have h2 : D.Hcond (fun ω => (quadWord ω i).2) (fun ω => (z_bit ω, pastQuad i ω)) ≤
      hR_site R i - uR_site R i := by
    let z_bit2 : Quad n → Bool := fun ω => ω.2.2.1 i || ω.2.2.2 i
    have hz_eq : D.Hcond (fun ω => (quadWord ω i).2) (fun ω => (z_bit ω, pastQuad i ω)) =
        D.Hcond (fun ω => (quadWord ω i).2) (fun ω => (z_bit2 ω, pastQuad i ω)) := by
      have hmap_eq : ∀ {α : Type} [Fintype α] [DecidableEq α] (g₁ g₂ : Quad n → α),
          (∀ ω, 0 < D.p ω → g₁ ω = g₂ ω) → D.map g₁ = D.map g₂ := by
        intro α _ _ g₁ g₂ h; ext a; simp only [FinDist.map]
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases hp : D.p ω = 0
        · simp [hp]
        · have hpos : 0 < D.p ω := lt_of_le_of_ne (D.nonneg ω) (Ne.symm hp)
          rw [h ω hpos]
      have hzz : ∀ ω, 0 < D.p ω → z_bit ω = z_bit2 ω := fun ω hω =>
        congrFun (pairResamp_support_compat R hω) i
      have hm1 : D.map (fun ω : Quad n => ((quadWord ω i).2, (z_bit ω, pastQuad i ω))) =
          D.map (fun ω : Quad n => ((quadWord ω i).2, (z_bit2 ω, pastQuad i ω))) :=
        hmap_eq (fun ω => ((quadWord ω i).2, (z_bit ω, pastQuad i ω)))
                (fun ω => ((quadWord ω i).2, (z_bit2 ω, pastQuad i ω)))
                (fun ω hω => congrArg (fun b => ((quadWord ω i).2, (b, pastQuad i ω))) (hzz ω hω))
      have hm2 : D.map (fun ω : Quad n => (z_bit ω, pastQuad i ω)) =
          D.map (fun ω : Quad n => (z_bit2 ω, pastQuad i ω)) :=
        hmap_eq (fun ω => (z_bit ω, pastQuad i ω)) (fun ω => (z_bit2 ω, pastQuad i ω))
                (fun ω hω => congrArg (fun b => (b, pastQuad i ω)) (hzz ω hω))
      unfold FinDist.Hcond FinDist.H
      dsimp only
      rw [hm1, hm2]
    rw [hz_eq]
    let φ₂ : Bool × (Fin n → Fin 4 × Fin 4) → Bool × (Word n × Word n) :=
      fun p => (p.1, ((extractPasts i p.2).2.2.1, (extractPasts i p.2).2.2.2))
    have hcomp : (fun ω : Quad n => (z_bit2 ω, pastRet2 i ω)) =
        fun ω => φ₂ (z_bit2 ω, pastQuad i ω) := by
      funext ω; simp [φ₂, pastRet2_from_pastQuad]
    have hdrop : D.Hcond (fun ω => (quadWord ω i).2) (fun ω => (z_bit2 ω, pastQuad i ω)) ≤
        D.Hcond (fun ω => (quadWord ω i).2) (fun ω => (z_bit2 ω, pastRet2 i ω)) := by
      rw [hcomp]
      exact FinDist.Hcond_le_Hcond_comp D (fun ω => (quadWord ω i).2)
        (fun ω => (z_bit2 ω, pastQuad i ω)) φ₂
    have hmap : D.Hcond (fun ω => (quadWord ω i).2) (fun ω => (z_bit2 ω, pastRet2 i ω)) =
        R.Hcond (fun p => pairState (p.1 i) (p.2 i)) (fun p => (p.1 i || p.2 i, pastPair i p)) := by
      have hm := FinDist.Hcond_map D (fun ω => (ω.2.2.1, ω.2.2.2))
        (fun p : Word n × Word n => pairState (p.1 i) (p.2 i))
        (fun p : Word n × Word n => (p.1 i || p.2 i, pastPair i p))
      rw [pairResamp_map_ret2 R] at hm
      exact hm.symm
    have hsp := FinDist.Hcond_split_comp R (fun p => pairState (p.1 i) (p.2 i))
      (fun s : Fin 4 => (statePair s).1 || (statePair s).2) (pastPair i)
    have hsp' : hR_site R i = uR_site R i +
        R.Hcond (fun p => pairState (p.1 i) (p.2 i)) (fun p => (p.1 i || p.2 i, pastPair i p)) := by
      simpa [hR_site, uR_site, statePair_pairState] using hsp
    linarith
  linarith

lemma condDist_pairResamp_compat (R : FinDist (Word n × Word n)) (i : Fin n)
    (y : Fin n → Fin 4 × Fin 4) (hy : 0 < ((pairResamp R).map (pastQuad i)).p y) :
    ∀ p : Fin 4 × Fin 4, isCompat p.1 p.2 = false →
      (FinDist.condDist (pairResamp R) (fun ω => quadWord ω i) (pastQuad i) y hy).p p = 0 := by
  intro p hnc
  simp only [FinDist.condDist, FinDist.map]
  suffices hnum : (∑ ω : Quad n, if (quadWord ω i, pastQuad i ω) = (p, y) then (pairResamp R).p ω else 0) = 0 by
    rw [hnum, zero_div]
  refine Finset.sum_eq_zero fun ω _ => ?_
  split_ifs with heq
  · by_cases hDp : (pairResamp R).p ω = 0
    · exact hDp
    · exfalso
      have hpos : 0 < (pairResamp R).p ω := lt_of_le_of_ne ((pairResamp R).nonneg ω) (Ne.symm hDp)
      have hcompat_w := congrFun (pairResamp_support_compat R hpos) i
      have hp_eq : quadWord ω i = p := (Prod.mk.inj heq).1
      rw [← hp_eq] at hnc
      have ht : isCompat (quadWord ω i).1 (quadWord ω i).2 = true :=
        (isCompat_pairState (ω.1 i) (ω.2.1 i) (ω.2.2.1 i) (ω.2.2.2 i)).mpr hcompat_w
      rw [ht] at hnc; exact Bool.noConfusion hnc
  · rfl

lemma wR_site_eq_sum_W_table (R : FinDist (Word n × Word n)) (i : Fin n) :
    wR_site R i = ∑ y : Fin n → Fin 4 × Fin 4,
      if hy : 0 < ((pairResamp R).map (pastQuad i)).p y then
        ((pairResamp R).map (pastQuad i)).p y *
          W_table (FinDist.condDist (pairResamp R) (fun ω => quadWord ω i) (pastQuad i) y hy)
      else 0 := by
  unfold wR_site W_table
  have hk : ∀ k : Fin 4,
      (pairResamp R).Hcond (fun ω => crossBit k (quadWord ω i).1 (quadWord ω i).2) (pastQuad i) =
      ∑ y : Fin n → Fin 4 × Fin 4,
        if hy : 0 < ((pairResamp R).map (pastQuad i)).p y then
          ((pairResamp R).map (pastQuad i)).p y *
            (FinDist.condDist (pairResamp R) (fun ω => quadWord ω i) (pastQuad i) y hy).H
              (fun p => crossBit k p.1 p.2)
        else 0 := by
    intro k
    rw [FinDist.Hcond_eq_sum_condDist]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs with hy
    · congr 1
      unfold FinDist.H
      congr 1
      exact (condDist_map_eq (pairResamp R) (fun ω => quadWord ω i) (pastQuad i)
        (fun p => crossBit k p.1 p.2) y hy).symm
    · rfl
  simp_rw [hk]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs with hy
  · rw [← Finset.mul_sum]; ring
  · simp

lemma vR_site_eq_sum_binEnt_zero (R : FinDist (Word n × Word n)) (i : Fin n) :
    vR_site R i = ∑ y : Fin n → Fin 4 × Fin 4,
      if hy : 0 < ((pairResamp R).map (pastQuad i)).p y then
        ((pairResamp R).map (pastQuad i)).p y *
          binEnt ((FinDist.condDist (pairResamp R) (fun ω => quadWord ω i) (pastQuad i) y hy).p (0, 0))
      else 0 := by
  unfold vR_site
  rw [FinDist.Hcond_eq_sum_condDist]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs with hy
  · congr 1
    rw [FinDist.ent_bool]
    congr 1
    have hmap := condDist_map_eq (pairResamp R) (fun ω => quadWord ω i) (pastQuad i)
      (fun p : Fin 4 × Fin 4 => (statePair p.1).1 || (statePair p.1).2) y hy
    have hf : (fun ω : Quad n => (statePair (quadWord ω i).1).1 || (statePair (quadWord ω i).1).2) =
        fun ω => ω.1 i || ω.2.1 i := by funext ω; simp [quadWord, statePair_pairState]
    have hdist : FinDist.condDist (pairResamp R) (fun ω => ω.1 i || ω.2.1 i) (pastQuad i) y hy =
        (FinDist.condDist (pairResamp R) (fun ω => quadWord ω i) (pastQuad i) y hy).map
          (fun p => (statePair p.1).1 || (statePair p.1).2) := by
      have h1 : FinDist.condDist (pairResamp R) (fun ω => ω.1 i || ω.2.1 i) (pastQuad i) y hy =
          FinDist.condDist (pairResamp R)
            (fun ω => (statePair (quadWord ω i).1).1 || (statePair (quadWord ω i).1).2) (pastQuad i) y hy := by
        ext b; simp only [FinDist.condDist, FinDist.map]
        congr 1; refine Finset.sum_congr rfl fun ω _ => ?_
        have hEq : ((ω.1 i || ω.2.1 i, pastQuad i ω) = (b, y)) ↔
            (((statePair (quadWord ω i).1).1 || (statePair (quadWord ω i).1).2, pastQuad i ω) = (b, y)) := by
          rw [congrFun hf ω]
        exact if_congr hEq rfl rfl
      exact h1.trans hmap.symm
    rw [hdist]
    simp only [FinDist.map, Fintype.sum_prod_type]
    have hcompat := condDist_pairResamp_compat R i y hy
    have hz : ∀ a b : Fin 4, isCompat a b = false →
        (FinDist.condDist (pairResamp R) (fun ω => quadWord ω i) (pastQuad i) y hy).p (a, b) = 0 :=
      fun a b h => hcompat (a, b) h
    simp [Fin.sum_univ_four, statePair, hz 0 1 (by decide), hz 0 2 (by decide), hz 0 3 (by decide)]
  · rfl

lemma wR_site_ge_three_quarters_vR_site (R : FinDist (Word n × Word n)) (i : Fin n) :
    (3 / 4 : ℝ) * vR_site R i ≤ wR_site R i := by
  rw [vR_site_eq_sum_binEnt_zero, wR_site_eq_sum_W_table, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  split_ifs with hy
  · have hW := W_table_ge_three_quarters_binEnt _ (condDist_pairResamp_compat R i y hy)
    have hmul := mul_le_mul_of_nonneg_left hW hy.le
    linarith
  · simp

lemma L2_site_ge_seven_quarters_uR_site (R : FinDist (Word n × Word n)) (i : Fin n) :
    (7 / 4 : ℝ) * uR_site R i ≤ L2_site R i := by
  unfold L2_site
  linarith [jR_site_le_low R i, wR_site_ge_three_quarters_vR_site R i, vR_site_le_uR_site R i]

/-! ### Stage-1 and Stage-2 Specialization for `μ : FinDist (Word n)` -/

/-- Stage-1 resampling distribution `D₁ = pairResamp (μ × μ)`. -/
noncomputable def stage1Dist (μ : FinDist (Word n)) : FinDist (Quad n) :=
  pairResamp (μ.prod μ)

/-- Exchangeable selected cross-pair `P = (X₁, X₂)` from Stage 1. -/
noncomputable def selectedPair (μ : FinDist (Word n)) : FinDist (Word n × Word n) :=
  (stage1Dist μ).map (crossPair 0)

/-- Stage-2 resampling distribution `D₂ = pairResamp P`. -/
noncomputable def stage2Dist (μ : FinDist (Word n)) : FinDist (Quad n) :=
  pairResamp (selectedPair μ)

lemma prod_exch (μ : FinDist (Word n)) (x y : Word n) :
    (μ.prod μ).p (y, x) = (μ.prod μ).p (x, y) := by
  simp only [FinDist.prod]; ring

lemma selectedPair_exch (μ : FinDist (Word n)) (x y : Word n) :
    (selectedPair μ).p (y, x) = (selectedPair μ).p (x, y) :=
  crossPair_exch (μ.prod μ) x y

lemma pairUnion_selectedPair (μ : FinDist (Word n)) :
    pairUnion (selectedPair μ) = (stage1Dist μ).map (crossUnion 0) := by
  unfold pairUnion selectedPair
  rw [FinDist.map_comp]; rfl

/-- Single-arm conditional bit entropy `e_i = H(X_i | X_{<i})`. -/
noncomputable def e_site (μ : FinDist (Word n)) (i : Fin n) : ℝ :=
  μ.Hcond (fun x => x i) (FinDist.prefMask i.val)

lemma sum_e_site (μ : FinDist (Word n)) : ∑ i : Fin n, e_site μ i = μ.ent := by
  have h := FinDist.H_word_chain_rule μ (id : Word n → Word n)
  simpa [e_site, FinDist.H, FinDist.map_id] using h.symm

lemma hR_site_prod (μ : FinDist (Word n)) (i : Fin n) :
    hR_site (μ.prod μ) i = 2 * e_site μ i := by
  unfold hR_site e_site
  have heq_joint : (μ.prod μ).H (fun p => (pairState (p.1 i) (p.2 i), pastPair i p)) =
      2 * μ.H (fun x => (x i, FinDist.prefMask i.val x)) := by
    let e : (Fin 4 × (Word n × Word n)) ≃ (Bool × Word n) × (Bool × Word n) :=
      { toFun := fun q => (((statePair q.1).1, q.2.1), ((statePair q.1).2, q.2.2))
        invFun := fun q => (pairState q.1.1 q.2.1, (q.1.2, q.2.2))
        left_inv := fun ⟨s, a, b⟩ => by
          simp only [Prod.mk.injEq, and_true]; exact pairStateEquiv.right_inv s
        right_inv := fun ⟨⟨a₁, w₁⟩, ⟨a₂, w₂⟩⟩ => by simp [statePair_pairState] }
    have hcomp : (fun p : Word n × Word n => e (pairState (p.1 i) (p.2 i), pastPair i p)) =
        fun p => ((p.1 i, FinDist.prefMask i.val p.1), (p.2 i, FinDist.prefMask i.val p.2)) := by
      funext p; simp [e, pastPair, statePair_pairState]
    rw [← FinDist.H_eq_of_equiv (μ.prod μ) _ e, hcomp]
    have hprod_map : (μ.prod μ).map (fun p => ((p.1 i, FinDist.prefMask i.val p.1),
        (p.2 i, FinDist.prefMask i.val p.2))) =
        (μ.map (fun x => (x i, FinDist.prefMask i.val x))).prod
          (μ.map (fun x => (x i, FinDist.prefMask i.val x))) := by
      ext ⟨a, b⟩; simp only [FinDist.map, FinDist.prod, Fintype.sum_prod_type]
      have hfac : ∀ x y : Word n,
          (if ((x i, FinDist.prefMask i.val x), (y i, FinDist.prefMask i.val y)) = (a, b) then μ.p x * μ.p y else 0) =
          (if (x i, FinDist.prefMask i.val x) = a then μ.p x else 0) *
          (if (y i, FinDist.prefMask i.val y) = b then μ.p y else 0) := by
        intro x y; by_cases h1 : (x i, FinDist.prefMask i.val x) = a <;>
          by_cases h2 : (y i, FinDist.prefMask i.val y) = b <;> simp [h1, h2]
      simp_rw [hfac, ← Finset.mul_sum, ← Finset.sum_mul]
    unfold FinDist.H; rw [hprod_map, FinDist.ent_prod]; ring
  have heq_past : (μ.prod μ).H (pastPair i) = 2 * μ.H (FinDist.prefMask i.val) := by
    have hprod_map : (μ.prod μ).map (pastPair i) =
        (μ.map (FinDist.prefMask i.val)).prod (μ.map (FinDist.prefMask i.val)) := by
      ext ⟨a, b⟩; simp only [FinDist.map, FinDist.prod, Fintype.sum_prod_type]
      have hfac : ∀ x y : Word n,
          (if pastPair i (x, y) = (a, b) then μ.p x * μ.p y else 0) =
          (if FinDist.prefMask i.val x = a then μ.p x else 0) *
          (if FinDist.prefMask i.val y = b then μ.p y else 0) := by
        intro x y; unfold pastPair; by_cases h1 : FinDist.prefMask i.val x = a <;>
          by_cases h2 : FinDist.prefMask i.val y = b <;> simp [h1, h2]
      simp_rw [hfac, ← Finset.mul_sum, ← Finset.sum_mul]
    unfold FinDist.H; rw [hprod_map, FinDist.ent_prod]; ring
  unfold FinDist.Hcond; linarith

/-- Conditioning on `pastQuad` reduces entropy compared to the projected pair past: `w₁ ≤ u₂`. -/
lemma w1_site_le_u2_site (μ : FinDist (Word n)) (i : Fin n) :
    wR_site (μ.prod μ) i ≤ uR_site (selectedPair μ) i := by
  have hk : ∀ k : Fin 4,
      (stage1Dist μ).Hcond (fun ω => crossBit k (quadWord ω i).1 (quadWord ω i).2) (pastQuad i) ≤
      uR_site (selectedPair μ) i := by
    intro k
    have hbit : (fun ω : Quad n => crossBit k (quadWord ω i).1 (quadWord ω i).2) =
        (fun ω : Quad n => (crossPair k ω).1 i || (crossPair k ω).2 i) := by
      funext ω; fin_cases k <;> simp [quadWord, crossPair, crossBit_pairState]
    rw [hbit]
    have hdrop : (stage1Dist μ).Hcond (fun ω => (crossPair k ω).1 i || (crossPair k ω).2 i) (pastQuad i) ≤
        (stage1Dist μ).Hcond (fun ω => (crossPair k ω).1 i || (crossPair k ω).2 i)
          (fun ω => pastPair i (crossPair k ω)) := by
      have hcomp : (fun ω : Quad n => pastPair i (crossPair k ω)) =
          fun ω => crossPair k (extractPasts i (pastQuad i ω)) :=
        funext (pastCrossPair_from_pastQuad k i)
      rw [hcomp]
      exact FinDist.Hcond_le_Hcond_comp (stage1Dist μ)
        (fun ω => (crossPair k ω).1 i || (crossPair k ω).2 i) (pastQuad i)
        (fun f => crossPair k (extractPasts i f))
    have hmap : (stage1Dist μ).Hcond (fun ω => (crossPair k ω).1 i || (crossPair k ω).2 i)
        (fun ω => pastPair i (crossPair k ω)) = uR_site (selectedPair μ) i := by
      have hm := FinDist.Hcond_map (stage1Dist μ) (crossPair k)
        (fun p : Word n × Word n => p.1 i || p.2 i) (pastPair i)
      change ((stage1Dist μ).map (crossPair k)).Hcond (fun p => p.1 i || p.2 i) (pastPair i) = _ at hm
      rw [stage1Dist, pairResamp_map_crossPair (μ.prod μ) (prod_exch μ) k] at hm
      exact hm.symm
    linarith
  unfold wR_site
  have hsum : ∑ k : Fin 4,
      (stage1Dist μ).Hcond (fun ω => crossBit k (quadWord ω i).1 (quadWord ω i).2) (pastQuad i) ≤
      ∑ _k : Fin 4, uR_site (selectedPair μ) i := Finset.sum_le_sum fun k _ => hk k
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hsum
  change (1 / 4 : ℝ) * ∑ k : Fin 4,
    (stage1Dist μ).Hcond (fun ω => crossBit k (quadWord ω i).1 (quadWord ω i).2) (pastQuad i) ≤ _
  linarith

/-- Equation (5): `L_2 ≥ (7/4) w₁`. -/
lemma L2_site_ge_seven_quarters_w1 (μ : FinDist (Word n)) (i : Fin n) :
    (7 / 4 : ℝ) * wR_site (μ.prod μ) i ≤ L2_site (selectedPair μ) i := by
  linarith [L2_site_ge_seven_quarters_uR_site (selectedPair μ) i, w1_site_le_u2_site μ i]

/-- Two-stage site score `S_i = (1 - 2α) w₁ + α L₂ - b j₁ + (3b - 1) e₁` (Equation (3)). -/
noncomputable def S_site_v4 (μ : FinDist (Word n)) (i : Fin n) : ℝ :=
  (1 - 2 * alpha_v4) * wR_site (μ.prod μ) i +
  alpha_v4 * L2_site (selectedPair μ) i -
  b_v4 * jR_site (μ.prod μ) i +
  (3 * b_v4 - 1) * e_site μ i

/-- Master word accounting (Section 2):
`∑ i, S_site_v4 μ i ≤ (1 - α) H(U) + α H(V) + b H(Z) - (1 + b) H(X)`. -/
theorem two_stage_sum_S_le (μ : FinDist (Word n)) :
    ∑ i : Fin n, S_site_v4 μ i ≤
      (1 - alpha_v4) * (stage1Dist μ).H (crossUnion 0) +
      alpha_v4 * (stage2Dist μ).H (crossUnion 0) +
      b_v4 * (pairUnion (μ.prod μ)).ent -
      (1 + b_v4) * μ.ent := by
  have hw := sum_wR_site_le (μ.prod μ) (prod_exch μ)
  have hL2 := sum_L2_site_le (selectedPair μ) (selectedPair_exch μ)
  rw [pairUnion_selectedPair μ] at hL2
  have hj := sum_jR_site (μ.prod μ)
  rw [FinDist.ent_prod] at hj
  have he := sum_e_site μ
  have h1m2a : (0 : ℝ) ≤ 1 - 2 * alpha_v4 := by norm_num [alpha_v4]
  have ha : (0 : ℝ) ≤ alpha_v4 := by norm_num [alpha_v4]
  have hmw : (1 - 2 * alpha_v4) * ∑ i : Fin n, wR_site (μ.prod μ) i ≤
      (1 - 2 * alpha_v4) * (stage1Dist μ).H (crossUnion 0) :=
    mul_le_mul_of_nonneg_left hw h1m2a
  have hmL2 : alpha_v4 * ∑ i : Fin n, L2_site (selectedPair μ) i ≤
      alpha_v4 * ((stage1Dist μ).H (crossUnion 0) + (stage2Dist μ).H (crossUnion 0)) :=
    mul_le_mul_of_nonneg_left hL2 ha
  unfold S_site_v4
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hj, he]
  linarith

/-- Low-entropy linear lower bound (Section 3):
`(b + (3/4) c_L) u₁ - (1 + b) e₁ ≤ S_site_v4 μ i`. -/
lemma S_site_v4_ge_low_linear (μ : FinDist (Word n)) (i : Fin n) :
    (b_v4 + (3 / 4 : ℝ) * cL_v4) * uR_site (μ.prod μ) i - (1 + b_v4) * e_site μ i ≤
      S_site_v4 μ i := by
  have hL2 := L2_site_ge_seven_quarters_w1 μ i
  have hj := jR_site_le_low (μ.prod μ) i
  rw [hR_site_prod μ i] at hj
  have hw := wR_site_ge_three_quarters_vR_site (μ.prod μ) i
  have hv := vR_site_le_uR_site (μ.prod μ) i
  unfold S_site_v4 cL_v4 b_v4 alpha_v4 at *
  linarith

/-! ### Single-Return Forecasts (`omitForecast`, `e_site`, `uR_site (μ.prod μ)`) -/

noncomputable def pastDist (μ : FinDist (Word n)) (i : Fin n) : FinDist (Word n) :=
  μ.map (FinDist.prefMask i.val)

noncomputable def omitForecast (μ : FinDist (Word n)) (i : Fin n) (p : Word n) : ℝ :=
  if hp : 0 < (pastDist μ i).p p then
    (FinDist.condDist μ (fun x => x i) (FinDist.prefMask i.val) p hp).p false
  else 0

lemma omitForecast_nonneg (μ : FinDist (Word n)) (i : Fin n) (p : Word n) :
    0 ≤ omitForecast μ i p := by
  unfold omitForecast; split_ifs with hp
  · exact (FinDist.condDist _ _ _ _ hp).nonneg false
  · exact le_rfl

lemma omitForecast_le_one (μ : FinDist (Word n)) (i : Fin n) (p : Word n) :
    omitForecast μ i p ≤ 1 := by
  unfold omitForecast; split_ifs with hp
  · have hsum := (FinDist.condDist μ (fun x => x i) (FinDist.prefMask i.val) p hp).sum_eq_one
    rw [Fintype.sum_bool] at hsum
    linarith [(FinDist.condDist μ (fun x => x i) (FinDist.prefMask i.val) p hp).nonneg true]
  · norm_num

lemma mean_omitForecast (μ : FinDist (Word n)) (i : Fin n) :
    ∑ p : Word n, (pastDist μ i).p p * omitForecast μ i p = (μ.map (fun x => x i)).p false := by
  have hterm : ∀ p : Word n, (pastDist μ i).p p * omitForecast μ i p =
      (μ.map (fun x => (x i, FinDist.prefMask i.val x))).p (false, p) := by
    intro p; unfold omitForecast
    split_ifs with hp
    · simp only [FinDist.condDist]; exact mul_div_cancel₀ _ hp.ne'
    · have hp0 : (pastDist μ i).p p = 0 := le_antisymm (le_of_not_gt hp) ((pastDist μ i).nonneg p)
      rw [hp0, zero_mul]; symm
      have hle : (μ.map (fun x => (x i, FinDist.prefMask i.val x))).p (false, p) ≤ (pastDist μ i).p p := by
        simp only [FinDist.map, pastDist]
        refine Finset.sum_le_sum fun x _ => ?_
        by_cases hx : FinDist.prefMask i.val x = p
        · by_cases hxi : x i = false
          · simp [hx, hxi]
          · simp [hx, hxi, μ.nonneg x]
        · simp [hx]
      linarith [(μ.map (fun x => (x i, FinDist.prefMask i.val x))).nonneg (false, p)]
  simp_rw [hterm]
  simp only [FinDist.map]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h1 : ∀ p : Word n, (if (x i, FinDist.prefMask i.val x) = (false, p) then μ.p x else 0) =
      if p = FinDist.prefMask i.val x then (if x i = false then μ.p x else 0) else 0 := fun p => by
    simp only [Prod.mk.injEq]; by_cases h : p = FinDist.prefMask i.val x
    · subst h; simp
    · have h' : ¬ FinDist.prefMask i.val x = p := fun he => h he.symm
      simp [h, h']
  simp_rw [h1]; simp

lemma e_site_eq_sum_binEnt (μ : FinDist (Word n)) (i : Fin n) :
    e_site μ i = ∑ p : Word n, (pastDist μ i).p p * binEnt (omitForecast μ i p) := by
  unfold e_site
  rw [FinDist.Hcond_eq_sum_condDist]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold omitForecast pastDist
  split_ifs with hp
  · rw [FinDist.ent_bool]
  · have hp0 : (μ.map (FinDist.prefMask i.val)).p p = 0 :=
      le_antisymm (le_of_not_gt hp) ((μ.map (FinDist.prefMask i.val)).nonneg p)
    rw [hp0, zero_mul]

lemma uR_site_prod_eq_sum_binEnt (μ : FinDist (Word n)) (i : Fin n) :
    uR_site (μ.prod μ) i =
      ∑ p₁ : Word n, ∑ p₂ : Word n,
        (pastDist μ i).p p₁ * (pastDist μ i).p p₂ *
          binEnt (omitForecast μ i p₁ * omitForecast μ i p₂) := by
  unfold uR_site
  rw [FinDist.Hcond_eq_sum_condDist, Fintype.sum_prod_type]
  have hmarg : ∀ p₁ p₂ : Word n,
      ((μ.prod μ).map (pastPair i)).p (p₁, p₂) = (pastDist μ i).p p₁ * (pastDist μ i).p p₂ := by
    intro p₁ p₂; simp only [FinDist.map, FinDist.prod, pastDist, Fintype.sum_prod_type]
    have hfac : ∀ x y : Word n,
        (if pastPair i (x, y) = (p₁, p₂) then μ.p x * μ.p y else 0) =
        (if FinDist.prefMask i.val x = p₁ then μ.p x else 0) *
        (if FinDist.prefMask i.val y = p₂ then μ.p y else 0) := fun x y => by
      unfold pastPair
      by_cases h1 : FinDist.prefMask i.val x = p₁ <;> by_cases h2 : FinDist.prefMask i.val y = p₂ <;> simp [h1, h2]
    simp_rw [hfac, ← Finset.mul_sum, ← Finset.sum_mul]
  refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
  split_ifs with hp
  · rw [hmarg p₁ p₂, FinDist.ent_bool]
    congr 1; congr 1
    have hp1 : 0 < (pastDist μ i).p p₁ := by
      rw [hmarg] at hp; by_contra h0
      have : (pastDist μ i).p p₁ = 0 := le_antisymm (le_of_not_gt h0) ((pastDist μ i).nonneg p₁)
      rw [this, zero_mul] at hp; exact lt_irrefl 0 hp
    have hp2 : 0 < (pastDist μ i).p p₂ := by
      rw [hmarg] at hp; by_contra h0
      have : (pastDist μ i).p p₂ = 0 := le_antisymm (le_of_not_gt h0) ((pastDist μ i).nonneg p₂)
      rw [this, mul_zero] at hp; exact lt_irrefl 0 hp
    simp only [FinDist.condDist, omitForecast, hp1, hp2, ↓reduceDIte, hmarg p₁ p₂]
    have hnum : ((μ.prod μ).map (fun q => (q.1 i || q.2 i, pastPair i q))).p (false, (p₁, p₂)) =
        (μ.map (fun x => (x i, FinDist.prefMask i.val x))).p (false, p₁) *
        (μ.map (fun x => (x i, FinDist.prefMask i.val x))).p (false, p₂) := by
      simp only [FinDist.map, FinDist.prod, Fintype.sum_prod_type]
      have hfac : ∀ x y : Word n,
          (if (x i || y i, pastPair i (x, y)) = (false, (p₁, p₂)) then μ.p x * μ.p y else 0) =
          (if (x i, FinDist.prefMask i.val x) = (false, p₁) then μ.p x else 0) *
          (if (y i, FinDist.prefMask i.val y) = (false, p₂) then μ.p y else 0) := fun x y => by
        unfold pastPair
        simp only [Prod.mk.injEq, Bool.or_eq_false_iff]
        by_cases h1 : x i = false ∧ FinDist.prefMask i.val x = p₁
        · by_cases h2 : y i = false ∧ FinDist.prefMask i.val y = p₂
          · simp [h1, h2]
          · simp [h1, h2]
        · by_cases h2 : y i = false ∧ FinDist.prefMask i.val y = p₂
          · simp [h1, h2]
          · simp [h1, h2]; intro hx _ hpx _; exact absurd ⟨hx, hpx⟩ h1
      simp_rw [hfac, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hnum]
    unfold pastDist at hp1 hp2 ⊢
    field_simp [hp1.ne', hp2.ne']
  · have hp0 : (pastDist μ i).p p₁ * (pastDist μ i).p p₂ = 0 := by
      rw [← hmarg p₁ p₂]
      exact le_antisymm (le_of_not_gt hp) (((μ.prod μ).map (pastPair i)).nonneg (p₁, p₂))
    rw [hp0, zero_mul]

end GenericPair

end C6V4
