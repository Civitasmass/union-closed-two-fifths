/-
Copyright (c) 2026 Jing Qian. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import C6V4.TwoExponent

/-!
# Pure-Kernel Soundness of the `v4` Band Checker (`C6V4.BandVerify`)

Proves `bandV4_sound`: if `checkBandV4 logTab4096 B = true`, then for every binary
word law `μ` with coordinate omission probability `≥ s_v4` and site entropy `e_site μ i`
in `[B.lo / TICKS_V4, B.hi / TICKS_V4]`, the site score satisfies
`delta_v4 * e_site μ i ≤ S_site_v4 μ i`.

Pure-kernel soundness proof; no unverified axioms, floating-point arithmetic, or option overrides.
The untrusted proposal oracles (`upperExpInt`, `proposeStep`, `mkPenTab32`) are
never unfolded in any proof.
-/

@[expose] public section

open scoped BigOperators

namespace C6V4

/-! ### 1. Basic Arithmetic, Array, and Loop Helpers -/

lemma if_not_false_eq_true {c b : Bool} (h : (if !c then false else b) = true) :
    c = true ∧ b = true := by
  cases c <;> simp at h ⊢; exact h

lemma if_else_false_eq_true {c b : Bool} (h : (if c then b else false) = true) :
    c = true ∧ b = true := by
  cases c <;> simp at h ⊢; exact h

lemma if_then_true_eq_true_dec {c b : Bool} (h : (if c then true else b) = true) :
    (c || decide (b = true)) = true := by
  cases c <;> simp at h ⊢; exact h

lemma getElem!_map {α β : Type*} [Inhabited α] [Inhabited β] (a : Array α) (f : α → β)
    {i : ℕ} (hi : i < a.size) : (a.map f)[i]! = f (a[i]!) := by
  have hi' : i < (a.map f).size := by simpa using hi
  rw [getElem!_pos (a.map f) i hi', getElem!_pos a i hi, Array.getElem_map]

lemma getElem!_ofFn {α : Type*} [Inhabited α] {n : ℕ} (f : Fin n → α)
    {i : ℕ} (hi : i < n) : (Array.ofFn f)[i]! = f ⟨i, hi⟩ := by
  have hi' : i < (Array.ofFn f).size := by simpa using hi
  rw [getElem!_pos (Array.ofFn f) i hi', Array.getElem_ofFn]

lemma ceildivNat_ge_div {a b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (ceildivNat a b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [div_le_iff₀ hbR]
  unfold ceildivNat
  have hnat : a ≤ (a + b - 1) / b * b := by
    have hdiv := Nat.div_add_mod (a + b - 1) b
    have hmod := Nat.mod_lt (a + b - 1) hb
    rw [Nat.mul_comm] at hdiv
    omega
  exact_mod_cast hnat

lemma ceildivNat_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : 0 < ceildivNat a b := by
  unfold ceildivNat
  exact Nat.div_pos (by omega) hb

lemma ceildivInt_ge_div {a : ℤ} {b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (ceildivInt a b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [div_le_iff₀ hbR]
  unfold ceildivInt
  have hbZ : (0 : ℤ) < (b : ℤ) := Int.natCast_pos.mpr hb
  have hdiv := Int.mul_ediv_add_emod (a + (b : ℤ) - 1) (b : ℤ)
  have hmod := Int.emod_lt_of_pos (a + (b : ℤ) - 1) hbZ
  have hint : a ≤ (a + (b : ℤ) - 1) / (b : ℤ) * (b : ℤ) := by linarith
  exact_mod_cast hint

lemma allNatAux_spec (P : ℕ → Bool) (n : ℕ) :
    ∀ (fuel i : ℕ), allNatAux P n fuel i = true →
      ∀ j, i ≤ j → j < min n (i + fuel) → P j = true
  | 0, i, _, j, hij, hj => by omega
  | fuel + 1, i, h, j, hij, hj => by
    unfold allNatAux at h
    have hin : i < n := by omega
    simp only [hin, ↓reduceIte] at h
    cases hPi : P i
    · simp [hPi] at h
    · simp only [hPi, ↓reduceIte] at h
      by_cases hji : j = i
      · subst hji; exact hPi
      · exact allNatAux_spec P n fuel (i + 1) h j (by omega) (by omega)

lemma allNat_spec {n : ℕ} {P : ℕ → Bool} (h : allNat n P = true) :
    ∀ i, i < n → P i = true := by
  intro i hi
  exact allNatAux_spec P n n 0 h i (Nat.zero_le i) (by omega)

lemma allRange_spec {lo hi : ℕ} {P : ℕ → Bool} (h : allRange lo hi P = true) :
    ∀ j, lo ≤ j → j < hi → P j = true := by
  intro j hlo hj
  exact allNatAux_spec P hi (hi - lo) lo h j hlo (by omega)

lemma triIdx_lt {K i j : ℕ} (hij : i ≤ j) (hj : j < K) :
    triIdx K i j < K * (K + 1) / 2 := by
  unfold triIdx
  have h2 : 2 * (i * (i - 1) / 2) = i * (i - 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_pred_self i).two_dvd
  have h2K : 2 * (K * (K + 1) / 2) = K * (K + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self K).two_dvd
  have hsub : i * (i - 1) / 2 ≤ i * K := by
    have : i * (i - 1) ≤ 2 * (i * K) := by
      have hiK : i ≤ K := by omega
      have h1 : i - 1 ≤ K := by omega
      have h2' : i * (i - 1) ≤ i * K := Nat.mul_le_mul_left i h1
      omega
    omega
  have hmain : 2 * (i * K - i * (i - 1) / 2 + (j - i)) < K * (K + 1) := by
    have hZ : (2 : ℤ) * ((i * K - i * (i - 1) / 2 + (j - i) : ℕ) : ℤ) < ((K * (K + 1) : ℕ) : ℤ) := by
      have hiZ : (i : ℤ) ≤ (j : ℤ) := by exact_mod_cast hij
      have hjZ : (j : ℤ) + 1 ≤ (K : ℤ) := by exact_mod_cast hj
      have hdivZ : (2 : ℤ) * ((i * (i - 1) / 2 : ℕ) : ℤ) = ((i * (i - 1) : ℕ) : ℤ) := by exact_mod_cast h2
      have hsubZ : ((i * K - i * (i - 1) / 2 : ℕ) : ℤ) = (i : ℤ) * (K : ℤ) - ((i * (i - 1) / 2 : ℕ) : ℤ) := by
        rw [Nat.cast_sub hsub, Nat.cast_mul]
      have hjiZ : ((j - i : ℕ) : ℤ) = (j : ℤ) - (i : ℤ) := Nat.cast_sub hij
      cases i with
      | zero =>
        simp only [Nat.zero_mul, Nat.zero_sub, Nat.zero_div, Nat.zero_add, Nat.sub_zero,
          Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        nlinarith
      | succ i' =>
        have hpred : (i' + 1) * (i' + 1 - 1) = (i' + 1) * i' := by simp
        rw [hpred] at hdivZ
        rw [Nat.cast_add, hsubZ, hjiZ]
        have h1 : (2 : ℤ) * (((i' + 1 : ℕ) : ℤ) * (K : ℤ) - (((i' + 1) * (i' + 1 - 1) / 2 : ℕ) : ℤ) + ((j : ℤ) - ((i' + 1 : ℕ) : ℤ))) =
            2 * ((i' : ℤ) + 1) * (K : ℤ) - ((i' : ℤ) + 1) * (i' : ℤ) + 2 * ((j : ℤ) - ((i' : ℤ) + 1)) := by
          push_cast at hdivZ ⊢; linarith
        rw [h1]
        push_cast at hiZ ⊢
        nlinarith [sq_nonneg ((K : ℤ) - ((i' : ℤ) + 1))]
    exact_mod_cast hZ
  omega

/-! ### 2. Soundness of `checkSecondary` -/

lemma checkSixCellWit_sound {w0 w1 w2 w3 w4 w5 D : ℕ} {R : Array ℕ}
    (hw : 0 < w0 ∧ 0 < w1 ∧ 0 < w2 ∧ 0 < w3 ∧ 0 < w4 ∧ 0 < w5) (hD : 0 < D)
    (hok : checkSixCellWit w0 w1 w2 w3 w4 w5 D R = true) :
    PredBoundW ![(w0 : ℝ) / (D : ℝ), (w1 : ℝ) / (D : ℝ), (w2 : ℝ) / (D : ℝ),
      (w3 : ℝ) / (D : ℝ), (w4 : ℝ) / (D : ℝ), (w5 : ℝ) / (D : ℝ)] := by
  unfold checkSixCellWit at hok
  split_ifs at hok with hsz
  rcases of_decide_eq_true hok with
      ⟨hr0, hr1, hr2, hr3, hr4, hr5, h0, h1, h2, h3, h4, h5⟩
  let Rf : Fin 6 → ℕ := fun idx =>
    match idx.val with
    | 0 => R[0]! | 1 => R[1]! | 2 => R[2]! | 3 => R[3]! | 4 => R[4]! | _ => R[5]!
  have hDR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hstep : ∀ (x r n : ℕ), x ^ 4 * n ≤ (r * D) ^ 4 →
      ((x : ℝ) / (D : ℝ)) ^ 4 * (n : ℝ) ≤ (r : ℝ) ^ 4 := by
    intro x r n hle
    have hcast : (x : ℝ) ^ 4 * (n : ℝ) ≤ ((r : ℝ) * (D : ℝ)) ^ 4 := by exact_mod_cast hle
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hDR 4)]
    linarith [mul_pow (r : ℝ) (D : ℝ) 4]
  refine sixcell_witness_imp_PredBoundW ?_ Rf ?_ ?_
  · intro c; fin_cases c
    · exact div_pos (Nat.cast_pos.mpr hw.1) hDR
    · exact div_pos (Nat.cast_pos.mpr hw.2.1) hDR
    · exact div_pos (Nat.cast_pos.mpr hw.2.2.1) hDR
    · exact div_pos (Nat.cast_pos.mpr hw.2.2.2.1) hDR
    · exact div_pos (Nat.cast_pos.mpr hw.2.2.2.2.1) hDR
    · exact div_pos (Nat.cast_pos.mpr hw.2.2.2.2.2) hDR
  · intro c; fin_cases c <;> simp [Rf] <;> assumption
  · intro c; fin_cases c
    · exact hstep w0 R[0]! (N_cell Rf 0) h0
    · exact hstep w1 R[1]! (N_cell Rf 1) h1
    · exact hstep w2 R[2]! (N_cell Rf 2) h2
    · exact hstep w3 R[3]! (N_cell Rf 3) h3
    · exact hstep w4 R[4]! (N_cell Rf 4) h4
    · exact hstep w5 R[5]! (N_cell Rf 5) h5

theorem checkSecondary_sound (B : BandV4) (hok : checkSecondary B = true) :
    ∃ sec : SecParams,
      sec.A₀ = (B.A0 : ℝ) / (TICKS_V4 : ℝ) ∧
      sec.C₀ = (B.C0 : ℝ) / (TICKS_V4 : ℝ) ∧
      sec.A₁ = (B.A1 : ℝ) / (TICKS_V4 : ℝ) ∧
      sec.C₁ = (B.C1 : ℝ) / (TICKS_V4 : ℝ) ∧
      sec.ρ = (B.r0 : ℝ) / (RHO_DEN : ℝ) ∧
      0 < B.A0 ∧ 0 < B.A1 ∧ 0 < B.C0 ∧ 0 < B.C1 ∧ 0 < B.r0 ∧ 2 * B.r0 < RHO_DEN := by
  unfold checkSecondary at hok
  dsimp only at hok
  rcases if_not_false_eq_true hok with ⟨hb_true, hok⟩
  rcases of_decide_eq_true hb_true with ⟨hA0, hA1, hC0, hC1, hr0, h2r0, hAC0, hCC⟩
  rcases Bool.and_eq_true_iff.mp hok with ⟨hMixOk, hSpecOk⟩
  have hT_pos : (0 : ℝ) < (TICKS_V4 : ℝ) := by norm_num [TICKS_V4]
  have hR_pos : (0 : ℝ) < (RHO_DEN : ℝ) := by norm_num [RHO_DEN]
  set Dsec : ℕ := RHO_DEN + B.r0
  have hDsec_nat : 0 < Dsec := by omega
  have hDsec_pos : (0 : ℝ) < (Dsec : ℝ) := Nat.cast_pos.mpr hDsec_nat
  set A₀ : ℝ := (B.A0 : ℝ) / (TICKS_V4 : ℝ)
  set C₀ : ℝ := (B.C0 : ℝ) / (TICKS_V4 : ℝ)
  set A₁ : ℝ := (B.A1 : ℝ) / (TICKS_V4 : ℝ)
  set C₁ : ℝ := (B.C1 : ℝ) / (TICKS_V4 : ℝ)
  set ρ : ℝ := (B.r0 : ℝ) / (RHO_DEN : ℝ)
  have hvStar_eq : vStar ρ = (B.r0 : ℝ) / (Dsec : ℝ) := by
    unfold vStar
    have h1 : 1 + ρ = (Dsec : ℝ) / (RHO_DEN : ℝ) := by
      simp only [ρ, Dsec, Nat.cast_add]; field_simp [hR_pos.ne']
    rw [h1]; simp only [ρ]; field_simp [hR_pos.ne', hDsec_pos.ne']
  have h1m2v_eq : 1 - 2 * vStar ρ = ((RHO_DEN - B.r0 : ℕ) : ℝ) / (Dsec : ℝ) := by
    rw [hvStar_eq, Nat.cast_sub (by omega : B.r0 ≤ RHO_DEN)]
    simp only [Dsec, Nat.cast_add]; field_simp [hDsec_pos.ne']; ring
  have hMixPB : PredBound (genVec A₀ C₀ ![1, 0, 0]) (specVec A₁ C₁ ρ) := by
    have hDm_pos : 0 < TICKS_V4 * TICKS_V4 * Dsec :=
      Nat.mul_pos (Nat.mul_pos (by norm_num [TICKS_V4]) (by norm_num [TICKS_V4])) hDsec_nat
    have hw_pos : 0 < B.A0 * B.A1 * Dsec ∧ 0 < B.C0 * B.C1 * B.r0 ∧ 0 < B.C0 * B.C1 * B.r0 ∧
        0 < 1 ∧ 0 < 1 ∧ 0 < B.C0 * B.C1 * (RHO_DEN - B.r0) := by
      refine ⟨by positivity, by positivity, by positivity, by omega, by omega,
        Nat.mul_pos (Nat.mul_pos hC0 hC1) (by omega)⟩
    have hW := checkSixCellWit_sound hw_pos hDm_pos hMixOk
    refine PredBound_of_le_PredBoundW ?_ hW
    intro c; fin_cases c
    · change A₀ * A₁ ≤ ((B.A0 * B.A1 * Dsec : ℕ) : ℝ) / ((TICKS_V4 * TICKS_V4 * Dsec : ℕ) : ℝ)
      simp only [A₀, A₁, Nat.cast_mul]; field_simp [hT_pos.ne', hDsec_pos.ne']; exact le_rfl
    · change (C₀ * 1) * (C₁ * vStar ρ) ≤ ((B.C0 * B.C1 * B.r0 : ℕ) : ℝ) / ((TICKS_V4 * TICKS_V4 * Dsec : ℕ) : ℝ)
      rw [hvStar_eq]; simp only [C₀, C₁, Nat.cast_mul]; field_simp [hT_pos.ne', hDsec_pos.ne']; exact le_rfl
    · change (C₀ * 1) * (C₁ * vStar ρ) ≤ ((B.C0 * B.C1 * B.r0 : ℕ) : ℝ) / ((TICKS_V4 * TICKS_V4 * Dsec : ℕ) : ℝ)
      rw [hvStar_eq]; simp only [C₀, C₁, Nat.cast_mul]; field_simp [hT_pos.ne', hDsec_pos.ne']; exact le_rfl
    · change (C₀ * 0) * (C₁ * vStar ρ) ≤ ((1 : ℕ) : ℝ) / ((TICKS_V4 * TICKS_V4 * Dsec : ℕ) : ℝ)
      simp only [mul_zero, zero_mul]; positivity
    · change (C₀ * 0) * (C₁ * vStar ρ) ≤ ((1 : ℕ) : ℝ) / ((TICKS_V4 * TICKS_V4 * Dsec : ℕ) : ℝ)
      simp only [mul_zero, zero_mul]; positivity
    · change (C₀ * 0) * (C₁ * vStar ρ + C₁ * vStar ρ + C₁ * (1 - 2 * vStar ρ)) +
          (C₀ * 1 + C₀ * 0) * (C₁ * (1 - 2 * vStar ρ)) ≤
        ((B.C0 * B.C1 * (RHO_DEN - B.r0) : ℕ) : ℝ) / ((TICKS_V4 * TICKS_V4 * Dsec : ℕ) : ℝ)
      rw [h1m2v_eq]; simp only [C₀, C₁, Nat.cast_mul]; field_simp [hT_pos.ne', hDsec_pos.ne']; linarith
  have hSpecPB : PredBound (specVec A₁ C₁ ρ) (specVec A₁ C₁ ρ) := by
    have hDs_pos : 0 < TICKS_V4 * TICKS_V4 * Dsec * Dsec :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num [TICKS_V4]) (by norm_num [TICKS_V4])) hDsec_nat) hDsec_nat
    have hw_pos : 0 < B.A1 * B.A1 * Dsec * Dsec ∧ 0 < B.C1 * B.C1 * B.r0 * B.r0 ∧
        0 < B.C1 * B.C1 * B.r0 * B.r0 ∧ 0 < B.C1 * B.C1 * B.r0 * B.r0 ∧
        0 < B.C1 * B.C1 * B.r0 * B.r0 ∧
        0 < B.C1 * B.C1 * (RHO_DEN - B.r0) * (RHO_DEN + 3 * B.r0) := by
      refine ⟨by positivity, by positivity, by positivity, by positivity, by positivity,
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hC1 hC1) (by omega)) (by omega)⟩
    have hW := checkSixCellWit_sound hw_pos hDs_pos hSpecOk
    refine PredBound_of_le_PredBoundW ?_ hW
    intro c; fin_cases c
    · change A₁ * A₁ ≤ ((B.A1 * B.A1 * Dsec * Dsec : ℕ) : ℝ) / ((TICKS_V4 * TICKS_V4 * Dsec * Dsec : ℕ) : ℝ)
      simp only [A₁, Nat.cast_mul]; field_simp [hT_pos.ne', hDsec_pos.ne']; exact le_rfl
    · change (C₁ * vStar ρ) * (C₁ * vStar ρ) ≤
        ((B.C1 * B.C1 * B.r0 * B.r0 : ℕ) : ℝ) / ((TICKS_V4 * TICKS_V4 * Dsec * Dsec : ℕ) : ℝ)
      rw [hvStar_eq]; simp only [C₁, Nat.cast_mul]; field_simp [hT_pos.ne', hDsec_pos.ne']; exact le_rfl
    · change (C₁ * vStar ρ) * (C₁ * vStar ρ) ≤
        ((B.C1 * B.C1 * B.r0 * B.r0 : ℕ) : ℝ) / ((TICKS_V4 * TICKS_V4 * Dsec * Dsec : ℕ) : ℝ)
      rw [hvStar_eq]; simp only [C₁, Nat.cast_mul]; field_simp [hT_pos.ne', hDsec_pos.ne']; exact le_rfl
    · change (C₁ * vStar ρ) * (C₁ * vStar ρ) ≤
        ((B.C1 * B.C1 * B.r0 * B.r0 : ℕ) : ℝ) / ((TICKS_V4 * TICKS_V4 * Dsec * Dsec : ℕ) : ℝ)
      rw [hvStar_eq]; simp only [C₁, Nat.cast_mul]; field_simp [hT_pos.ne', hDsec_pos.ne']; exact le_rfl
    · change (C₁ * vStar ρ) * (C₁ * vStar ρ) ≤
        ((B.C1 * B.C1 * B.r0 * B.r0 : ℕ) : ℝ) / ((TICKS_V4 * TICKS_V4 * Dsec * Dsec : ℕ) : ℝ)
      rw [hvStar_eq]; simp only [C₁, Nat.cast_mul]; field_simp [hT_pos.ne', hDsec_pos.ne']; exact le_rfl
    · change (C₁ * (1 - 2 * vStar ρ)) * (C₁ * vStar ρ + C₁ * vStar ρ + C₁ * (1 - 2 * vStar ρ)) +
          (C₁ * vStar ρ + C₁ * vStar ρ) * (C₁ * (1 - 2 * vStar ρ)) ≤
        ((B.C1 * B.C1 * (RHO_DEN - B.r0) * (RHO_DEN + 3 * B.r0) : ℕ) : ℝ) /
          ((TICKS_V4 * TICKS_V4 * Dsec * Dsec : ℕ) : ℝ)
      rw [h1m2v_eq, hvStar_eq]
      have hsub_cast : ((RHO_DEN - B.r0 : ℕ) : ℝ) = (RHO_DEN : ℝ) - (B.r0 : ℝ) :=
        Nat.cast_sub (by omega : B.r0 ≤ RHO_DEN)
      simp only [C₁, Nat.cast_mul, Nat.cast_add, hsub_cast]
      have hD_cast : (Dsec : ℝ) = (RHO_DEN : ℝ) + (B.r0 : ℝ) := by simp [Dsec]
      rw [hD_cast]
      have hD_ne : (RHO_DEN : ℝ) + (B.r0 : ℝ) ≠ 0 := by linarith [hD_cast]
      field_simp [hT_pos.ne', hD_ne]
      ring_nf; exact le_rfl
  refine ⟨{
    A₀ := A₀, C₀ := C₀, A₁ := A₁, C₁ := C₁, ρ := ρ
    hA₀ := div_pos (Nat.cast_pos.mpr hA0) hT_pos
    hC₀ := div_pos (Nat.cast_pos.mpr hC0) hT_pos
    hA₁ := div_pos (Nat.cast_pos.mpr hA1) hT_pos
    hC₁ := div_pos (Nat.cast_pos.mpr hC1) hT_pos
    hρ0 := div_pos (Nat.cast_pos.mpr hr0) hR_pos
    hρ1 := by
      rw [div_lt_div_iff₀ hR_pos (by norm_num : (0 : ℝ) < 2)]
      have : (B.r0 : ℝ) * 2 < 1 * (RHO_DEN : ℝ) := by exact_mod_cast (by omega : B.r0 * 2 < 1 * RHO_DEN)
      exact this
    hAC0 := by
      have hcast : (B.A0 : ℝ) ^ 8 + (B.C0 : ℝ) ^ 8 ≤ (TICKS_V4 : ℝ) ^ 8 := by exact_mod_cast hAC0
      simp only [A₀, C₀, div_pow, ← add_div]
      exact (div_le_one (pow_pos hT_pos 8)).mpr hcast
    hCC := by
      have hcast : (B.C0 : ℝ) * (B.C1 : ℝ) ≤ (TICKS_V4 : ℝ) ^ 2 := by exact_mod_cast hCC
      simp only [C₀, C₁, div_mul_div_comm, ← sq]
      exact (div_le_one (pow_pos hT_pos 2)).mpr hcast
    hMix := hMixPB
    hSpec := hSpecPB
  }, rfl, rfl, rfl, rfl, rfl, hA0, hA1, hC0, hC1, hr0, h2r0⟩

/-! ### 3. Soundness of `checkGrid` -/

theorem checkGrid_sound (B : BandV4)
    (hok : checkGrid B (B.nodes.map (fun x => hbLo x G_V4)) = true) :
    ∃ G : GridSpec B.nodes.size,
      (∀ k : Fin B.nodes.size, G.nodes k = (B.nodes[k.val]! : ℝ) / (G_V4 : ℝ)) ∧
      (∀ k : Fin B.nodes.size, G.err k = (B.err[k.val]! : ℝ) / ((G_V4 * UNIT : ℕ) : ℝ)) ∧
      (∀ k : Fin B.nodes.size, B.nodes[k.val]! ≤ G_V4) := by
  unfold checkGrid at hok
  dsimp only at hok
  split_ifs at hok with hhdr
  · rcases of_decide_eq_true hhdr with ⟨hK, _, _, _, h0, h1⟩
    have hall := allNat_spec hok
    have hG_nat : 0 < G_V4 := by norm_num [G_V4]
    have hG_pos : (0 : ℝ) < (G_V4 : ℝ) := by norm_num [G_V4]
    have hM_nat : 0 < M_V4 := by norm_num [M_V4]
    have hM_pos : (0 : ℝ) < (M_V4 : ℝ) := by norm_num [M_V4]
    have hU_pos : (0 : ℝ) < (UNIT : ℝ) := by norm_num [UNIT]
    have hstep : ∀ j, j + 1 < B.nodes.size →
        B.nodes[j]! < B.nodes[j + 1]! ∧ B.nodes[j + 1]! ≤ G_V4 ∧
        0 < B.tangents[j]! ∧ B.tangents[j]! < M_V4 ∧
        -((B.nodes[j]! : ℤ) * logLo B.tangents[j]! M_V4) -
          ((G_V4 - B.nodes[j]! : ℕ) : ℤ) * logLo (M_V4 - B.tangents[j]!) M_V4 -
          (B.nodes.map (fun x => hbLo x G_V4))[j]! ≤ (B.err[j]! : ℤ) ∧
        -((B.nodes[j + 1]! : ℤ) * logLo B.tangents[j]! M_V4) -
          ((G_V4 - B.nodes[j + 1]! : ℕ) : ℤ) * logLo (M_V4 - B.tangents[j]!) M_V4 -
          (B.nodes.map (fun x => hbLo x G_V4))[j + 1]! ≤ (B.err[j + 1]! : ℤ) := by
      intro j hj
      have hp := hall j (by omega)
      split_ifs at hp with hcond
      rcases of_decide_eq_true hcond with ⟨hxy, hyG, ht0, htM⟩
      rcases of_decide_eq_true hp with ⟨hg1, hg2⟩
      refine ⟨hxy, hyG, ht0, htM, ?_, ?_⟩
      · simpa [neg_mul] using hg1
      · simpa [neg_mul] using hg2
    have hleG : ∀ k : Fin B.nodes.size, B.nodes[k.val]! ≤ G_V4 := by
      intro ⟨k, hk⟩
      cases k with
      | zero => rw [h0]; exact Nat.zero_le _
      | succ k' => exact (hstep k' hk).2.1
    refine ⟨{
      hK := hK
      nodes := fun k => (B.nodes[k.val]! : ℝ) / (G_V4 : ℝ)
      err := fun k => (B.err[k.val]! : ℝ) / ((G_V4 * UNIT : ℕ) : ℝ)
      h0 := by simp [h0]
      h1 := by simp [h1, div_self hG_pos.ne']
      hmono := fun j hj => by
        exact div_lt_div_of_pos_right (Nat.cast_lt.mpr (hstep j hj).1) hG_pos
      herr_nn := fun k => by positivity
      herr_gap := fun j hj => by
        rcases hstep j hj with ⟨hxy, hyG, ht0, htM, hg1, hg2⟩
        have hxG : B.nodes[j]! ≤ G_V4 := by omega
        set t : ℝ := (B.tangents[j]! : ℝ) / (M_V4 : ℝ)
        have ht_in : t ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨div_pos (Nat.cast_pos.mpr ht0) hM_pos, (div_lt_one hM_pos).mpr (Nat.cast_lt.mpr htM)⟩
        refine ⟨t, ht_in, ?_, ?_⟩
        · have h1mt : 1 - t = ((M_V4 - B.tangents[j]! : ℕ) : ℝ) / (M_V4 : ℝ) := by
            simp only [t, Nat.cast_sub htM.le, sub_div, div_self hM_pos.ne']
          have hlog1 := logLo_le_log ht0 hM_nat
          have hlog2 := logLo_le_log (by omega : 0 < M_V4 - B.tangents[j]!) hM_nat
          rw [← h1mt] at hlog2
          have heLo := hbLo_le_binEnt hG_nat hxG
          have he_eq : (B.nodes.map (fun x => hbLo x G_V4))[j]! = hbLo B.nodes[j]! G_V4 :=
            getElem!_map B.nodes _ (by omega)
          rw [he_eq] at hg1
          have hgx_cast : -((B.nodes[j]! : ℝ) * (logLo B.tangents[j]! M_V4 : ℝ)) -
              ((G_V4 - B.nodes[j]! : ℕ) : ℝ) * (logLo (M_V4 - B.tangents[j]!) M_V4 : ℝ) -
              (hbLo B.nodes[j]! G_V4 : ℝ) ≤ (B.err[j]! : ℝ) := by exact_mod_cast hg1
          have hdiv := div_le_div_of_nonneg_right hgx_cast (mul_pos hG_pos hU_pos).le
          have h1mx : 1 - (B.nodes[j]! : ℝ) / (G_V4 : ℝ) = ((G_V4 - B.nodes[j]! : ℕ) : ℝ) / (G_V4 : ℝ) := by
            rw [Nat.cast_sub hxG, sub_div, div_self hG_pos.ne']
          have hmul1 := mul_le_mul_of_nonneg_left hlog1 (div_nonneg (Nat.cast_nonneg B.nodes[j]!) hG_pos.le)
          have hmul2 := mul_le_mul_of_nonneg_left hlog2 (div_nonneg (Nat.cast_nonneg (G_V4 - B.nodes[j]!)) hG_pos.le)
          have hsplit : (-((B.nodes[j]! : ℝ) * (logLo B.tangents[j]! M_V4 : ℝ)) -
              ((G_V4 - B.nodes[j]! : ℕ) : ℝ) * (logLo (M_V4 - B.tangents[j]!) M_V4 : ℝ) -
              (hbLo B.nodes[j]! G_V4 : ℝ)) / ((G_V4 : ℝ) * (UNIT : ℝ)) =
              -((B.nodes[j]! : ℝ) / (G_V4 : ℝ)) * ((logLo B.tangents[j]! M_V4 : ℝ) / (UNIT : ℝ)) -
              (((G_V4 - B.nodes[j]! : ℕ) : ℝ) / (G_V4 : ℝ)) * ((logLo (M_V4 - B.tangents[j]!) M_V4 : ℝ) / (UNIT : ℝ)) -
              (hbLo B.nodes[j]! G_V4 : ℝ) / ((G_V4 * UNIT : ℕ) : ℝ) := by
            push_cast; field_simp [hG_pos.ne', hU_pos.ne']
          rw [hsplit] at hdiv
          have hRHS : (B.err[j]! : ℝ) / ((G_V4 : ℝ) * (UNIT : ℝ)) = (B.err[j]! : ℝ) / ((G_V4 * UNIT : ℕ) : ℝ) := by
            push_cast; rfl
          rw [hRHS] at hdiv
          rw [h1mx]; dsimp only; linarith
        · have h1mt : 1 - t = ((M_V4 - B.tangents[j]! : ℕ) : ℝ) / (M_V4 : ℝ) := by
            simp only [t, Nat.cast_sub htM.le, sub_div, div_self hM_pos.ne']
          have hlog1 := logLo_le_log ht0 hM_nat
          have hlog2 := logLo_le_log (by omega : 0 < M_V4 - B.tangents[j]!) hM_nat
          rw [← h1mt] at hlog2
          have heLo := hbLo_le_binEnt hG_nat hyG
          have he_eq : (B.nodes.map (fun x => hbLo x G_V4))[j + 1]! = hbLo B.nodes[j + 1]! G_V4 :=
            getElem!_map B.nodes _ hj
          rw [he_eq] at hg2
          have hgy_cast : -((B.nodes[j + 1]! : ℝ) * (logLo B.tangents[j]! M_V4 : ℝ)) -
              ((G_V4 - B.nodes[j + 1]! : ℕ) : ℝ) * (logLo (M_V4 - B.tangents[j]!) M_V4 : ℝ) -
              (hbLo B.nodes[j + 1]! G_V4 : ℝ) ≤ (B.err[j + 1]! : ℝ) := by exact_mod_cast hg2
          have hdiv := div_le_div_of_nonneg_right hgy_cast (mul_pos hG_pos hU_pos).le
          have h1my : 1 - (B.nodes[j + 1]! : ℝ) / (G_V4 : ℝ) = ((G_V4 - B.nodes[j + 1]! : ℕ) : ℝ) / (G_V4 : ℝ) := by
            rw [Nat.cast_sub hyG, sub_div, div_self hG_pos.ne']
          have hmul1 := mul_le_mul_of_nonneg_left hlog1 (div_nonneg (Nat.cast_nonneg B.nodes[j + 1]!) hG_pos.le)
          have hmul2 := mul_le_mul_of_nonneg_left hlog2 (div_nonneg (Nat.cast_nonneg (G_V4 - B.nodes[j + 1]!)) hG_pos.le)
          have hsplit : (-((B.nodes[j + 1]! : ℝ) * (logLo B.tangents[j]! M_V4 : ℝ)) -
              ((G_V4 - B.nodes[j + 1]! : ℕ) : ℝ) * (logLo (M_V4 - B.tangents[j]!) M_V4 : ℝ) -
              (hbLo B.nodes[j + 1]! G_V4 : ℝ)) / ((G_V4 : ℝ) * (UNIT : ℝ)) =
              -((B.nodes[j + 1]! : ℝ) / (G_V4 : ℝ)) * ((logLo B.tangents[j]! M_V4 : ℝ) / (UNIT : ℝ)) -
              (((G_V4 - B.nodes[j + 1]! : ℕ) : ℝ) / (G_V4 : ℝ)) * ((logLo (M_V4 - B.tangents[j]!) M_V4 : ℝ) / (UNIT : ℝ)) -
              (hbLo B.nodes[j + 1]! G_V4 : ℝ) / ((G_V4 * UNIT : ℕ) : ℝ) := by
            push_cast; field_simp [hG_pos.ne', hU_pos.ne']
          rw [hsplit] at hdiv
          have hRHS : (B.err[j + 1]! : ℝ) / ((G_V4 : ℝ) * (UNIT : ℝ)) = (B.err[j + 1]! : ℝ) / ((G_V4 * UNIT : ℕ) : ℝ) := by
            push_cast; rfl
          rw [hRHS] at hdiv
          rw [h1my]; dsimp only; linarith
    }, fun _ => rfl, fun _ => rfl, hleG⟩

/-! ### 4. Mixture Extraction & Soundness of `checkRowPrices` -/

lemma mixAccumAux_spec (B : BandV4) (V : ℕ) (flg : Bool) (en : ℕ) :
    ∀ (fuel pos : ℕ) (ok : Bool) (sw t0 t1 t2 t3 : ℕ),
      pos + fuel = en →
      let r := mixAccumAux B V flg en fuel pos ok sw t0 t1 t2 t3
      (r.1 = true → ok = true ∧ ∀ q : Fin fuel,
        B.mixK[pos + q.val]! < 2 * V ∧ B.mask[B.mixK[pos + q.val]! / 2]! = flg) ∧
      r.2.1 = sw + ∑ q : Fin fuel, B.mixW[pos + q.val]! ∧
      r.2.2.1 = t0 + ∑ q : Fin fuel, orientedVert B B.mixK[pos + q.val]! 0 * B.mixW[pos + q.val]! ∧
      r.2.2.2.1 = t1 + ∑ q : Fin fuel, orientedVert B B.mixK[pos + q.val]! 1 * B.mixW[pos + q.val]! ∧
      r.2.2.2.2.1 = t2 + ∑ q : Fin fuel, orientedVert B B.mixK[pos + q.val]! 2 * B.mixW[pos + q.val]! ∧
      r.2.2.2.2.2 = t3 + ∑ q : Fin fuel, orientedVert B B.mixK[pos + q.val]! 3 * B.mixW[pos + q.val]!
  | 0, pos, ok, sw, t0, t1, t2, t3, _ => by
    simp [mixAccumAux]
  | fuel + 1, pos, ok, sw, t0, t1, t2, t3, hpe => by
    have hlt : pos < en := by omega
    have ih := mixAccumAux_spec B V flg en fuel (pos + 1)
      (ok && decide (B.mixK[pos]! < 2 * V ∧ B.mask[B.mixK[pos]! / 2]! = flg))
      (sw + B.mixW[pos]!)
      (t0 + orientedVert B B.mixK[pos]! 0 * B.mixW[pos]!)
      (t1 + orientedVert B B.mixK[pos]! 1 * B.mixW[pos]!)
      (t2 + orientedVert B B.mixK[pos]! 2 * B.mixW[pos]!)
      (t3 + orientedVert B B.mixK[pos]! 3 * B.mixW[pos]!) (by omega)
    dsimp only at ih ⊢
    have hstep : mixAccumAux B V flg en (fuel + 1) pos ok sw t0 t1 t2 t3 =
        mixAccumAux B V flg en fuel (pos + 1)
          (ok && decide (B.mixK[pos]! < 2 * V ∧ B.mask[B.mixK[pos]! / 2]! = flg))
          (sw + B.mixW[pos]!)
          (t0 + orientedVert B B.mixK[pos]! 0 * B.mixW[pos]!)
          (t1 + orientedVert B B.mixK[pos]! 1 * B.mixW[pos]!)
          (t2 + orientedVert B B.mixK[pos]! 2 * B.mixW[pos]!)
          (t3 + orientedVert B B.mixK[pos]! 3 * B.mixW[pos]!) := by
      conv_lhs => unfold mixAccumAux
      simp only [hlt, ↓reduceIte]
      have h0 : orientedVert B B.mixK[pos]! 0 = B.v0[B.mixK[pos]! / 2]! := rfl
      have h1 : orientedVert B B.mixK[pos]! 1 =
          if B.mixK[pos]! % 2 == 0 then B.v1[B.mixK[pos]! / 2]! else B.v2[B.mixK[pos]! / 2]! := rfl
      have h2 : orientedVert B B.mixK[pos]! 2 =
          if B.mixK[pos]! % 2 == 0 then B.v2[B.mixK[pos]! / 2]! else B.v1[B.mixK[pos]! / 2]! := rfl
      have h3 : orientedVert B B.mixK[pos]! 3 = B.v3[B.mixK[pos]! / 2]! := rfl
      rw [h0, h1, h2, h3]
    rw [hstep]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hok'
      rcases ih.1 hok' with ⟨hand, hrest⟩
      rcases Bool.and_eq_true_iff.mp hand with ⟨hok0, hdec⟩
      refine ⟨hok0, fun q => ?_⟩
      refine Fin.cases ?_ (fun q' => ?_) q
      · simpa using of_decide_eq_true hdec
      · simpa [Nat.add_assoc, Nat.add_comm 1] using hrest q'
    · rw [ih.2.1, Fin.sum_univ_succ]; simp [Nat.add_assoc, Nat.add_comm 1]
    · rw [ih.2.2.1, Fin.sum_univ_succ]; simp [Nat.add_assoc, Nat.add_comm 1]
    · rw [ih.2.2.2.1, Fin.sum_univ_succ]; simp [Nat.add_assoc, Nat.add_comm 1]
    · rw [ih.2.2.2.2.1, Fin.sum_univ_succ]; simp [Nat.add_assoc, Nat.add_comm 1]
    · rw [ih.2.2.2.2.2, Fin.sum_univ_succ]; simp [Nat.add_assoc, Nat.add_comm 1]

/-- Normalized real 4-vector for an oriented vertex `k < 2 * V`. -/
noncomputable def orientedVertR (B : BandV4) (k : ℕ) (s : Fin 4) : ℝ :=
  (orientedVert B k s : ℝ) / (M_V4 : ℝ)

/-- Real tag scalar for an oriented vertex `k < 2 * V`. -/
noncomputable def orientedTagR (B : BandV4) (k : ℕ) : ℝ :=
  (B.uniqTags[B.tagIdx[k / 2]!]! : ℝ) / (M_V4 : ℝ)

/-- Canonical upper-triangular index and swap indicator for `(i, j) : Fin K × Fin K`. -/
def pairMixIdx (B : BandV4) (i j : Fin B.nodes.size) : ℕ :=
  if i.val ≤ j.val then triIdx B.nodes.size i.val j.val else triIdx B.nodes.size j.val i.val

/-- Oriented vertex index for term `q` of pair `(i, j)` (flips parity when `i > j`). -/
def pairMixVert (B : BandV4) (i j : Fin B.nodes.size) (q : ℕ) : ℕ :=
  let idx := pairMixIdx B i j
  let k := B.mixK[B.mixStart[idx]! + q]!
  if i.val ≤ j.val then k else if k % 2 == 0 then k + 1 else k - 1

/-- Mixture length `m(i, j)` for pair `(i, j)`. -/
def pairMixLen (B : BandV4) (i j : Fin B.nodes.size) : ℕ :=
  let idx := pairMixIdx B i j
  B.mixStart[idx + 1]! - B.mixStart[idx]!

/-- Mixture weight `λ(i, j, q)` for `q < pairMixLen B i j`. -/
noncomputable def pairMixWeight (B : BandV4) (i j : Fin B.nodes.size) (q : ℕ) : ℝ :=
  let idx := pairMixIdx B i j
  (B.mixW[B.mixStart[idx]! + q]! : ℝ) / (M_V4 : ℝ)

/-- Band mixture 4-vector `xVec B i j s`. -/
noncomputable def bandXVec (B : BandV4) (i j : Fin B.nodes.size) (s : Fin 4) : ℝ :=
  ∑ q : Fin (pairMixLen B i j), pairMixWeight B i j q.val * orientedVertR B (pairMixVert B i j q.val) s

/-- Band mixture tag 4-vector `tagVec B i j s` (`0` on state `0`, weighted mean on states `1..3`). -/
noncomputable def bandTagVec (B : BandV4) (i j : Fin B.nodes.size) (s : Fin 4) : ℝ :=
  if s = 0 then 0
  else (∑ q : Fin (pairMixLen B i j),
      pairMixWeight B i j q.val * orientedVertR B (pairMixVert B i j q.val) s *
        orientedTagR B (pairMixVert B i j q.val)) / bandXVec B i j s

/-- Band pair flag `flagVec B i j`. -/
def bandFlag (B : BandV4) (i j : Fin B.nodes.size) : Bool :=
  let idx := pairMixIdx B i j
  B.mask[B.mixK[B.mixStart[idx]!]! / 2]!

lemma orientedVert_flip (B : BandV4) (k : ℕ) (s : Fin 4) :
    orientedVert B (if k % 2 == 0 then k + 1 else k - 1) s = orientedVert B k (swapIdx s) := by
  by_cases he : k % 2 = 0
  · have hdiv : (k + 1) / 2 = k / 2 := by omega
    have hmod : (k + 1) % 2 = 1 := by omega
    fin_cases s <;> simp [orientedVert, swapIdx, he, hdiv, hmod]
  · have hmod1 : k % 2 = 1 := by omega
    have hdiv : (k - 1) / 2 = k / 2 := by omega
    have hmod : (k - 1) % 2 = 0 := by omega
    fin_cases s <;> simp [orientedVert, swapIdx, hmod1, hdiv, hmod]

lemma pairMixVert_div2 (B : BandV4) (i j : Fin B.nodes.size) (q : ℕ) :
    pairMixVert B i j q / 2 = B.mixK[B.mixStart[pairMixIdx B i j]! + q]! / 2 := by
  unfold pairMixVert
  dsimp only
  split_ifs with h1 h2
  · rfl
  · have : B.mixK[B.mixStart[pairMixIdx B i j]! + q]! % 2 = 0 := by simpa using h2
    omega
  · have : B.mixK[B.mixStart[pairMixIdx B i j]! + q]! % 2 = 1 := by
      have h := Nat.mod_two_eq_zero_or_one B.mixK[B.mixStart[pairMixIdx B i j]! + q]!
      simp_all
    omega

lemma pairMixVert_lt (B : BandV4) (i j : Fin B.nodes.size) (q V : ℕ)
    (hk : B.mixK[B.mixStart[pairMixIdx B i j]! + q]! < 2 * V) :
    pairMixVert B i j q < 2 * V := by
  unfold pairMixVert
  dsimp only
  split_ifs with h1 h2
  · exact hk
  · have : B.mixK[B.mixStart[pairMixIdx B i j]! + q]! % 2 = 0 := by simpa using h2
    omega
  · omega

lemma bandXVec_swap (B : BandV4) {i j : Fin B.nodes.size} (hgt : j.val < i.val) (s : Fin 4) :
    bandXVec B i j s = bandXVec B j i (swapIdx s) := by
  have h1 : ¬ i.val ≤ j.val := by omega
  have h2 : j.val ≤ i.val := by omega
  have hidx : pairMixIdx B i j = pairMixIdx B j i := by simp [pairMixIdx, h1, h2]
  have hlen : pairMixLen B i j = pairMixLen B j i := by simp [pairMixLen, hidx]
  unfold bandXVec
  refine Finset.sum_equiv (finCongr hlen) (fun _ => by simp) fun q _ => ?_
  have hw : pairMixWeight B i j q.val = pairMixWeight B j i q.val := by simp [pairMixWeight, hidx]
  have hv : orientedVertR B (pairMixVert B i j q.val) s =
      orientedVertR B (pairMixVert B j i q.val) (swapIdx s) := by
    simp only [orientedVertR, pairMixVert, h1, h2, hidx, ↓reduceIte]
    rw [orientedVert_flip]
  simpa only [finCongr_apply, Fin.val_cast] using congrArg₂ (· * ·) hw hv

lemma stateProb_swap (x y : ℝ) (s : Fin 4) :
    stateProb x y s = stateProb y x (swapIdx s) := by
  fin_cases s <;> simp [stateProb, swapIdx] <;> ring

lemma checkRowPrices_sound (B : BandV4) (G : GridSpec B.nodes.size)
    (hGn : ∀ k : Fin B.nodes.size, G.nodes k = (B.nodes[k.val]! : ℝ) / (G_V4 : ℝ))
    (hGe : ∀ k : Fin B.nodes.size, G.err k = (B.err[k.val]! : ℝ) / ((G_V4 * UNIT : ℕ) : ℝ))
    (hleG : ∀ k : Fin B.nodes.size, B.nodes[k.val]! ≤ G_V4)
    (hok : checkRowPrices B (B.nodes.map (fun x => hbLo x G_V4)) (B.nodes.map (fun x => hbHi x G_V4)) = true) :
    let K := B.nodes.size
    let V := B.v0.size
    let U := B.uniqTags.size
    (0 < V ∧ 0 < U ∧
      (∀ v, v < V → 0 < B.v0[v]! ∧ 0 < B.v1[v]! ∧ 0 < B.v2[v]! ∧ 0 < B.v3[v]! ∧
        B.tagIdx[v]! < U ∧ (B.isH = false → B.mask[v]! = false)) ∧
      (B.isH = false → B.kap = 0) ∧
      (∀ i j : Fin K,
        (∑ q : Fin (pairMixLen B i j), pairMixWeight B i j q.val = 1) ∧
        (∀ q : Fin (pairMixLen B i j), 0 ≤ pairMixWeight B i j q.val) ∧
        (∀ q : Fin (pairMixLen B i j),
          pairMixVert B i j q.val < 2 * V ∧ B.mask[pairMixVert B i j q.val / 2]! = bandFlag B i j) ∧
        (∀ s : Fin 4, 0 < bandXVec B i j s)) ∧
      (∀ k₁ k₂ : Fin K,
        let aP : Fin K → ℝ := fun x => (B.priceA[x.val]! : ℝ) / (M_V4 : ℝ)
        let fP : Fin K → ℝ := fun x => (B.priceF[x.val]! : ℝ) / (M_V4 : ℝ)
        let gP : Fin K → ℝ := fun x => (B.priceG[x.val]! : ℝ) / (M_V4 : ℝ)
        let lo : ℝ := (B.lo : ℝ) / (TICKS_V4 : ℝ)
        let hi : ℝ := (B.hi : ℝ) / (TICKS_V4 : ℝ)
        let C := fun x y : Fin K =>
          aP x * (G.nodes y - s_v4) + fP x * (binEnt (G.nodes y) + G.err y - lo) + gP x * (hi - binEnt (G.nodes y))
        delta_v4 * hi / cMode B.isH + C k₁ k₂ + C k₂ k₁ ≤
          2 * BMode B.isH * (∑ s : Fin 4, stateProb (G.nodes k₁) (G.nodes k₂) s * Real.log (bandXVec B k₁ k₂ s)) +
          (1 / 2 : ℝ) * dStarMode B.isH * (binEnt (G.nodes k₁) + binEnt (G.nodes k₂)) -
          (1 / 2 : ℝ) * (4 * BMode B.isH - dStarMode B.isH) * (G.err k₁ + G.err k₂))) := by
  unfold checkRowPrices at hok
  dsimp only at hok
  rcases if_not_false_eq_true hok with ⟨hhdr_t, hok⟩
  rcases of_decide_eq_true hhdr_t with
    ⟨_, _, _, _, _, _, hVpos, _, _, _, _, _, hUpos, _, _, hkap0⟩
  rcases if_not_false_eq_true hok with ⟨hverts_t, hok⟩
  have hverts_all : ∀ v, v < B.v0.size →
      0 < B.v0[v]! ∧ 0 < B.v1[v]! ∧ 0 < B.v2[v]! ∧ 0 < B.v3[v]! ∧
      B.tagIdx[v]! < B.uniqTags.size ∧ (B.isH = false → B.mask[v]! = false) :=
    fun v hv => of_decide_eq_true (allNat_spec hverts_t v hv)
  have hpairs := allNat_spec hok
  have hG_nat : 0 < G_V4 := by norm_num [G_V4]
  have hG_pos : (0 : ℝ) < (G_V4 : ℝ) := by norm_num [G_V4]
  have hM_nat : 0 < M_V4 := by norm_num [M_V4]
  have hM_pos : (0 : ℝ) < (M_V4 : ℝ) := by norm_num [M_V4]
  have hM2_nat : 0 < M2_V4 := by norm_num [M2_V4, M_V4]
  have hM2_pos : (0 : ℝ) < (M2_V4 : ℝ) := by norm_num [M2_V4, M_V4]
  have hU_pos : (0 : ℝ) < (UNIT : ℝ) := by norm_num [UNIT]
  have hT_pos : (0 : ℝ) < (TICKS_V4 : ℝ) := by norm_num [TICKS_V4]
  -- Extract properties for any upper-triangular pair `i ≤ j`.
  have hupper : ∀ (i j : Fin B.nodes.size), i.val ≤ j.val →
      let idx := triIdx B.nodes.size i.val j.val
      let st := B.mixStart[idx]!
      let en := B.mixStart[idx + 1]!
      let flg := B.mask[B.mixK[st]! / 2]!
      let res := mixAccumAux B B.v0.size flg en (en - st) st true 0 0 0 0 0
      st < en ∧ en ≤ B.mixK.size ∧
      res.1 = true ∧ res.2.1 = M_V4 ∧
      0 < res.2.2.1 ∧ 0 < res.2.2.2.1 ∧ 0 < res.2.2.2.2.1 ∧ 0 < res.2.2.2.2.2 ∧
      (let aP : Fin B.nodes.size → ℝ := fun x => (B.priceA[x.val]! : ℝ) / (M_V4 : ℝ)
       let fP : Fin B.nodes.size → ℝ := fun x => (B.priceF[x.val]! : ℝ) / (M_V4 : ℝ)
       let gP : Fin B.nodes.size → ℝ := fun x => (B.priceG[x.val]! : ℝ) / (M_V4 : ℝ)
       let lo : ℝ := (B.lo : ℝ) / (TICKS_V4 : ℝ)
       let hi : ℝ := (B.hi : ℝ) / (TICKS_V4 : ℝ)
       let C := fun x y : Fin B.nodes.size =>
         aP x * (G.nodes y - s_v4) + fP x * (binEnt (G.nodes y) + G.err y - lo) + gP x * (hi - binEnt (G.nodes y))
       delta_v4 * hi / cMode B.isH + C i j + C j i ≤
         2 * BMode B.isH * (∑ s : Fin 4, stateProb (G.nodes i) (G.nodes j) s * Real.log (bandXVec B i j s)) +
         (1 / 2 : ℝ) * dStarMode B.isH * (binEnt (G.nodes i) + binEnt (G.nodes j)) -
         (1 / 2 : ℝ) * (4 * BMode B.isH - dStarMode B.isH) * (G.err i + G.err j)) := by
    intro i j hij
    have hpair := allRange_spec (hpairs i.val i.isLt) j.val hij j.isLt
    rcases if_else_false_eq_true hpair with ⟨hst, hpair⟩
    rcases if_else_false_eq_true hpair with ⟨hres, hpair⟩
    rcases of_decide_eq_true hst with ⟨hsten, henle⟩
    rcases Bool.and_eq_true_iff.mp hres with ⟨hrok, hdec_sw⟩
    rcases of_decide_eq_true hdec_sw with ⟨hsw, ht0, ht1, ht2, ht3⟩
    have hprice_int := of_decide_eq_true hpair
    refine ⟨hsten, henle, hrok, hsw, ht0, ht1, ht2, ht3, ?_⟩
    -- Connect `bandXVec B i j s` to `res.2.2... / M2_V4`!
    set idx := triIdx B.nodes.size i.val j.val
    set st := B.mixStart[idx]!
    set en := B.mixStart[idx + 1]!
    set flg := B.mask[B.mixK[st]! / 2]!
    set res := mixAccumAux B B.v0.size flg en (en - st) st true 0 0 0 0 0
    have hacc := mixAccumAux_spec B B.v0.size flg en (en - st) st true 0 0 0 0 0 (by omega)
    have hX_eq : ∀ s : Fin 4,
        bandXVec B i j s =
          ((match s.val with
            | 0 => res.2.2.1
            | 1 => res.2.2.2.1
            | 2 => res.2.2.2.2.1
            | _ => res.2.2.2.2.2 : ℕ) : ℝ) / (M2_V4 : ℝ) := by
      intro s
      have hidx_eq : pairMixIdx B i j = idx := by simp [pairMixIdx, hij, idx]
      have hlen_eq : pairMixLen B i j = en - st := by simp [pairMixLen, hidx_eq, st, en]
      unfold bandXVec
      have hsum_cast : (∑ q : Fin (pairMixLen B i j),
            pairMixWeight B i j q.val * orientedVertR B (pairMixVert B i j q.val) s) =
          ((∑ q : Fin (en - st),
            orientedVert B B.mixK[st + q.val]! s * B.mixW[st + q.val]! : ℕ) : ℝ) / (M2_V4 : ℝ) := by
        rw [Nat.cast_sum, Finset.sum_div]
        have hconv : ∑ q : Fin (pairMixLen B i j),
              pairMixWeight B i j q.val * orientedVertR B (pairMixVert B i j q.val) s =
            ∑ q : Fin (en - st),
              pairMixWeight B i j q.val * orientedVertR B (pairMixVert B i j q.val) s := by
          rw [hlen_eq]
        rw [hconv]
        refine Finset.sum_congr rfl fun q _ => ?_
        simp only [pairMixWeight, orientedVertR, pairMixVert, hij, ↓reduceIte, hidx_eq, st, M2_V4]
        push_cast; ring
      rw [hsum_cast]
      fin_cases s
      · change ((∑ q : Fin (en - st), orientedVert B B.mixK[st + q.val]! 0 * B.mixW[st + q.val]! : ℕ) : ℝ) / (M2_V4 : ℝ) =
            (res.2.2.1 : ℝ) / (M2_V4 : ℝ)
        rw [hacc.2.2.1, Nat.zero_add]
      · change ((∑ q : Fin (en - st), orientedVert B B.mixK[st + q.val]! 1 * B.mixW[st + q.val]! : ℕ) : ℝ) / (M2_V4 : ℝ) =
            (res.2.2.2.1 : ℝ) / (M2_V4 : ℝ)
        rw [hacc.2.2.2.1, Nat.zero_add]
      · change ((∑ q : Fin (en - st), orientedVert B B.mixK[st + q.val]! 2 * B.mixW[st + q.val]! : ℕ) : ℝ) / (M2_V4 : ℝ) =
            (res.2.2.2.2.1 : ℝ) / (M2_V4 : ℝ)
        rw [hacc.2.2.2.2.1, Nat.zero_add]
      · change ((∑ q : Fin (en - st), orientedVert B B.mixK[st + q.val]! 3 * B.mixW[st + q.val]! : ℕ) : ℝ) / (M2_V4 : ℝ) =
            (res.2.2.2.2.2 : ℝ) / (M2_V4 : ℝ)
        rw [hacc.2.2.2.2.2, Nat.zero_add]
    -- Scale conversion for exact integer price inequality!
    set scaleDen : ℕ := if B.isH then 1000 else 991
    have hsd_pos : (0 : ℝ) < (scaleDen : ℝ) := by
      cases hB : B.isH <;> simp [scaleDen, hB]
    have hcMode_eq : cMode B.isH = (scaleDen : ℝ) / 1000 := by
      cases hB : B.isH
      · simp only [cMode, cL_v4, alpha_v4, scaleDen, hB, Bool.false_eq_true, ↓reduceIte]; norm_num
      · simp only [cMode, scaleDen, hB, ↓reduceIte]; norm_num
    have hBMode_eq : BMode B.isH = 778 / (scaleDen : ℝ) := by
      rw [BMode, hcMode_eq]; norm_num [b_v4]; field_simp [hsd_pos.ne']; ring
    have hdStar_eq : dStarMode B.isH = 1334 / (scaleDen : ℝ) := by
      rw [dStarMode, hcMode_eq]; norm_num [b_v4]; field_simp [hsd_pos.ne']; ring
    have hdiff_eq : 4 * BMode B.isH - dStarMode B.isH = 1778 / (scaleDen : ℝ) := by
      rw [hBMode_eq, hdStar_eq]; ring
    have hD_pos : (0 : ℝ) < 2 * (scaleDen : ℝ) * (G_V4 : ℝ) * (G_V4 : ℝ) * (UNIT : ℝ) * (M_V4 : ℝ) := by
      positivity
    -- Bounds on `eLo`, `eHi`, `costInt`, and `logsInt`!
    have heLo_i := hbLo_le_binEnt hG_nat (hleG i)
    have heLo_j := hbLo_le_binEnt hG_nat (hleG j)
    have heHi_i := binEnt_le_hbHi hG_nat (hleG i)
    have heHi_j := binEnt_le_hbHi hG_nat (hleG j)
    have hmLo_i : (B.nodes.map (fun x => hbLo x G_V4))[i.val]! = hbLo B.nodes[i.val]! G_V4 :=
      getElem!_map B.nodes _ i.isLt
    have hmLo_j : (B.nodes.map (fun x => hbLo x G_V4))[j.val]! = hbLo B.nodes[j.val]! G_V4 :=
      getElem!_map B.nodes _ j.isLt
    have hmHi_i : (B.nodes.map (fun x => hbHi x G_V4))[i.val]! = hbHi B.nodes[i.val]! G_V4 :=
      getElem!_map B.nodes _ i.isLt
    have hmHi_j : (B.nodes.map (fun x => hbHi x G_V4))[j.val]! = hbHi B.nodes[j.val]! G_V4 :=
      getElem!_map B.nodes _ j.isLt
    -- Cost upper bound `C x y ≤ costInt x y / (M_V4 * G_V4 * UNIT)`!
    have hC_le : ∀ x y : Fin B.nodes.size,
        ((B.priceA[x.val]! : ℝ) / (M_V4 : ℝ)) * (G.nodes y - s_v4) +
        ((B.priceF[x.val]! : ℝ) / (M_V4 : ℝ)) * (binEnt (G.nodes y) + G.err y - (B.lo : ℝ) / (TICKS_V4 : ℝ)) +
        ((B.priceG[x.val]! : ℝ) / (M_V4 : ℝ)) * ((B.hi : ℝ) / (TICKS_V4 : ℝ) - binEnt (G.nodes y)) ≤
        (((B.priceA[x.val]! : ℤ) * ((B.nodes[y.val]! : ℤ) - (S_GRID_V4 : ℤ)) * (UNIT : ℤ) +
          (B.priceF[x.val]! : ℤ) * (hbHi B.nodes[y.val]! G_V4 + (B.err[y.val]! : ℤ) - (B.lo : ℤ) * 10 * (UNIT : ℤ)) +
          (B.priceG[x.val]! : ℤ) * ((B.hi : ℤ) * 10 * (UNIT : ℤ) - hbLo B.nodes[y.val]! G_V4) : ℤ) : ℝ) /
          ((M_V4 : ℝ) * (G_V4 : ℝ) * (UNIT : ℝ)) := by
      intro x y
      have h1 : G.nodes y - s_v4 = ((B.nodes[y.val]! : ℝ) - (S_GRID_V4 : ℝ)) / (G_V4 : ℝ) := by
        rw [hGn y]; norm_num [s_v4, S_GRID_V4, G_V4]; ring
      have hlo10 : (B.lo : ℝ) / (TICKS_V4 : ℝ) = ((B.lo : ℝ) * 10 * (UNIT : ℝ)) / ((G_V4 : ℝ) * (UNIT : ℝ)) := by
        norm_num [TICKS_V4, G_V4, UNIT]; ring
      have hhi10 : (B.hi : ℝ) / (TICKS_V4 : ℝ) = ((B.hi : ℝ) * 10 * (UNIT : ℝ)) / ((G_V4 : ℝ) * (UNIT : ℝ)) := by
        norm_num [TICKS_V4, G_V4, UNIT]; ring
      have h2 : binEnt (G.nodes y) + G.err y - (B.lo : ℝ) / (TICKS_V4 : ℝ) ≤
          ((hbHi B.nodes[y.val]! G_V4 : ℝ) + (B.err[y.val]! : ℝ) - (B.lo : ℝ) * 10 * (UNIT : ℝ)) /
            ((G_V4 : ℝ) * (UNIT : ℝ)) := by
        have hhi := binEnt_le_hbHi hG_nat (hleG y)
        rw [hGn y, hGe y, hlo10]
        push_cast at hhi ⊢
        linarith [show ((hbHi B.nodes[y.val]! G_V4 : ℝ) + (B.err[y.val]! : ℝ) - (B.lo : ℝ) * 10 * (UNIT : ℝ)) /
            ((G_V4 : ℝ) * (UNIT : ℝ)) =
            (hbHi B.nodes[y.val]! G_V4 : ℝ) / ((G_V4 : ℝ) * (UNIT : ℝ)) +
            (B.err[y.val]! : ℝ) / ((G_V4 : ℝ) * (UNIT : ℝ)) -
            ((B.lo : ℝ) * 10 * (UNIT : ℝ)) / ((G_V4 : ℝ) * (UNIT : ℝ)) by ring]
      have h3 : (B.hi : ℝ) / (TICKS_V4 : ℝ) - binEnt (G.nodes y) ≤
          ((B.hi : ℝ) * 10 * (UNIT : ℝ) - (hbLo B.nodes[y.val]! G_V4 : ℝ)) /
            ((G_V4 : ℝ) * (UNIT : ℝ)) := by
        have hlo := hbLo_le_binEnt hG_nat (hleG y)
        rw [hGn y, hhi10]
        push_cast at hlo ⊢
        linarith [show ((B.hi : ℝ) * 10 * (UNIT : ℝ) - (hbLo B.nodes[y.val]! G_V4 : ℝ)) /
            ((G_V4 : ℝ) * (UNIT : ℝ)) =
            ((B.hi : ℝ) * 10 * (UNIT : ℝ)) / ((G_V4 : ℝ) * (UNIT : ℝ)) -
            (hbLo B.nodes[y.val]! G_V4 : ℝ) / ((G_V4 : ℝ) * (UNIT : ℝ)) by ring]
      have hm1 : ((B.priceA[x.val]! : ℝ) / (M_V4 : ℝ)) * (G.nodes y - s_v4) =
          ((B.priceA[x.val]! : ℝ) * ((B.nodes[y.val]! : ℝ) - (S_GRID_V4 : ℝ)) * (UNIT : ℝ)) /
            ((M_V4 : ℝ) * (G_V4 : ℝ) * (UNIT : ℝ)) := by
        rw [h1]; field_simp [hM_pos.ne', hG_pos.ne', hU_pos.ne']
      have hm2 := mul_le_mul_of_nonneg_left h2 (div_nonneg (Nat.cast_nonneg B.priceF[x.val]!) hM_pos.le)
      have hm3 := mul_le_mul_of_nonneg_left h3 (div_nonneg (Nat.cast_nonneg B.priceG[x.val]!) hM_pos.le)
      push_cast
      have hsp : (((B.priceA[x.val]! : ℝ) * ((B.nodes[y.val]! : ℝ) - (S_GRID_V4 : ℝ)) * (UNIT : ℝ) +
          (B.priceF[x.val]! : ℝ) * ((hbHi B.nodes[y.val]! G_V4 : ℝ) + (B.err[y.val]! : ℝ) - (B.lo : ℝ) * 10 * (UNIT : ℝ)) +
          (B.priceG[x.val]! : ℝ) * ((B.hi : ℝ) * 10 * (UNIT : ℝ) - (hbLo B.nodes[y.val]! G_V4 : ℝ))) /
            ((M_V4 : ℝ) * (G_V4 : ℝ) * (UNIT : ℝ))) =
          ((B.priceA[x.val]! : ℝ) * ((B.nodes[y.val]! : ℝ) - (S_GRID_V4 : ℝ)) * (UNIT : ℝ)) /
            ((M_V4 : ℝ) * (G_V4 : ℝ) * (UNIT : ℝ)) +
          ((B.priceF[x.val]! : ℝ) / (M_V4 : ℝ)) *
            (((hbHi B.nodes[y.val]! G_V4 : ℝ) + (B.err[y.val]! : ℝ) - (B.lo : ℝ) * 10 * (UNIT : ℝ)) /
              ((G_V4 : ℝ) * (UNIT : ℝ))) +
          ((B.priceG[x.val]! : ℝ) / (M_V4 : ℝ)) *
            (((B.hi : ℝ) * 10 * (UNIT : ℝ) - (hbLo B.nodes[y.val]! G_V4 : ℝ)) /
              ((G_V4 : ℝ) * (UNIT : ℝ))) := by
        field_simp [hM_pos.ne', hG_pos.ne', hU_pos.ne']
      rw [hsp, ← hm1]; linarith
    -- Logs lower bound `logsInt / (G_V4^2 * UNIT) ≤ ∑ s, stateProb * log (bandXVec)`!
    set nx := B.nodes[i.val]!; set ny := B.nodes[j.val]!
    set c0 := nx * ny; set c1 := nx * (G_V4 - ny)
    set c2 := (G_V4 - nx) * ny; set c3 := (G_V4 - nx) * (G_V4 - ny)
    have hlog_term : ∀ (c t : ℕ) (ht : 0 < t),
        (((if c == 0 then (0 : ℤ) else (c : ℤ) * logLo t M2_V4) : ℤ) : ℝ) /
          ((G_V4 : ℝ) * (G_V4 : ℝ) * (UNIT : ℝ)) ≤
        ((c : ℝ) / ((G_V4 : ℝ) * (G_V4 : ℝ))) * Real.log ((t : ℝ) / (M2_V4 : ℝ)) := by
      intro c t ht
      by_cases hc : c = 0
      · subst hc; simp
      · have hbeq : (c == 0) = false := beq_false_of_ne hc
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Int.cast_mul, Int.cast_natCast]
        have hql := logLo_le_log ht hM2_nat
        have hmul := mul_le_mul_of_nonneg_left hql (div_nonneg (Nat.cast_nonneg c) (mul_pos hG_pos hG_pos).le)
        have hrew : ((c : ℝ) * (logLo t M2_V4 : ℝ)) / ((G_V4 : ℝ) * (G_V4 : ℝ) * (UNIT : ℝ)) =
            ((c : ℝ) / ((G_V4 : ℝ) * (G_V4 : ℝ))) * ((logLo t M2_V4 : ℝ) / (UNIT : ℝ)) := by ring
        rwa [hrew]
    have hsp_eq :
        stateProb (G.nodes i) (G.nodes j) 0 = (c0 : ℝ) / ((G_V4 : ℝ) * (G_V4 : ℝ)) ∧
        stateProb (G.nodes i) (G.nodes j) 1 = (c1 : ℝ) / ((G_V4 : ℝ) * (G_V4 : ℝ)) ∧
        stateProb (G.nodes i) (G.nodes j) 2 = (c2 : ℝ) / ((G_V4 : ℝ) * (G_V4 : ℝ)) ∧
        stateProb (G.nodes i) (G.nodes j) 3 = (c3 : ℝ) / ((G_V4 : ℝ) * (G_V4 : ℝ)) := by
      have h1x : 1 - G.nodes i = ((G_V4 - nx : ℕ) : ℝ) / (G_V4 : ℝ) := by
        rw [hGn i, Nat.cast_sub (hleG i), sub_div, div_self hG_pos.ne']
      have h1y : 1 - G.nodes j = ((G_V4 - ny : ℕ) : ℝ) / (G_V4 : ℝ) := by
        rw [hGn j, Nat.cast_sub (hleG j), sub_div, div_self hG_pos.ne']
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [stateProb, hGn i, hGn j, c0, nx, ny, Nat.cast_mul]; ring
      · simp only [stateProb, hGn i, h1y, c1, nx, ny, Nat.cast_mul]; ring
      · simp only [stateProb, h1x, hGn j, c2, nx, ny, Nat.cast_mul]; ring
      · simp only [stateProb, h1x, h1y, c3, nx, ny, Nat.cast_mul]; ring
    set logsInt : ℤ :=
      (if c0 == 0 then 0 else (c0 : ℤ) * logLo res.2.2.1 M2_V4) +
      (if c1 == 0 then 0 else (c1 : ℤ) * logLo res.2.2.2.1 M2_V4) +
      (if c2 == 0 then 0 else (c2 : ℤ) * logLo res.2.2.2.2.1 M2_V4) +
      (if c3 == 0 then 0 else (c3 : ℤ) * logLo res.2.2.2.2.2 M2_V4)
    have hlogs_le : (logsInt : ℝ) / ((G_V4 : ℝ) * (G_V4 : ℝ) * (UNIT : ℝ)) ≤
        ∑ s : Fin 4, stateProb (G.nodes i) (G.nodes j) s * Real.log (bandXVec B i j s) := by
      rw [Fin.sum_univ_four, hsp_eq.1, hsp_eq.2.1, hsp_eq.2.2.1, hsp_eq.2.2.2,
          hX_eq 0, hX_eq 1, hX_eq 2, hX_eq 3]
      dsimp only [logsInt, Fin.val_zero, Fin.val_one, Fin.val_two]
      change ((if c0 == 0 then 0 else (c0 : ℤ) * logLo res.2.2.1 M2_V4) +
          (if c1 == 0 then 0 else (c1 : ℤ) * logLo res.2.2.2.1 M2_V4) +
          (if c2 == 0 then 0 else (c2 : ℤ) * logLo res.2.2.2.2.1 M2_V4) +
          (if c3 == 0 then 0 else (c3 : ℤ) * logLo res.2.2.2.2.2 M2_V4) : ℤ) /
            ((G_V4 : ℝ) * (G_V4 : ℝ) * (UNIT : ℝ)) ≤
          (c0 : ℝ) / ((G_V4 : ℝ) * (G_V4 : ℝ)) * Real.log ((res.2.2.1 : ℝ) / (M2_V4 : ℝ)) +
          (c1 : ℝ) / ((G_V4 : ℝ) * (G_V4 : ℝ)) * Real.log ((res.2.2.2.1 : ℝ) / (M2_V4 : ℝ)) +
          (c2 : ℝ) / ((G_V4 : ℝ) * (G_V4 : ℝ)) * Real.log ((res.2.2.2.2.1 : ℝ) / (M2_V4 : ℝ)) +
          (c3 : ℝ) / ((G_V4 : ℝ) * (G_V4 : ℝ)) * Real.log ((res.2.2.2.2.2 : ℝ) / (M2_V4 : ℝ))
      simp only [Int.cast_add, add_div]
      exact add_le_add (add_le_add (add_le_add
        (hlog_term c0 res.2.2.1 ht0) (hlog_term c1 res.2.2.2.1 ht1))
        (hlog_term c2 res.2.2.2.2.1 ht2)) (hlog_term c3 res.2.2.2.2.2 ht3)
    -- Cast `hprice_int` to `ℝ` and divide by `D_price`!
    rw [hmLo_i, hmLo_j, hmHi_i, hmHi_j] at hprice_int
    have hsd_int : (if B.isH then (1000 : ℤ) else 991) = (scaleDen : ℤ) := by
      cases hB : B.isH <;> simp [scaleDen, hB]
    rw [hsd_int] at hprice_int
    have hprice_R :
        4 * (B.hi : ℝ) * (G_V4 : ℝ) * (G_V4 : ℝ) * (UNIT : ℝ) +
        2 * (scaleDen : ℝ) * (G_V4 : ℝ) *
          ((((B.priceA[i.val]! : ℤ) * ((B.nodes[j.val]! : ℤ) - (S_GRID_V4 : ℤ)) * (UNIT : ℤ) +
             (B.priceF[i.val]! : ℤ) * (hbHi B.nodes[j.val]! G_V4 + (B.err[j.val]! : ℤ) - (B.lo : ℤ) * 10 * (UNIT : ℤ)) +
             (B.priceG[i.val]! : ℤ) * ((B.hi : ℤ) * 10 * (UNIT : ℤ) - hbLo B.nodes[j.val]! G_V4) : ℤ) : ℝ) +
           (((B.priceA[j.val]! : ℤ) * ((B.nodes[i.val]! : ℤ) - (S_GRID_V4 : ℤ)) * (UNIT : ℤ) +
             (B.priceF[j.val]! : ℤ) * (hbHi B.nodes[i.val]! G_V4 + (B.err[i.val]! : ℤ) - (B.lo : ℤ) * 10 * (UNIT : ℤ)) +
             (B.priceG[j.val]! : ℤ) * ((B.hi : ℤ) * 10 * (UNIT : ℤ) - hbLo B.nodes[i.val]! G_V4) : ℤ) : ℝ)) ≤
        4 * 778 * (M_V4 : ℝ) * (logsInt : ℝ) +
        1334 * (G_V4 : ℝ) * (M_V4 : ℝ) * ((hbLo B.nodes[i.val]! G_V4 : ℝ) + (hbLo B.nodes[j.val]! G_V4 : ℝ)) -
        1778 * (G_V4 : ℝ) * (M_V4 : ℝ) * ((B.err[i.val]! : ℝ) + (B.err[j.val]! : ℝ)) := by
      exact_mod_cast hprice_int
    have hdiv := div_le_div_of_nonneg_right hprice_R hD_pos.le
    have hdelta_term :
        (4 * (B.hi : ℝ) * (G_V4 : ℝ) * (G_V4 : ℝ) * (UNIT : ℝ)) /
          (2 * (scaleDen : ℝ) * (G_V4 : ℝ) * (G_V4 : ℝ) * (UNIT : ℝ) * (M_V4 : ℝ)) =
        delta_v4 * ((B.hi : ℝ) / (TICKS_V4 : ℝ)) / cMode B.isH := by
      rw [hcMode_eq]
      have hnum : delta_v4 / (TICKS_V4 : ℝ) * 1000 = 2 / (M_V4 : ℝ) := by
        norm_num [delta_v4, TICKS_V4, M_V4]
      field_simp [hsd_pos.ne', hG_pos.ne', hU_pos.ne', hM_pos.ne', hT_pos.ne']
      norm_num [delta_v4, TICKS_V4, M_V4]; ring
    set cIntIJ : ℤ := (B.priceA[i.val]! : ℤ) * ((B.nodes[j.val]! : ℤ) - (S_GRID_V4 : ℤ)) * (UNIT : ℤ) +
        (B.priceF[i.val]! : ℤ) * (hbHi B.nodes[j.val]! G_V4 + (B.err[j.val]! : ℤ) - (B.lo : ℤ) * 10 * (UNIT : ℤ)) +
        (B.priceG[i.val]! : ℤ) * ((B.hi : ℤ) * 10 * (UNIT : ℤ) - hbLo B.nodes[j.val]! G_V4)
    set cIntJI : ℤ := (B.priceA[j.val]! : ℤ) * ((B.nodes[i.val]! : ℤ) - (S_GRID_V4 : ℤ)) * (UNIT : ℤ) +
        (B.priceF[j.val]! : ℤ) * (hbHi B.nodes[i.val]! G_V4 + (B.err[i.val]! : ℤ) - (B.lo : ℤ) * 10 * (UNIT : ℤ)) +
        (B.priceG[j.val]! : ℤ) * ((B.hi : ℤ) * 10 * (UNIT : ℤ) - hbLo B.nodes[i.val]! G_V4)
    have hLHS_rew :
        (4 * (B.hi : ℝ) * (G_V4 : ℝ) * (G_V4 : ℝ) * (UNIT : ℝ) +
          2 * (scaleDen : ℝ) * (G_V4 : ℝ) * ((cIntIJ : ℝ) + (cIntJI : ℝ))) /
          (2 * (scaleDen : ℝ) * (G_V4 : ℝ) * (G_V4 : ℝ) * (UNIT : ℝ) * (M_V4 : ℝ)) =
        delta_v4 * ((B.hi : ℝ) / (TICKS_V4 : ℝ)) / cMode B.isH +
          (cIntIJ : ℝ) / ((M_V4 : ℝ) * (G_V4 : ℝ) * (UNIT : ℝ)) +
          (cIntJI : ℝ) / ((M_V4 : ℝ) * (G_V4 : ℝ) * (UNIT : ℝ)) := by
      rw [add_div, hdelta_term]
      have h2 : (2 * (scaleDen : ℝ) * (G_V4 : ℝ) * ((cIntIJ : ℝ) + (cIntJI : ℝ))) /
          (2 * (scaleDen : ℝ) * (G_V4 : ℝ) * (G_V4 : ℝ) * (UNIT : ℝ) * (M_V4 : ℝ)) =
          (cIntIJ : ℝ) / ((M_V4 : ℝ) * (G_V4 : ℝ) * (UNIT : ℝ)) +
          (cIntJI : ℝ) / ((M_V4 : ℝ) * (G_V4 : ℝ) * (UNIT : ℝ)) := by
        field_simp [hsd_pos.ne', hG_pos.ne', hU_pos.ne', hM_pos.ne']
      linarith
    have hRHS_rew :
        (4 * 778 * (M_V4 : ℝ) * (logsInt : ℝ) +
          1334 * (G_V4 : ℝ) * (M_V4 : ℝ) * ((hbLo B.nodes[i.val]! G_V4 : ℝ) + (hbLo B.nodes[j.val]! G_V4 : ℝ)) -
          1778 * (G_V4 : ℝ) * (M_V4 : ℝ) * ((B.err[i.val]! : ℝ) + (B.err[j.val]! : ℝ))) /
          (2 * (scaleDen : ℝ) * (G_V4 : ℝ) * (G_V4 : ℝ) * (UNIT : ℝ) * (M_V4 : ℝ)) =
        2 * BMode B.isH * ((logsInt : ℝ) / ((G_V4 : ℝ) * (G_V4 : ℝ) * (UNIT : ℝ))) +
        (1 / 2 : ℝ) * dStarMode B.isH *
          ((hbLo B.nodes[i.val]! G_V4 : ℝ) / ((G_V4 * UNIT : ℕ) : ℝ) +
           (hbLo B.nodes[j.val]! G_V4 : ℝ) / ((G_V4 * UNIT : ℕ) : ℝ)) -
        (1 / 2 : ℝ) * (4 * BMode B.isH - dStarMode B.isH) * (G.err i + G.err j) := by
      rw [hdiff_eq, hBMode_eq, hdStar_eq, hGe i, hGe j]
      push_cast; field_simp [hsd_pos.ne', hG_pos.ne', hU_pos.ne', hM_pos.ne']; ring
    rw [hLHS_rew, hRHS_rew] at hdiv
    have hB_nn : 0 ≤ 2 * BMode B.isH := mul_nonneg (by norm_num) (BMode_pos B.isH).le
    have hd_nn : 0 ≤ (1 / 2 : ℝ) * dStarMode B.isH := by
      rw [hdStar_eq]; positivity
    have hstep1 := mul_le_mul_of_nonneg_left hlogs_le hB_nn
    have hstep2 := mul_le_mul_of_nonneg_left (add_le_add heLo_i heLo_j) hd_nn
    rw [← hGn i, ← hGn j] at hstep2
    have hc1 := hC_le i j
    have hc2 := hC_le j i
    dsimp only
    linarith
  -- Assemble all 4 claims (both `i ≤ j` and `i > j`)!
  refine ⟨hVpos, hUpos, hverts_all, hkap0, ?_, ?_⟩
  · intro i j
    -- Reduce to canonical upper pair `(i', j')`
    have hcanon : ∀ (a b : Fin B.nodes.size), a.val ≤ b.val →
        let idx := triIdx B.nodes.size a.val b.val
        let st := B.mixStart[idx]!
        let en := B.mixStart[idx + 1]!
        let flg := B.mask[B.mixK[st]! / 2]!
        (∑ q : Fin (en - st), (B.mixW[st + q.val]! : ℝ) / (M_V4 : ℝ) = 1) ∧
        (∀ q : Fin (en - st), B.mixK[st + q.val]! < 2 * B.v0.size ∧ B.mask[B.mixK[st + q.val]! / 2]! = flg) ∧
        (∀ s : Fin 4, 0 < bandXVec B a b s) := by
      intro a b hab
      rcases hupper a b hab with ⟨hsten, _, hrok, hsw, ht0, ht1, ht2, ht3, _⟩
      set idx := triIdx B.nodes.size a.val b.val
      set st := B.mixStart[idx]!
      set en := B.mixStart[idx + 1]!
      set flg := B.mask[B.mixK[st]! / 2]!
      have hacc := mixAccumAux_spec B B.v0.size flg en (en - st) st true 0 0 0 0 0 (by omega)
      refine ⟨?_, (hacc.1 hrok).2, ?_⟩
      · rw [← Finset.sum_div, ← Nat.cast_sum]
        have hsum_nat : (∑ q : Fin (en - st), B.mixW[st + q.val]!) = M_V4 := by
          have := hacc.2.1; omega
        rw [hsum_nat, div_self hM_pos.ne']
      · intro s
        have hidx_eq : pairMixIdx B a b = idx := by simp [pairMixIdx, hab, idx]
        have hlen_eq : pairMixLen B a b = en - st := by simp [pairMixLen, hidx_eq, st, en]
        unfold bandXVec
        have hsum_cast : (∑ q : Fin (pairMixLen B a b),
              pairMixWeight B a b q.val * orientedVertR B (pairMixVert B a b q.val) s) =
            ((∑ q : Fin (en - st),
              orientedVert B B.mixK[st + q.val]! s * B.mixW[st + q.val]! : ℕ) : ℝ) / (M2_V4 : ℝ) := by
          rw [Nat.cast_sum, Finset.sum_div]
          have hconv : ∑ q : Fin (pairMixLen B a b),
                pairMixWeight B a b q.val * orientedVertR B (pairMixVert B a b q.val) s =
              ∑ q : Fin (en - st),
                pairMixWeight B a b q.val * orientedVertR B (pairMixVert B a b q.val) s := by
            rw [hlen_eq]
          rw [hconv]
          refine Finset.sum_congr rfl fun q _ => ?_
          simp only [pairMixWeight, orientedVertR, pairMixVert, hab, ↓reduceIte, hidx_eq, st, M2_V4]
          push_cast; ring
        rw [hsum_cast]
        fin_cases s
        · have h0 : ∑ q : Fin (en - st), orientedVert B B.mixK[st + q.val]! 0 * B.mixW[st + q.val]! =
              (mixAccumAux B B.v0.size flg en (en - st) st true 0 0 0 0 0).2.2.1 := by
            have := hacc.2.2.1; omega
          change 0 < ((∑ q : Fin (en - st), orientedVert B B.mixK[st + q.val]! 0 * B.mixW[st + q.val]! : ℕ) : ℝ) / (M2_V4 : ℝ)
          rw [h0]; exact div_pos (Nat.cast_pos.mpr ht0) hM2_pos
        · have h1 : ∑ q : Fin (en - st), orientedVert B B.mixK[st + q.val]! 1 * B.mixW[st + q.val]! =
              (mixAccumAux B B.v0.size flg en (en - st) st true 0 0 0 0 0).2.2.2.1 := by
            have := hacc.2.2.2.1; omega
          change 0 < ((∑ q : Fin (en - st), orientedVert B B.mixK[st + q.val]! 1 * B.mixW[st + q.val]! : ℕ) : ℝ) / (M2_V4 : ℝ)
          rw [h1]; exact div_pos (Nat.cast_pos.mpr ht1) hM2_pos
        · have h2 : ∑ q : Fin (en - st), orientedVert B B.mixK[st + q.val]! 2 * B.mixW[st + q.val]! =
              (mixAccumAux B B.v0.size flg en (en - st) st true 0 0 0 0 0).2.2.2.2.1 := by
            have := hacc.2.2.2.2.1; omega
          change 0 < ((∑ q : Fin (en - st), orientedVert B B.mixK[st + q.val]! 2 * B.mixW[st + q.val]! : ℕ) : ℝ) / (M2_V4 : ℝ)
          rw [h2]; exact div_pos (Nat.cast_pos.mpr ht2) hM2_pos
        · have h3 : ∑ q : Fin (en - st), orientedVert B B.mixK[st + q.val]! 3 * B.mixW[st + q.val]! =
              (mixAccumAux B B.v0.size flg en (en - st) st true 0 0 0 0 0).2.2.2.2.2 := by
            have := hacc.2.2.2.2.2; omega
          change 0 < ((∑ q : Fin (en - st), orientedVert B B.mixK[st + q.val]! 3 * B.mixW[st + q.val]! : ℕ) : ℝ) / (M2_V4 : ℝ)
          rw [h3]; exact div_pos (Nat.cast_pos.mpr ht3) hM2_pos
    by_cases hij : i.val ≤ j.val
    · rcases hcanon i j hij with ⟨hsum, hkv, hXpos⟩
      have hidx : pairMixIdx B i j = triIdx B.nodes.size i.val j.val := by simp [pairMixIdx, hij]
      have hlen : pairMixLen B i j = B.mixStart[triIdx B.nodes.size i.val j.val + 1]! - B.mixStart[triIdx B.nodes.size i.val j.val]! := by
        simp [pairMixLen, hidx]
      refine ⟨?_, fun q => by unfold pairMixWeight; positivity, fun q => ?_, hXpos⟩
      · rw [← hsum]
        refine Finset.sum_equiv (finCongr hlen) (fun _ => by simp) fun q _ => ?_
        simp [pairMixWeight, hidx]
      · have hq := hkv ⟨q.val, by rw [← hlen]; exact q.isLt⟩
        refine ⟨pairMixVert_lt B i j q.val B.v0.size (by simpa [hidx] using hq.1), ?_⟩
        rw [pairMixVert_div2]
        simpa [bandFlag, hidx] using hq.2
    · have hji : j.val ≤ i.val := by omega
      rcases hcanon j i hji with ⟨hsum, hkv, hXpos⟩
      have hidx : pairMixIdx B i j = triIdx B.nodes.size j.val i.val := by simp [pairMixIdx, hij]
      have hlen : pairMixLen B i j = B.mixStart[triIdx B.nodes.size j.val i.val + 1]! - B.mixStart[triIdx B.nodes.size j.val i.val]! := by
        simp [pairMixLen, hidx]
      refine ⟨?_, fun q => by unfold pairMixWeight; positivity, fun q => ?_, fun s => ?_⟩
      · rw [← hsum]
        refine Finset.sum_equiv (finCongr hlen) (fun _ => by simp) fun q _ => ?_
        simp [pairMixWeight, hidx]
      · have hq := hkv ⟨q.val, by rw [← hlen]; exact q.isLt⟩
        refine ⟨pairMixVert_lt B i j q.val B.v0.size (by simpa [hidx] using hq.1), ?_⟩
        rw [pairMixVert_div2]
        simpa [bandFlag, hidx] using hq.2
      · rw [bandXVec_swap B (by omega : j.val < i.val) s]; exact hXpos (swapIdx s)
  · intro k₁ k₂
    by_cases h12 : k₁.val ≤ k₂.val
    · exact (hupper k₁ k₂ h12).2.2.2.2.2.2.2.2
    · have h21 : k₂.val ≤ k₁.val := by omega
      have h := (hupper k₂ k₁ h21).2.2.2.2.2.2.2.2
      have hlog_eq : (∑ s : Fin 4, stateProb (G.nodes k₁) (G.nodes k₂) s * Real.log (bandXVec B k₁ k₂ s)) =
          ∑ s : Fin 4, stateProb (G.nodes k₂) (G.nodes k₁) s * Real.log (bandXVec B k₂ k₁ s) := by
        simp only [Fin.sum_univ_four]
        rw [bandXVec_swap B (by omega : k₂.val < k₁.val) 0,
            bandXVec_swap B (by omega : k₂.val < k₁.val) 1,
            bandXVec_swap B (by omega : k₂.val < k₁.val) 2,
            bandXVec_swap B (by omega : k₂.val < k₁.val) 3,
            stateProb_swap (G.nodes k₁) (G.nodes k₂) 0,
            stateProb_swap (G.nodes k₁) (G.nodes k₂) 1,
            stateProb_swap (G.nodes k₁) (G.nodes k₂) 2,
            stateProb_swap (G.nodes k₁) (G.nodes k₂) 3]
        have hs0 : swapIdx 0 = 0 := rfl
        have hs1 : swapIdx 1 = 2 := rfl
        have hs2 : swapIdx 2 = 1 := rfl
        have hs3 : swapIdx 3 = 3 := rfl
        rw [hs0, hs1, hs2, hs3]; ring
      dsimp only at h ⊢
      rw [hlog_eq]
      linarith

/-! ### 5. Soundness of `checkTableV4` -/

/-- Oriented vertex `k < 2 * V` real 4-vector and constant tail tag `σ` (zero at state 0). -/
noncomputable def orientedTag4 (B : BandV4) (k : ℕ) (s : Fin 4) : ℝ :=
  if s = 0 then 0 else orientedTagR B k

lemma kCellL_swapLeft (x y tx ty : Fin 4 → ℝ) (htx : ∀ s, tx (swapIdx s) = tx s) (p : Fin 4 × Fin 4) :
    kCellL (fun s => x (swapIdx s)) y tx ty p = kCellL x y tx ty (swapIdx p.1, p.2) := by
  have h12 : tx 1 = tx 2 := by simpa [swapIdx] using htx 2
  unfold kCellL
  rcases p with ⟨d, f⟩
  fin_cases d <;> fin_cases f <;> simp [swapIdx, h12]

lemma kCellL_swapRight (x y tx ty : Fin 4 → ℝ) (hty : ∀ s, ty (swapIdx s) = ty s) (p : Fin 4 × Fin 4) :
    kCellL x (fun s => y (swapIdx s)) tx ty p = kCellL x y tx ty (p.1, swapIdx p.2) := by
  have h12 : ty 1 = ty 2 := by simpa [swapIdx] using hty 2
  unfold kCellL
  rcases p with ⟨d, f⟩
  fin_cases d <;> fin_cases f <;> simp [swapIdx, h12]

lemma kCellH_swapLeft (sec : SecParams) (κ : ℝ) (isSpec : Bool)
    (x y tx ty : Fin 4 → ℝ) (htx : ∀ s, tx (swapIdx s) = tx s) (p : Fin 4 × Fin 4) :
    kCellH sec κ isSpec (fun s => x (swapIdx s)) y tx ty p =
      kCellH sec κ isSpec x y tx ty (swapIdx p.1, p.2) := by
  have h12 : tx 1 = tx 2 := by simpa [swapIdx] using htx 2
  unfold kCellH
  rcases p with ⟨d, f⟩
  fin_cases d <;> fin_cases f <;> simp [swapIdx, h12, psiState, isMidPair, tTail]

lemma kCellH_swapRight (sec : SecParams) (κ : ℝ) (isSpec : Bool)
    (x y tx ty : Fin 4 → ℝ) (hty : ∀ s, ty (swapIdx s) = ty s) (p : Fin 4 × Fin 4) :
    kCellH sec κ isSpec x (fun s => y (swapIdx s)) tx ty p =
      kCellH sec κ isSpec x y tx ty (p.1, swapIdx p.2) := by
  have h12 : ty 1 = ty 2 := by simpa [swapIdx] using hty 2
  unfold kCellH
  rcases p with ⟨d, f⟩
  fin_cases d <;> fin_cases f <;> simp [swapIdx, h12, psiState, isMidPair, tTail]

lemma kCellL_symm (x y tx ty : Fin 4 → ℝ) (p : Fin 4 × Fin 4) :
    kCellL y x ty tx p = kCellL x y tx ty (p.2, p.1) := by
  unfold kCellL
  rcases p with ⟨d, f⟩
  fin_cases d <;> fin_cases f <;> simp [mul_comm]

lemma kCellH_symm (sec : SecParams) (κ : ℝ) (isSpec : Bool)
    (x y tx ty : Fin 4 → ℝ) (p : Fin 4 × Fin 4) :
    kCellH sec κ isSpec y x ty tx p = kCellH sec κ isSpec x y tx ty (p.2, p.1) := by
  unfold kCellH
  rcases p with ⟨d, f⟩
  fin_cases d <;> fin_cases f <;> simp [isMidPair, mul_comm]

/-- Helper: `checkPassWith` acceptance implies `TwoExpPred` on every unswapped pair `k ≤ j < V`
matching `good` (Mode L). Completely parametric in `tagMat, F0..F2, f0..f3` so `upperExpInt`
and `Array.ofFn` never appear in the proof term! -/
lemma checkPass_vertex_sound_L {σ : Type} (B : BandV4) (hL : B.isH = false)
    (hUpos : 0 < B.uniqTags.size)
    (hverts : ∀ v, v < B.v0.size →
      0 < B.v0[v]! ∧ 0 < B.v1[v]! ∧ 0 < B.v2[v]! ∧ 0 < B.v3[v]! ∧
      B.tagIdx[v]! < B.uniqTags.size ∧ B.mask[v]! = false)
    (proposeFn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ →
      (ℕ → ℕ → σ) × (ℕ → ℕ → σ → Option ((ℕ × ℕ × ℕ × ℕ × ℕ) × σ)))
    (tagMat : Array ℕ) (F0 F1 F2 : ℕ) (f0 f1 f2 f3 : Array ℕ)
    (hok : checkPassWith logTab4096 proposeFn B false tagMat F0 F1 F2 f0 f1 f2 f3 = true) :
    ∀ j k : ℕ, k ≤ j → j < B.v0.size →
      TwoExpPred (BMode false) (BMode false)
        (group6 (kCellL (orientedVertR B (2 * j)) (orientedVertR B (2 * k))
          (orientedTag4 B (2 * j)) (orientedTag4 B (2 * k)))) := by
  unfold checkPassWith at hok
  simp only [hL, Bool.false_eq_true, ↓reduceIte, Bool.false_and] at hok
  rcases if_not_false_eq_true hok with ⟨htm_t, hok1⟩
  rcases if_not_false_eq_true hok1 with ⟨hF_t, hok2⟩
  rcases if_not_false_eq_true hok2 with ⟨hfac_t, hok3⟩
  have htm_all := allNat_spec htm_t
  rcases of_decide_eq_true hF_t with ⟨hF0_eq, hF1_eq, hF2_eq⟩
  have hfac_all := allNat_spec hfac_t
  have houter := allNat_spec hok3
  have hM_pos : (0 : ℝ) < (M_V4 : ℝ) := by norm_num [M_V4]
  have hD_pos : (0 : ℝ) < (DEN : ℝ) := by norm_num [DEN]
  have hD2_pos : (0 : ℝ) < (D2 : ℝ) := by norm_num [D2, DEN]
  have hD2_nat : 0 < D2 := by norm_num [D2, DEN]
  have hU_pos : (0 : ℝ) < (UNIT : ℝ) := by norm_num [UNIT]
  intro j k hkj hj
  have hk : k < B.v0.size := by omega
  have hvj := hverts j hj
  have hvk := hverts k hk
  have hjk := allNat_spec (houter j hj) k (by omega)
  have hmk : ((B.mask[j]! && B.mask[k]!) != false) = false := by
    simp [hvj.2.2.2.2.2, hvk.2.2.2.2.2]
  rw [hmk, ite_eq_right (fun h => absurd h Bool.false_ne_true)] at hjk
  -- Unpack tag bound for `(tagIdx[j], tagIdx[k])`!
  set U := B.uniqTags.size
  set idxT := B.tagIdx[j]! * U + B.tagIdx[k]!
  have hidxT_lt : idxT < U * U := by
    have h1 : B.tagIdx[j]! * U + B.tagIdx[k]! < B.tagIdx[j]! * U + U := Nat.add_lt_add_left hvk.2.2.2.2.1 _
    have h2 : B.tagIdx[j]! * U + U = (B.tagIdx[j]! + 1) * U := by ring
    have h3 : (B.tagIdx[j]! + 1) * U ≤ U * U := Nat.mul_le_mul_right U hvj.2.2.2.2.1
    omega
  have htag_dec : 0 < tagMat[idxT]! ∧
      ceildivInt (3112 * (B.uniqTags[idxT / U]! * B.uniqTags[idxT % U]!) * (UNIT : ℤ)) (3112 * M2_V4) ≤
        quicklogLoWith logTab4096 tagMat[idxT]! DEN :=
    of_decide_eq_true (htm_all idxT hidxT_lt)
  have hdiv_eq : idxT / U = B.tagIdx[j]! := by
    have : idxT = B.tagIdx[k]! + U * B.tagIdx[j]! := by dsimp only [idxT]; ring
    rw [this, Nat.add_mul_div_left _ _ hUpos, Nat.div_eq_of_lt hvk.2.2.2.2.1, Nat.zero_add]
  have hmod_eq : idxT % U = B.tagIdx[k]! := by
    have : idxT = B.tagIdx[k]! + U * B.tagIdx[j]! := by dsimp only [idxT]; ring
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hvk.2.2.2.2.1]
  rw [hdiv_eq, hmod_eq] at htag_dec
  rcases htag_dec with ⟨hpTag_pos, hpTag_le⟩
  set pTag := tagMat[idxT]!
  have hexp_tag : Real.exp (orientedTagR B (2 * j) * orientedTagR B (2 * k)) ≤
      (pTag : ℝ) / (DEN : ℝ) := by
    have h1 := upperExp_sound hpTag_pos hpTag_le
    have h2 := ceildivInt_ge_div (a := 3112 * (B.uniqTags[B.tagIdx[j]!]! * B.uniqTags[B.tagIdx[k]!]!) * (UNIT : ℤ))
      (b := 3112 * M2_V4) (by norm_num [M2_V4, M_V4])
    have hrat : orientedTagR B (2 * j) * orientedTagR B (2 * k) =
        (((3112 * (B.uniqTags[B.tagIdx[j]!]! * B.uniqTags[B.tagIdx[k]!]!) * (UNIT : ℤ) : ℤ) : ℝ) /
          ((3112 * M2_V4 : ℕ) : ℝ)) / (UNIT : ℝ) := by
      simp only [orientedTagR, Nat.mul_div_right _ (by omega : 0 < 2), M2_V4]
      push_cast; field_simp [hM_pos.ne', hU_pos.ne']
    have hle_y : orientedTagR B (2 * j) * orientedTagR B (2 * k) ≤
        ((ceildivInt (3112 * (B.uniqTags[B.tagIdx[j]!]! * B.uniqTags[B.tagIdx[k]!]!) * (UNIT : ℤ))
          (3112 * M2_V4) : ℤ) : ℝ) / (UNIT : ℝ) := by
      rw [hrat]; exact div_le_div_of_nonneg_right h2 hU_pos.le
    exact (Real.exp_le_exp.mpr hle_y).trans h1
  -- Identify `f_s[j] = B.v_s[j]! * 1000` and `F0 = F1 = F2 = DEN`, then apply `check6_core_sound`!
  rcases of_decide_eq_true (hfac_all j hj) with ⟨hf0j, hf1j, hf2j, hf3j⟩
  rcases of_decide_eq_true (hfac_all k hk) with ⟨hf0k, hf1k, hf2k, hf3k⟩
  set x := B.v0[j]! * 1000; set y := B.v1[j]! * 1000; set z := B.v2[j]! * 1000; set t := B.v3[j]! * 1000
  set p := B.v0[k]! * 1000; set q := B.v1[k]! * 1000; set r := B.v2[k]! * 1000; set s := B.v3[k]! * 1000
  set common := pTag * DEN
  set last := pTag * (DEN * (t * (q + r) + (y + z) * s) + DEN * (t * s))
  set w0 := x * p
  set w1 := ceildivNat (y * q * common) D2
  set w2 := ceildivNat (y * r * common) D2
  set w3 := ceildivNat (z * q * common) D2
  set w4 := ceildivNat (z * r * common) D2
  set w5 := ceildivNat last D2
  rw [hF0_eq, hF1_eq, hF2_eq, hf0j, hf1j, hf2j, hf3j, hf0k, hf1k, hf2k, hf3k] at hjk
  have hchk_or := if_then_true_eq_true_dec hjk
  have hw_pos : 0 < w0 ∧ 0 < w1 ∧ 0 < w2 ∧ 0 < w3 ∧ 0 < w4 ∧ 0 < w5 := by
    have h1000 : 0 < (1000 : ℕ) := by decide
    have hx : 0 < x := Nat.mul_pos hvj.1 h1000
    have hy : 0 < y := Nat.mul_pos hvj.2.1 h1000
    have hz : 0 < z := Nat.mul_pos hvj.2.2.1 h1000
    have ht : 0 < t := Nat.mul_pos hvj.2.2.2.1 h1000
    have hp : 0 < p := Nat.mul_pos hvk.1 h1000
    have hq : 0 < q := Nat.mul_pos hvk.2.1 h1000
    have hr : 0 < r := Nat.mul_pos hvk.2.2.1 h1000
    have hs : 0 < s := Nat.mul_pos hvk.2.2.2.1 h1000
    have hcom : 0 < common := Nat.mul_pos hpTag_pos (by norm_num [DEN])
    have hlast : 0 < last := Nat.mul_pos hpTag_pos (Nat.add_pos_right _ (Nat.mul_pos (by norm_num [DEN]) (Nat.mul_pos ht hs)))
    exact ⟨Nat.mul_pos hx hp, ceildivNat_pos (Nat.mul_pos (Nat.mul_pos hy hq) hcom) hD2_nat,
      ceildivNat_pos (Nat.mul_pos (Nat.mul_pos hy hr) hcom) hD2_nat,
      ceildivNat_pos (Nat.mul_pos (Nat.mul_pos hz hq) hcom) hD2_nat,
      ceildivNat_pos (Nat.mul_pos (Nat.mul_pos hz hr) hcom) hD2_nat,
      ceildivNat_pos hlast hD2_nat⟩
  have htbl_w := check6_core_sound (w0 := w0) (w1 := w1) (w2 := w2) (w3 := w3) (w4 := w4) (w5 := w5)
    (B := 3112) (T := 3112) (N := 3964) hw_pos (by decide) (by decide) (by decide) (by decide) hchk_or
  have hB_eq : ((3112 : ℕ) : ℝ) / ((3964 : ℕ) : ℝ) = BMode false := by
    norm_num [BMode, cMode, cL_v4, b_v4, alpha_v4]
  rw [hB_eq] at htbl_w
  -- Bound `group6 (kCellL ...) c ≤ w_c / D2` for all `c : Fin 6`!
  have hov0 : ∀ u : ℕ, orientedVertR B (2 * u) 0 = ((B.v0[u]! * 1000 : ℕ) : ℝ) / (DEN : ℝ) := fun u => by
    simp only [orientedVertR, orientedVert, Nat.mul_div_right _ (by omega : 0 < 2)]
    push_cast; norm_num [M_V4, DEN]; ring
  have hov1 : ∀ u : ℕ, orientedVertR B (2 * u) 1 = ((B.v1[u]! * 1000 : ℕ) : ℝ) / (DEN : ℝ) := fun u => by
    simp only [orientedVertR, orientedVert, Nat.mul_div_right _ (by omega : 0 < 2), Nat.mul_mod_right, beq_self_eq_true, ↓reduceIte]
    push_cast; norm_num [M_V4, DEN]; ring
  have hov2 : ∀ u : ℕ, orientedVertR B (2 * u) 2 = ((B.v2[u]! * 1000 : ℕ) : ℝ) / (DEN : ℝ) := fun u => by
    simp only [orientedVertR, orientedVert, Nat.mul_div_right _ (by omega : 0 < 2), Nat.mul_mod_right, beq_self_eq_true, ↓reduceIte]
    push_cast; norm_num [M_V4, DEN]; ring
  have hov3 : ∀ u : ℕ, orientedVertR B (2 * u) 3 = ((B.v3[u]! * 1000 : ℕ) : ℝ) / (DEN : ℝ) := fun u => by
    simp only [orientedVertR, orientedVert, Nat.mul_div_right _ (by omega : 0 < 2)]
    push_cast; norm_num [M_V4, DEN]; ring
  have hD2_sq : (D2 : ℝ) = (DEN : ℝ) * (DEN : ℝ) := by norm_num [D2, DEN]
  have hle_cells : ∀ c : Fin 6,
      group6 (kCellL (orientedVertR B (2 * j)) (orientedVertR B (2 * k))
        (orientedTag4 B (2 * j)) (orientedTag4 B (2 * k))) c ≤
      (![(w0 : ℝ) / (D2 : ℝ), (w1 : ℝ) / (D2 : ℝ), (w2 : ℝ) / (D2 : ℝ),
         (w3 : ℝ) / (D2 : ℝ), (w4 : ℝ) / (D2 : ℝ), (w5 : ℝ) / (D2 : ℝ)] c) := by
    have hcell_tail : ∀ (a b : ℕ),
        ((a : ℝ) / (DEN : ℝ)) * ((b : ℝ) / (DEN : ℝ)) * Real.exp (orientedTagR B (2 * j) * orientedTagR B (2 * k)) ≤
        ((ceildivNat (a * b * common) D2 : ℕ) : ℝ) / (D2 : ℝ) := by
      intro a b
      have h1 := mul_le_mul_of_nonneg_left hexp_tag (by positivity : 0 ≤ ((a : ℝ) / (DEN : ℝ)) * ((b : ℝ) / (DEN : ℝ)))
      have h2 := div_le_div_of_nonneg_right (ceildivNat_ge_div (a := a * b * common) hD2_nat) hD2_pos.le
      have hrew : ((a : ℝ) / (DEN : ℝ)) * ((b : ℝ) / (DEN : ℝ)) * ((pTag : ℝ) / (DEN : ℝ)) =
          (((a * b * common : ℕ) : ℝ) / (D2 : ℝ)) / (D2 : ℝ) := by
        simp only [common, Nat.cast_mul, hD2_sq]; field_simp [hD_pos.ne']
      rw [hrew] at h1
      exact h1.trans h2
    have h10 : (1 : Fin 4) ≠ 0 := by decide
    have h20 : (2 : Fin 4) ≠ 0 := by decide
    have h30 : (3 : Fin 4) ≠ 0 := by decide
    intro c; fin_cases c
    · change kCellL (orientedVertR B (2 * j)) (orientedVertR B (2 * k))
          (orientedTag4 B (2 * j)) (orientedTag4 B (2 * k)) (0, 0) ≤ (w0 : ℝ) / (D2 : ℝ)
      simp only [kCellL, ↓reduceIte, hov0 j, hov0 k, w0, x, p, Nat.cast_mul, hD2_sq]
      field_simp [hD_pos.ne']; exact le_rfl
    · change kCellL _ _ _ _ (1, 1) ≤ (w1 : ℝ) / (D2 : ℝ)
      simp only [kCellL, Prod.mk.injEq, h10, and_self, ↓reduceIte, orientedTag4, hov1 j, hov1 k]
      exact hcell_tail y q
    · change kCellL _ _ _ _ (1, 2) ≤ (w2 : ℝ) / (D2 : ℝ)
      simp only [kCellL, Prod.mk.injEq, h10, h20, and_self, ↓reduceIte, orientedTag4, hov1 j, hov2 k]
      exact hcell_tail y r
    · change kCellL _ _ _ _ (2, 1) ≤ (w3 : ℝ) / (D2 : ℝ)
      simp only [kCellL, Prod.mk.injEq, h10, h20, and_self, ↓reduceIte, orientedTag4, hov2 j, hov1 k]
      exact hcell_tail z q
    · change kCellL _ _ _ _ (2, 2) ≤ (w4 : ℝ) / (D2 : ℝ)
      simp only [kCellL, Prod.mk.injEq, h20, and_self, ↓reduceIte, orientedTag4, hov2 j, hov2 k]
      exact hcell_tail z r
    · change kCellL _ _ _ _ (1, 3) + kCellL _ _ _ _ (2, 3) + kCellL _ _ _ _ (3, 1) +
          kCellL _ _ _ _ (3, 2) + kCellL _ _ _ _ (3, 3) ≤ (w5 : ℝ) / (D2 : ℝ)
      simp only [kCellL, Prod.mk.injEq, h10, h20, h30, and_self, ↓reduceIte,
        orientedTag4, hov1 j, hov2 j, hov3 j, hov1 k, hov2 k, hov3 k]
      have hfac : ((y : ℝ) / (DEN : ℝ)) * ((s : ℝ) / (DEN : ℝ)) * Real.exp (orientedTagR B (2 * j) * orientedTagR B (2 * k)) +
          ((z : ℝ) / (DEN : ℝ)) * ((s : ℝ) / (DEN : ℝ)) * Real.exp (orientedTagR B (2 * j) * orientedTagR B (2 * k)) +
          ((t : ℝ) / (DEN : ℝ)) * ((q : ℝ) / (DEN : ℝ)) * Real.exp (orientedTagR B (2 * j) * orientedTagR B (2 * k)) +
          ((t : ℝ) / (DEN : ℝ)) * ((r : ℝ) / (DEN : ℝ)) * Real.exp (orientedTagR B (2 * j) * orientedTagR B (2 * k)) +
          ((t : ℝ) / (DEN : ℝ)) * ((s : ℝ) / (DEN : ℝ)) * Real.exp (orientedTagR B (2 * j) * orientedTagR B (2 * k)) =
          (((t * (q + r) + (y + z) * s + t * s : ℕ) : ℝ) / (D2 : ℝ)) *
            Real.exp (orientedTagR B (2 * j) * orientedTagR B (2 * k)) := by
        simp only [Nat.cast_add, Nat.cast_mul, hD2_sq]; field_simp [hD_pos.ne']; ring
      rw [hfac]
      have h1 := mul_le_mul_of_nonneg_left hexp_tag (by positivity : 0 ≤ ((t * (q + r) + (y + z) * s + t * s : ℕ) : ℝ) / (D2 : ℝ))
      have h2 := div_le_div_of_nonneg_right (ceildivNat_ge_div (a := last) hD2_nat) hD2_pos.le
      have hrew : (((t * (q + r) + (y + z) * s + t * s : ℕ) : ℝ) / (D2 : ℝ)) * ((pTag : ℝ) / (DEN : ℝ)) =
          (((last : ℕ) : ℝ) / (D2 : ℝ)) / (D2 : ℝ) := by
        simp only [last, Nat.cast_mul, Nat.cast_add, hD2_sq]; field_simp [hD_pos.ne']
      rw [hrew] at h1
      exact h1.trans h2
  have hgk_pos : ∀ c : Fin 6, 0 < group6 (kCellL (orientedVertR B (2 * j)) (orientedVertR B (2 * k))
      (orientedTag4 B (2 * j)) (orientedTag4 B (2 * k))) c := by
    have h1000 : 0 < (1000 : ℕ) := by decide
    have hpos_v : ∀ (u : ℕ) (s : Fin 4), u < B.v0.size → 0 < orientedVertR B (2 * u) s := by
      intro u s hu
      have hvu := hverts u hu
      fin_cases s
      · change 0 < orientedVertR B (2 * u) 0; rw [hov0 u]; exact div_pos (Nat.cast_pos.mpr (Nat.mul_pos hvu.1 h1000)) hD_pos
      · change 0 < orientedVertR B (2 * u) 1; rw [hov1 u]; exact div_pos (Nat.cast_pos.mpr (Nat.mul_pos hvu.2.1 h1000)) hD_pos
      · change 0 < orientedVertR B (2 * u) 2; rw [hov2 u]; exact div_pos (Nat.cast_pos.mpr (Nat.mul_pos hvu.2.2.1 h1000)) hD_pos
      · change 0 < orientedVertR B (2 * u) 3; rw [hov3 u]; exact div_pos (Nat.cast_pos.mpr (Nat.mul_pos hvu.2.2.2.1 h1000)) hD_pos
    have h10 : (1 : Fin 4) ≠ 0 := by decide
    have h20 : (2 : Fin 4) ≠ 0 := by decide
    have h30 : (3 : Fin 4) ≠ 0 := by decide
    intro c; fin_cases c
    · simp only [group6, kCellL, ↓reduceIte]; exact mul_pos (hpos_v j 0 hj) (hpos_v k 0 hk)
    · simp only [group6, kCellL, Prod.mk.injEq, h10, and_self, ↓reduceIte]
      exact mul_pos (mul_pos (hpos_v j 1 hj) (hpos_v k 1 hk)) (Real.exp_pos _)
    · simp only [group6, kCellL, Prod.mk.injEq, h10, h20, and_self, ↓reduceIte]
      exact mul_pos (mul_pos (hpos_v j 1 hj) (hpos_v k 2 hk)) (Real.exp_pos _)
    · simp only [group6, kCellL, Prod.mk.injEq, h10, h20, and_self, ↓reduceIte]
      exact mul_pos (mul_pos (hpos_v j 2 hj) (hpos_v k 1 hk)) (Real.exp_pos _)
    · simp only [group6, kCellL, Prod.mk.injEq, h20, and_self, ↓reduceIte]
      exact mul_pos (mul_pos (hpos_v j 2 hj) (hpos_v k 2 hk)) (Real.exp_pos _)
    · simp only [group6, kCellL, Prod.mk.injEq, h10, h20, h30, and_self, ↓reduceIte]
      exact add_pos (add_pos (add_pos (add_pos
        (mul_pos (mul_pos (hpos_v j 1 hj) (hpos_v k 3 hk)) (Real.exp_pos _))
        (mul_pos (mul_pos (hpos_v j 2 hj) (hpos_v k 3 hk)) (Real.exp_pos _)))
        (mul_pos (mul_pos (hpos_v j 3 hj) (hpos_v k 1 hk)) (Real.exp_pos _)))
        (mul_pos (mul_pos (hpos_v j 3 hj) (hpos_v k 2 hk)) (Real.exp_pos _)))
        (mul_pos (mul_pos (hpos_v j 3 hj) (hpos_v k 3 hk)) (Real.exp_pos _))
  exact TwoExpTable_imp_TwoExpPred (BMode_pos false) (BMode_pos false) hgk_pos
    (htbl_w.mono (BMode_pos false).le (BMode_pos false).le hgk_pos hle_cells)

/-- Factored cell-by-cell comparison for Mode H, keeping each proof well within default heartbeats. -/
lemma checkPass_H_pair_bound (B : BandV4) (sec : SecParams) (good : Bool) (j k : ℕ)
    (xA yC pTag F0 F1 F2 f0j f1j f2j f3j f0k f1k f2k f3k : ℕ)
    (hxA_pos : 0 < xA) (hyC_pos : 0 < yC)
    (hAI_eq : (if good then sec.A₁ else sec.A₀) = (xA : ℝ) / (TICKS_V4 : ℝ))
    (hCI_eq : (if good then sec.C₁ else sec.C₀) = (yC : ℝ) / (TICKS_V4 : ℝ))
    (hvj : 0 < B.v0[j]! ∧ 0 < B.v1[j]! ∧ 0 < B.v2[j]! ∧ 0 < B.v3[j]!)
    (hvk : 0 < B.v0[k]! ∧ 0 < B.v1[k]! ∧ 0 < B.v2[k]! ∧ 0 < B.v3[k]!)
    (β : ℝ) (hβ_pos : 0 < β) (hβ_eq : β = if good then BMode true - 2 * alpha_v4 else BMode true)
    (hF0_exp : Real.exp ((-(alpha_v4 / 2) * Real.log ((xA : ℝ) / (yC : ℝ)) +
        (if good then ((B.kap : ℝ) / (KAP_DEN : ℝ)) * (1 / 16 : ℝ) else 0)) / β) ≤ (F0 : ℝ) / (DEN : ℝ))
    (hF1_exp : Real.exp ((if good then ((B.kap : ℝ) / (KAP_DEN : ℝ)) * (-3 / 16 : ℝ) else 0) / β) ≤ (F1 : ℝ) / (DEN : ℝ))
    (hF2_exp : Real.exp ((if good then ((B.kap : ℝ) / (KAP_DEN : ℝ)) * (9 / 16 : ℝ) else 0) / β) ≤ (F2 : ℝ) / (DEN : ℝ))
    (hexp_tag : Real.exp (BMode true * (orientedTagR B (2 * j) * orientedTagR B (2 * k)) / β) ≤ (pTag : ℝ) / (DEN : ℝ))
    (hfj0 : orientedVertR B (2 * j) 0 * ((xA : ℝ) / (TICKS_V4 : ℝ)) ^ (-(alpha_v4 / BMode true)) ≤ (f0j : ℝ) / (DEN : ℝ))
    (hfj1 : Real.exp ((BMode true * Real.log (orientedVertR B (2 * j) 1) - alpha_v4 * Real.log ((yC : ℝ) / (TICKS_V4 : ℝ)) -
        (if good then 2 * alpha_v4 * Real.log (tTail sec.ρ 1) else 0)) / β) ≤ (f1j : ℝ) / (DEN : ℝ))
    (hfj2 : Real.exp ((BMode true * Real.log (orientedVertR B (2 * j) 2) - alpha_v4 * Real.log ((yC : ℝ) / (TICKS_V4 : ℝ)) -
        (if good then 2 * alpha_v4 * Real.log (tTail sec.ρ 2) else 0)) / β) ≤ (f2j : ℝ) / (DEN : ℝ))
    (hfj3 : Real.exp ((BMode true * Real.log (orientedVertR B (2 * j) 3) - alpha_v4 * Real.log ((yC : ℝ) / (TICKS_V4 : ℝ)) -
        (if good then 2 * alpha_v4 * Real.log (tTail sec.ρ 3) else 0)) / β) ≤ (f3j : ℝ) / (DEN : ℝ))
    (hfk0 : orientedVertR B (2 * k) 0 * ((xA : ℝ) / (TICKS_V4 : ℝ)) ^ (-(alpha_v4 / BMode true)) ≤ (f0k : ℝ) / (DEN : ℝ))
    (hfk1 : Real.exp ((BMode true * Real.log (orientedVertR B (2 * k) 1) - alpha_v4 * Real.log ((yC : ℝ) / (TICKS_V4 : ℝ)) -
        (if good then 2 * alpha_v4 * Real.log (tTail sec.ρ 1) else 0)) / β) ≤ (f1k : ℝ) / (DEN : ℝ))
    (hfk2 : Real.exp ((BMode true * Real.log (orientedVertR B (2 * k) 2) - alpha_v4 * Real.log ((yC : ℝ) / (TICKS_V4 : ℝ)) -
        (if good then 2 * alpha_v4 * Real.log (tTail sec.ρ 2) else 0)) / β) ≤ (f2k : ℝ) / (DEN : ℝ))
    (hfk3 : Real.exp ((BMode true * Real.log (orientedVertR B (2 * k) 3) - alpha_v4 * Real.log ((yC : ℝ) / (TICKS_V4 : ℝ)) -
        (if good then 2 * alpha_v4 * Real.log (tTail sec.ρ 3) else 0)) / β) ≤ (f3k : ℝ) / (DEN : ℝ))
    (htbl_w : TwoExpTable (BMode true) (if good then BMode true - 2 * alpha_v4 else BMode true)
      ![((f0j * f0k : ℕ) : ℝ) / (D2 : ℝ),
        ((ceildivNat (f1j * f1k * (pTag * F0)) D2 : ℕ) : ℝ) / (D2 : ℝ),
        ((ceildivNat (f1j * f2k * (pTag * F0)) D2 : ℕ) : ℝ) / (D2 : ℝ),
        ((ceildivNat (f2j * f1k * (pTag * F0)) D2 : ℕ) : ℝ) / (D2 : ℝ),
        ((ceildivNat (f2j * f2k * (pTag * F0)) D2 : ℕ) : ℝ) / (D2 : ℝ),
        ((ceildivNat (pTag * (F1 * (f3j * (f1k + f2k) + (f1j + f2j) * f3k) + F2 * (f3j * f3k))) D2 : ℕ) : ℝ) / (D2 : ℝ)]) :
    TwoExpPred (BMode true) (if good then BMode true - 2 * alpha_v4 else BMode true)
      (group6 (kCellH sec ((B.kap : ℝ) / (KAP_DEN : ℝ)) good
        (orientedVertR B (2 * j)) (orientedVertR B (2 * k))
        (orientedTag4 B (2 * j)) (orientedTag4 B (2 * k)))) := by
  have hM_pos : (0 : ℝ) < (M_V4 : ℝ) := by norm_num [M_V4]
  have hTICKS_pos : (0 : ℝ) < (TICKS_V4 : ℝ) := by norm_num [TICKS_V4]
  have hD_pos : (0 : ℝ) < (DEN : ℝ) := by norm_num [DEN]
  have hD2_nat : 0 < D2 := by norm_num [D2, DEN]
  have hD2_pos : (0 : ℝ) < (D2 : ℝ) := by norm_num [D2, DEN]
  have hD2_sq : (D2 : ℝ) = (DEN : ℝ) * (DEN : ℝ) := by norm_num [D2, DEN]
  have hAI_pos : 0 < (xA : ℝ) / (TICKS_V4 : ℝ) := div_pos (Nat.cast_pos.mpr hxA_pos) hTICKS_pos
  have hAC_div : ((xA : ℝ) / (TICKS_V4 : ℝ)) / ((yC : ℝ) / (TICKS_V4 : ℝ)) = (xA : ℝ) / (yC : ℝ) := by
    field_simp [hTICKS_pos.ne', (Nat.cast_pos.mpr hyC_pos).ne']
  set common := pTag * F0
  set last := pTag * (F1 * (f3j * (f1k + f2k) + (f1j + f2j) * f3k) + F2 * (f3j * f3k))
  set w0 := f0j * f0k
  set w1 := ceildivNat (f1j * f1k * common) D2
  set w2 := ceildivNat (f1j * f2k * common) D2
  set w3 := ceildivNat (f2j * f1k * common) D2
  set w4 := ceildivNat (f2j * f2k * common) D2
  set w5 := ceildivNat last D2
  have htail_split : ∀ (d f : Fin 4), d ≠ 0 → f ≠ 0 →
      kCellH sec ((B.kap : ℝ) / (KAP_DEN : ℝ)) good
        (orientedVertR B (2 * j)) (orientedVertR B (2 * k))
        (orientedTag4 B (2 * j)) (orientedTag4 B (2 * k)) (d, f) =
      Real.exp ((BMode true * Real.log (orientedVertR B (2 * j) d) - alpha_v4 * Real.log ((yC : ℝ) / (TICKS_V4 : ℝ)) -
          (if good then 2 * alpha_v4 * Real.log (tTail sec.ρ d) else 0)) / β) *
      Real.exp ((BMode true * Real.log (orientedVertR B (2 * k) f) - alpha_v4 * Real.log ((yC : ℝ) / (TICKS_V4 : ℝ)) -
          (if good then 2 * alpha_v4 * Real.log (tTail sec.ρ f) else 0)) / β) *
      Real.exp (BMode true * (orientedTagR B (2 * j) * orientedTagR B (2 * k)) / β) *
      Real.exp (((if isMidPair d f then -(alpha_v4 / 2) * Real.log ((xA : ℝ) / (yC : ℝ)) else 0) +
          (if good then ((B.kap : ℝ) / (KAP_DEN : ℝ)) * (psiState d * psiState f) else 0)) / β) := by
    intro d f hd hf
    have hdf : (d, f) ≠ (0, 0) := fun h => hd (congrArg Prod.fst h)
    have hvj_pos : 0 < orientedVertR B (2 * j) d := by
      fin_cases d <;> simp only [orientedVertR, orientedVert, Nat.mul_div_right _ (by omega : 0 < 2), Nat.mul_mod_right, beq_self_eq_true, ↓reduceIte]
      · exact absurd rfl hd
      · exact div_pos (Nat.cast_pos.mpr hvj.2.1) hM_pos
      · exact div_pos (Nat.cast_pos.mpr hvj.2.2.1) hM_pos
      · exact div_pos (Nat.cast_pos.mpr hvj.2.2.2) hM_pos
    have hvk_pos : 0 < orientedVertR B (2 * k) f := by
      fin_cases f <;> simp only [orientedVertR, orientedVert, Nat.mul_div_right _ (by omega : 0 < 2), Nat.mul_mod_right, beq_self_eq_true, ↓reduceIte]
      · exact absurd rfl hf
      · exact div_pos (Nat.cast_pos.mpr hvk.2.1) hM_pos
      · exact div_pos (Nat.cast_pos.mpr hvk.2.2.1) hM_pos
      · exact div_pos (Nat.cast_pos.mpr hvk.2.2.2) hM_pos
    have htd_pos : 0 < tTail sec.ρ d := by
      fin_cases d
      · exact absurd rfl hd
      · exact sec.hρ0
      · exact sec.hρ0
      · change 0 < 1 - 2 * sec.ρ; linarith [sec.hρ1]
    have htf_pos : 0 < tTail sec.ρ f := by
      fin_cases f
      · exact absurd rfl hf
      · exact sec.hρ0
      · exact sec.hρ0
      · change 0 < 1 - 2 * sec.ρ; linarith [sec.hρ1]
    unfold kCellH
    simp only [hdf, ↓reduceIte, orientedTag4, hd, hf, ← hβ_eq, hAI_eq, hCI_eq, hAC_div]
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [Real.log_mul hvj_pos.ne' hvk_pos.ne', Real.log_mul htd_pos.ne' htf_pos.ne']
    cases good <;> cases isMidPair d f <;> simp <;> ring
  have hprod4 : ∀ (a b c e : ℝ) (fa fb fc fe : ℕ),
      0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ e →
      a ≤ (fa : ℝ) / (DEN : ℝ) → b ≤ (fb : ℝ) / (DEN : ℝ) →
      c ≤ (fc : ℝ) / (DEN : ℝ) → e ≤ (fe : ℝ) / (DEN : ℝ) →
      a * b * c * e ≤ (((fa * fb * (fc * fe) : ℕ) : ℝ) / (D2 : ℝ)) / (D2 : ℝ) := by
    intro a b c e fa fb fc fe ha hb hc he h1 h2 h3 h4
    have h12 := mul_le_mul h1 h2 hb (div_nonneg (Nat.cast_nonneg fa) hD_pos.le)
    have h123 := mul_le_mul h12 h3 hc (mul_nonneg (div_nonneg (Nat.cast_nonneg fa) hD_pos.le) (div_nonneg (Nat.cast_nonneg fb) hD_pos.le))
    have h1234 := mul_le_mul h123 h4 he (mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg fa) hD_pos.le) (div_nonneg (Nat.cast_nonneg fb) hD_pos.le)) (div_nonneg (Nat.cast_nonneg fc) hD_pos.le))
    have hrew : ((fa : ℝ) / (DEN : ℝ)) * ((fb : ℝ) / (DEN : ℝ)) * ((fc : ℝ) / (DEN : ℝ)) * ((fe : ℝ) / (DEN : ℝ)) =
        (((fa * fb * (fc * fe) : ℕ) : ℝ) / (D2 : ℝ)) / (D2 : ℝ) := by
      simp only [Nat.cast_mul, hD2_sq]; field_simp [hD_pos.ne']
    linarith
  have hle_cells : ∀ c : Fin 6,
      group6 (kCellH sec ((B.kap : ℝ) / (KAP_DEN : ℝ)) good
        (orientedVertR B (2 * j)) (orientedVertR B (2 * k))
        (orientedTag4 B (2 * j)) (orientedTag4 B (2 * k))) c ≤
      (![(w0 : ℝ) / (D2 : ℝ), (w1 : ℝ) / (D2 : ℝ), (w2 : ℝ) / (D2 : ℝ),
         (w3 : ℝ) / (D2 : ℝ), (w4 : ℝ) / (D2 : ℝ), (w5 : ℝ) / (D2 : ℝ)] c) := by
    intro c; fin_cases c
    · change kCellH sec _ good _ _ _ _ (0, 0) ≤ (w0 : ℝ) / (D2 : ℝ)
      unfold kCellH; simp only [↓reduceIte, hAI_eq]
      have hrpow : ((xA : ℝ) / (TICKS_V4 : ℝ)) ^ (-(2 * alpha_v4 / BMode true)) =
          ((xA : ℝ) / (TICKS_V4 : ℝ)) ^ (-(alpha_v4 / BMode true)) *
          ((xA : ℝ) / (TICKS_V4 : ℝ)) ^ (-(alpha_v4 / BMode true)) := by
        rw [← Real.rpow_add hAI_pos]; congr 1; ring
      rw [hrpow]
      have hmul := mul_le_mul hfj0 hfk0
        (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hM_pos.le) (Real.rpow_nonneg hAI_pos.le _))
        (div_nonneg (Nat.cast_nonneg f0j) hD_pos.le)
      have hrewL : orientedVertR B (2 * j) 0 * orientedVertR B (2 * k) 0 *
          (((xA : ℝ) / (TICKS_V4 : ℝ)) ^ (-(alpha_v4 / BMode true)) *
           ((xA : ℝ) / (TICKS_V4 : ℝ)) ^ (-(alpha_v4 / BMode true))) =
          (orientedVertR B (2 * j) 0 * ((xA : ℝ) / (TICKS_V4 : ℝ)) ^ (-(alpha_v4 / BMode true))) *
          (orientedVertR B (2 * k) 0 * ((xA : ℝ) / (TICKS_V4 : ℝ)) ^ (-(alpha_v4 / BMode true))) := by ring
      have hrewR : ((f0j : ℝ) / (DEN : ℝ)) * ((f0k : ℝ) / (DEN : ℝ)) = (w0 : ℝ) / (D2 : ℝ) := by
        simp only [w0, Nat.cast_mul, hD2_sq]; field_simp [hD_pos.ne']
      linarith
    · change kCellH _ _ _ _ _ _ _ (1, 1) ≤ (w1 : ℝ) / (D2 : ℝ)
      rw [htail_split 1 1 (by decide) (by decide)]
      have hmid : isMidPair 1 1 = true := rfl
      have hpsi : psiState 1 * psiState 1 = 1 / 16 := by norm_num [psiState]
      simp only [hmid, ↓reduceIte, hpsi]
      exact (hprod4 _ _ _ _ f1j f1k pTag F0 (Real.exp_pos _).le (Real.exp_pos _).le
        (Real.exp_pos _).le (Real.exp_pos _).le hfj1 hfk1 hexp_tag hF0_exp).trans
        (div_le_div_of_nonneg_right (ceildivNat_ge_div (a := f1j * f1k * common) hD2_nat) hD2_pos.le)
    · change kCellH _ _ _ _ _ _ _ (1, 2) ≤ (w2 : ℝ) / (D2 : ℝ)
      rw [htail_split 1 2 (by decide) (by decide)]
      have hmid : isMidPair 1 2 = true := rfl
      have hpsi : psiState 1 * psiState 2 = 1 / 16 := by norm_num [psiState]
      simp only [hmid, ↓reduceIte, hpsi]
      exact (hprod4 _ _ _ _ f1j f2k pTag F0 (Real.exp_pos _).le (Real.exp_pos _).le
        (Real.exp_pos _).le (Real.exp_pos _).le hfj1 hfk2 hexp_tag hF0_exp).trans
        (div_le_div_of_nonneg_right (ceildivNat_ge_div (a := f1j * f2k * common) hD2_nat) hD2_pos.le)
    · change kCellH _ _ _ _ _ _ _ (2, 1) ≤ (w3 : ℝ) / (D2 : ℝ)
      rw [htail_split 2 1 (by decide) (by decide)]
      have hmid : isMidPair 2 1 = true := rfl
      have hpsi : psiState 2 * psiState 1 = 1 / 16 := by norm_num [psiState]
      simp only [hmid, ↓reduceIte, hpsi]
      exact (hprod4 _ _ _ _ f2j f1k pTag F0 (Real.exp_pos _).le (Real.exp_pos _).le
        (Real.exp_pos _).le (Real.exp_pos _).le hfj2 hfk1 hexp_tag hF0_exp).trans
        (div_le_div_of_nonneg_right (ceildivNat_ge_div (a := f2j * f1k * common) hD2_nat) hD2_pos.le)
    · change kCellH _ _ _ _ _ _ _ (2, 2) ≤ (w4 : ℝ) / (D2 : ℝ)
      rw [htail_split 2 2 (by decide) (by decide)]
      have hmid : isMidPair 2 2 = true := rfl
      have hpsi : psiState 2 * psiState 2 = 1 / 16 := by norm_num [psiState]
      simp only [hmid, ↓reduceIte, hpsi]
      exact (hprod4 _ _ _ _ f2j f2k pTag F0 (Real.exp_pos _).le (Real.exp_pos _).le
        (Real.exp_pos _).le (Real.exp_pos _).le hfj2 hfk2 hexp_tag hF0_exp).trans
        (div_le_div_of_nonneg_right (ceildivNat_ge_div (a := f2j * f2k * common) hD2_nat) hD2_pos.le)
    · change kCellH _ _ _ _ _ _ _ (1, 3) + kCellH _ _ _ _ _ _ _ (2, 3) +
          kCellH _ _ _ _ _ _ _ (3, 1) + kCellH _ _ _ _ _ _ _ (3, 2) +
          kCellH _ _ _ _ _ _ _ (3, 3) ≤ (w5 : ℝ) / (D2 : ℝ)
      have hb13 : kCellH sec ((B.kap : ℝ) / (KAP_DEN : ℝ)) good
          (orientedVertR B (2 * j)) (orientedVertR B (2 * k))
          (orientedTag4 B (2 * j)) (orientedTag4 B (2 * k)) (1, 3) ≤
          (((f1j * f3k * (pTag * F1) : ℕ) : ℝ) / (D2 : ℝ)) / (D2 : ℝ) := by
        rw [htail_split 1 3 (by decide) (by decide)]
        have hmid : isMidPair 1 3 = false := rfl
        have hpsi : psiState 1 * psiState 3 = -3 / 16 := by norm_num [psiState]
        simp only [hmid, Bool.false_eq_true, ↓reduceIte, zero_add, hpsi]
        exact hprod4 _ _ _ _ f1j f3k pTag F1 (Real.exp_pos _).le (Real.exp_pos _).le
          (Real.exp_pos _).le (Real.exp_pos _).le hfj1 hfk3 hexp_tag hF1_exp
      have hb23 : kCellH sec ((B.kap : ℝ) / (KAP_DEN : ℝ)) good
          (orientedVertR B (2 * j)) (orientedVertR B (2 * k))
          (orientedTag4 B (2 * j)) (orientedTag4 B (2 * k)) (2, 3) ≤
          (((f2j * f3k * (pTag * F1) : ℕ) : ℝ) / (D2 : ℝ)) / (D2 : ℝ) := by
        rw [htail_split 2 3 (by decide) (by decide)]
        have hmid : isMidPair 2 3 = false := rfl
        have hpsi : psiState 2 * psiState 3 = -3 / 16 := by norm_num [psiState]
        simp only [hmid, Bool.false_eq_true, ↓reduceIte, zero_add, hpsi]
        exact hprod4 _ _ _ _ f2j f3k pTag F1 (Real.exp_pos _).le (Real.exp_pos _).le
          (Real.exp_pos _).le (Real.exp_pos _).le hfj2 hfk3 hexp_tag hF1_exp
      have hb31 : kCellH sec ((B.kap : ℝ) / (KAP_DEN : ℝ)) good
          (orientedVertR B (2 * j)) (orientedVertR B (2 * k))
          (orientedTag4 B (2 * j)) (orientedTag4 B (2 * k)) (3, 1) ≤
          (((f3j * f1k * (pTag * F1) : ℕ) : ℝ) / (D2 : ℝ)) / (D2 : ℝ) := by
        rw [htail_split 3 1 (by decide) (by decide)]
        have hmid : isMidPair 3 1 = false := rfl
        have hpsi : psiState 3 * psiState 1 = -3 / 16 := by norm_num [psiState]
        simp only [hmid, Bool.false_eq_true, ↓reduceIte, zero_add, hpsi]
        exact hprod4 _ _ _ _ f3j f1k pTag F1 (Real.exp_pos _).le (Real.exp_pos _).le
          (Real.exp_pos _).le (Real.exp_pos _).le hfj3 hfk1 hexp_tag hF1_exp
      have hb32 : kCellH sec ((B.kap : ℝ) / (KAP_DEN : ℝ)) good
          (orientedVertR B (2 * j)) (orientedVertR B (2 * k))
          (orientedTag4 B (2 * j)) (orientedTag4 B (2 * k)) (3, 2) ≤
          (((f3j * f2k * (pTag * F1) : ℕ) : ℝ) / (D2 : ℝ)) / (D2 : ℝ) := by
        rw [htail_split 3 2 (by decide) (by decide)]
        have hmid : isMidPair 3 2 = false := rfl
        have hpsi : psiState 3 * psiState 2 = -3 / 16 := by norm_num [psiState]
        simp only [hmid, Bool.false_eq_true, ↓reduceIte, zero_add, hpsi]
        exact hprod4 _ _ _ _ f3j f2k pTag F1 (Real.exp_pos _).le (Real.exp_pos _).le
          (Real.exp_pos _).le (Real.exp_pos _).le hfj3 hfk2 hexp_tag hF1_exp
      have hb33 : kCellH sec ((B.kap : ℝ) / (KAP_DEN : ℝ)) good
          (orientedVertR B (2 * j)) (orientedVertR B (2 * k))
          (orientedTag4 B (2 * j)) (orientedTag4 B (2 * k)) (3, 3) ≤
          (((f3j * f3k * (pTag * F2) : ℕ) : ℝ) / (D2 : ℝ)) / (D2 : ℝ) := by
        rw [htail_split 3 3 (by decide) (by decide)]
        have hmid : isMidPair 3 3 = false := rfl
        have hpsi : psiState 3 * psiState 3 = 9 / 16 := by norm_num [psiState]
        simp only [hmid, Bool.false_eq_true, ↓reduceIte, zero_add, hpsi]
        exact hprod4 _ _ _ _ f3j f3k pTag F2 (Real.exp_pos _).le (Real.exp_pos _).le
          (Real.exp_pos _).le (Real.exp_pos _).le hfj3 hfk3 hexp_tag hF2_exp
      have hsum_eq : (((f1j * f3k * (pTag * F1) : ℕ) : ℝ) / (D2 : ℝ)) / (D2 : ℝ) +
          (((f2j * f3k * (pTag * F1) : ℕ) : ℝ) / (D2 : ℝ)) / (D2 : ℝ) +
          (((f3j * f1k * (pTag * F1) : ℕ) : ℝ) / (D2 : ℝ)) / (D2 : ℝ) +
          (((f3j * f2k * (pTag * F1) : ℕ) : ℝ) / (D2 : ℝ)) / (D2 : ℝ) +
          (((f3j * f3k * (pTag * F2) : ℕ) : ℝ) / (D2 : ℝ)) / (D2 : ℝ) =
          (((last : ℕ) : ℝ) / (D2 : ℝ)) / (D2 : ℝ) := by
        simp only [last, Nat.cast_mul, Nat.cast_add]; ring
      have hlast_le := div_le_div_of_nonneg_right (ceildivNat_ge_div (a := last) hD2_nat) hD2_pos.le
      linarith
  have hgk_pos : ∀ c : Fin 6, 0 < group6 (kCellH sec ((B.kap : ℝ) / (KAP_DEN : ℝ)) good
      (orientedVertR B (2 * j)) (orientedVertR B (2 * k))
      (orientedTag4 B (2 * j)) (orientedTag4 B (2 * k))) c := by
    have hv0j : 0 < orientedVertR B (2 * j) 0 := by
      simp [orientedVertR, orientedVert, Nat.mul_div_right _ (by omega : 0 < 2)]
      exact div_pos (Nat.cast_pos.mpr hvj.1) hM_pos
    have hv0k : 0 < orientedVertR B (2 * k) 0 := by
      simp [orientedVertR, orientedVert, Nat.mul_div_right _ (by omega : 0 < 2)]
      exact div_pos (Nat.cast_pos.mpr hvk.1) hM_pos
    have h10 : (1 : Fin 4) ≠ 0 := by decide
    have h20 : (2 : Fin 4) ≠ 0 := by decide
    have h30 : (3 : Fin 4) ≠ 0 := by decide
    intro c; fin_cases c
    · simp only [group6, kCellH, ↓reduceIte, hAI_eq]
      exact mul_pos (mul_pos hv0j hv0k) (Real.rpow_pos_of_pos hAI_pos _)
    · simp only [group6, kCellH, Prod.mk.injEq, h10, and_self, ↓reduceIte]; exact Real.exp_pos _
    · simp only [group6, kCellH, Prod.mk.injEq, h10, h20, and_self, ↓reduceIte]; exact Real.exp_pos _
    · simp only [group6, kCellH, Prod.mk.injEq, h10, h20, and_self, ↓reduceIte]; exact Real.exp_pos _
    · simp only [group6, kCellH, Prod.mk.injEq, h20, and_self, ↓reduceIte]; exact Real.exp_pos _
    · simp only [group6, kCellH, Prod.mk.injEq, h10, h20, h30, and_self, ↓reduceIte]
      exact add_pos (add_pos (add_pos (add_pos (Real.exp_pos _) (Real.exp_pos _)) (Real.exp_pos _)) (Real.exp_pos _)) (Real.exp_pos _)
  have hβ_pos' : 0 < (if good then BMode true - 2 * alpha_v4 else BMode true) := by
    rw [← hβ_eq]; exact hβ_pos
  exact TwoExpTable_imp_TwoExpPred (BMode_pos true) hβ_pos' hgk_pos
    (htbl_w.mono (BMode_pos true).le hβ_pos'.le hgk_pos hle_cells)

/-- Helper: `checkPassWith` acceptance implies `TwoExpPred` on every unswapped pair `k ≤ j < V`
matching `good` (Mode H). Completely parametric in `tagMat, F0..F2, f0..f3` so `upperExpInt`
and `Array.ofFn` never appear in the proof term! -/
lemma checkPass_vertex_sound_H {σ : Type} (B : BandV4) (hH : B.isH = true)
    (sec : SecParams)
    (hA0_eq : sec.A₀ = (B.A0 : ℝ) / (TICKS_V4 : ℝ))
    (hC0_eq : sec.C₀ = (B.C0 : ℝ) / (TICKS_V4 : ℝ))
    (hA1_eq : sec.A₁ = (B.A1 : ℝ) / (TICKS_V4 : ℝ))
    (hC1_eq : sec.C₁ = (B.C1 : ℝ) / (TICKS_V4 : ℝ))
    (hρ_eq : sec.ρ = (B.r0 : ℝ) / (RHO_DEN : ℝ))
    (hsec_pos : 0 < B.A0 ∧ 0 < B.A1 ∧ 0 < B.C0 ∧ 0 < B.C1 ∧ 0 < B.r0 ∧ 2 * B.r0 < RHO_DEN)
    (hUpos : 0 < B.uniqTags.size)
    (hverts : ∀ v, v < B.v0.size →
      0 < B.v0[v]! ∧ 0 < B.v1[v]! ∧ 0 < B.v2[v]! ∧ 0 < B.v3[v]! ∧ B.tagIdx[v]! < B.uniqTags.size)
    (proposeFn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ →
      (ℕ → ℕ → σ) × (ℕ → ℕ → σ → Option ((ℕ × ℕ × ℕ × ℕ × ℕ) × σ))) (good : Bool)
    (tagMat : Array ℕ) (F0 F1 F2 : ℕ) (f0 f1 f2 f3 : Array ℕ)
    (hok : checkPassWith logTab4096 proposeFn B good tagMat F0 F1 F2 f0 f1 f2 f3 = true) :
    ∀ j k : ℕ, k ≤ j → j < B.v0.size → (B.mask[j]! && B.mask[k]!) = good →
      TwoExpPred (BMode true) (if good then BMode true - 2 * alpha_v4 else BMode true)
        (group6 (kCellH sec ((B.kap : ℝ) / (KAP_DEN : ℝ)) good
          (orientedVertR B (2 * j)) (orientedVertR B (2 * k))
          (orientedTag4 B (2 * j)) (orientedTag4 B (2 * k)))) := by
  unfold checkPassWith at hok
  simp only [hH, ↓reduceIte, Bool.true_and] at hok
  rcases if_not_false_eq_true hok with ⟨htm_t, hok1⟩
  rcases if_not_false_eq_true hok1 with ⟨hF_t, hok2⟩
  rcases if_not_false_eq_true hok2 with ⟨hfac_t, hok3⟩
  set U := B.uniqTags.size
  set V := B.v0.size
  set T_n : ℕ := if good then 706 else 778
  set xA : ℕ := if good then B.A1 else B.A0
  set yC : ℕ := if good then B.C1 else B.C0
  have hT_pos_nat : 0 < T_n := by cases good <;> decide
  have hT_pos : (0 : ℝ) < (T_n : ℝ) := Nat.cast_pos.mpr hT_pos_nat
  have hxA_pos : 0 < xA := by cases good <;> dsimp only [xA] <;> [exact hsec_pos.1; exact hsec_pos.2.1]
  have hyC_pos : 0 < yC := by cases good <;> dsimp only [yC] <;> [exact hsec_pos.2.2.1; exact hsec_pos.2.2.2.1]
  have htm_all := allNat_spec htm_t
  rcases of_decide_eq_true hF_t with ⟨hF0_pos, hF0_le, hF1_pos, hF1_le, hF2_pos, hF2_le⟩
  have hfac_all := allNat_spec hfac_t
  have houter := allNat_spec hok3
  have hM_nat : 0 < M_V4 := by norm_num [M_V4]
  have hM_pos : (0 : ℝ) < (M_V4 : ℝ) := by norm_num [M_V4]
  have hTICKS_nat : 0 < TICKS_V4 := by norm_num [TICKS_V4]
  have hTICKS_pos : (0 : ℝ) < (TICKS_V4 : ℝ) := by norm_num [TICKS_V4]
  have hRHO_nat : 0 < RHO_DEN := by norm_num [RHO_DEN]
  have hRHO_pos : (0 : ℝ) < (RHO_DEN : ℝ) := by norm_num [RHO_DEN]
  have hD_pos : (0 : ℝ) < (DEN : ℝ) := by norm_num [DEN]
  have hD2_nat : 0 < D2 := by norm_num [D2, DEN]
  have hD2_pos : (0 : ℝ) < (D2 : ℝ) := by norm_num [D2, DEN]
  have hD2_sq : (D2 : ℝ) = (DEN : ℝ) * (DEN : ℝ) := by norm_num [D2, DEN]
  have hU_pos : (0 : ℝ) < (UNIT : ℝ) := by norm_num [UNIT]
  have hB_eq : ((778 : ℕ) : ℝ) / ((1000 : ℕ) : ℝ) = BMode true := by
    norm_num [BMode, cMode, b_v4]
  have hβ_eq : (T_n : ℝ) / ((1000 : ℕ) : ℝ) = if good then BMode true - 2 * alpha_v4 else BMode true := by
    cases good <;> norm_num [T_n, BMode, cMode, b_v4, alpha_v4]
  have hAI_eq : (if good then sec.A₁ else sec.A₀) = (xA : ℝ) / (TICKS_V4 : ℝ) := by
    cases good <;> simp [xA, hA0_eq, hA1_eq]
  have hCI_eq : (if good then sec.C₁ else sec.C₀) = (yC : ℝ) / (TICKS_V4 : ℝ) := by
    cases good <;> simp [yC, hC0_eq, hC1_eq]
  have hAI_pos : 0 < (xA : ℝ) / (TICKS_V4 : ℝ) := div_pos (Nat.cast_pos.mpr hxA_pos) hTICKS_pos
  have hCI_pos : 0 < (yC : ℝ) / (TICKS_V4 : ℝ) := div_pos (Nat.cast_pos.mpr hyC_pos) hTICKS_pos
  have hAC_div : ((xA : ℝ) / (TICKS_V4 : ℝ)) / ((yC : ℝ) / (TICKS_V4 : ℝ)) = (xA : ℝ) / (yC : ℝ) := by
    field_simp [hTICKS_pos.ne', (Nat.cast_pos.mpr hyC_pos).ne']
  -- Set the precomputed `F0, F1, F2` and prove their exponential bounds!
  set la := quicklogLoWith logTab4096 xA TICKS_V4
  set lc := quicklogLoWith logTab4096 yC TICKS_V4
  set e1 := if good then quicklogLoWith logTab4096 B.r0 RHO_DEN else 0
  set e3 := if good then quicklogLoWith logTab4096 (RHO_DEN - 2 * B.r0) RHO_DEN else 0
  set shift : ℤ := -(36 : ℤ) * quicklogLoWith logTab4096 xA yC
  set kInt : ℤ := if good then (B.kap : ℤ) * (KAP_UNIT : ℤ) else 0
  set yF0 := ceildivInt (8 * shift + 1000 * kInt) (16 * T_n)
  set yF1 := ceildivInt (-(3 * 1000 * kInt)) (16 * T_n)
  set yF2 := ceildivInt (9 * 1000 * kInt) (16 * T_n)
  have hla_le : (la : ℝ) / (UNIT : ℝ) ≤ Real.log ((xA : ℝ) / (TICKS_V4 : ℝ)) :=
    quicklogLo_le_log hxA_pos hTICKS_nat
  have hlc_le : (lc : ℝ) / (UNIT : ℝ) ≤ Real.log ((yC : ℝ) / (TICKS_V4 : ℝ)) :=
    quicklogLo_le_log hyC_pos hTICKS_nat
  have hAC_ql : (quicklogLoWith logTab4096 xA yC : ℝ) / (UNIT : ℝ) ≤ Real.log ((xA : ℝ) / (yC : ℝ)) :=
    quicklogLo_le_log hxA_pos hyC_pos
  have hkInt_eq : (kInt : ℝ) / (UNIT : ℝ) = if good then (B.kap : ℝ) / (KAP_DEN : ℝ) else 0 := by
    cases good
    · simp [kInt]
    · simp only [kInt, ↓reduceIte, Int.cast_mul, Int.cast_natCast]
      norm_num [KAP_UNIT, UNIT, KAP_DEN]; ring
  have he1_le : good = true → (e1 : ℝ) / (UNIT : ℝ) ≤ Real.log (tTail sec.ρ 1) := fun hg => by
    simp only [e1, hg, ↓reduceIte, tTail, hρ_eq]
    exact quicklogLo_le_log hsec_pos.2.2.2.2.1 hRHO_nat
  have he3_le : good = true → (e3 : ℝ) / (UNIT : ℝ) ≤ Real.log (tTail sec.ρ 3) := fun hg => by
    simp only [e3, hg, ↓reduceIte, tTail, hρ_eq]
    have hrat : ((RHO_DEN - 2 * B.r0 : ℕ) : ℝ) / (RHO_DEN : ℝ) = 1 - 2 * ((B.r0 : ℝ) / (RHO_DEN : ℝ)) := by
      rw [Nat.cast_sub (by omega : 2 * B.r0 ≤ RHO_DEN), sub_div, div_self hRHO_pos.ne']
      push_cast; ring
    rw [← hrat]
    exact quicklogLo_le_log (by omega : 0 < RHO_DEN - 2 * B.r0) hRHO_nat
  -- Exponential bounds for `F0, F1, F2`!
  set β : ℝ := (T_n : ℝ) / 1000
  have hβ_pos : 0 < β := div_pos hT_pos (by norm_num)
  have hF0_exp : Real.exp ((-(alpha_v4 / 2) * Real.log ((xA : ℝ) / (yC : ℝ)) +
      (if good then ((B.kap : ℝ) / (KAP_DEN : ℝ)) * (1 / 16 : ℝ) else 0)) / β) ≤ (F0 : ℝ) / (DEN : ℝ) := by
    have h1 := upperExp_sound hF0_pos hF0_le
    have h2 := ceildivInt_ge_div (a := 8 * shift + 1000 * kInt) (b := 16 * T_n) (by omega)
    have hle_y : (-(alpha_v4 / 2) * Real.log ((xA : ℝ) / (yC : ℝ)) +
        (if good then ((B.kap : ℝ) / (KAP_DEN : ℝ)) * (1 / 16 : ℝ) else 0)) / β ≤ (yF0 : ℝ) / (UNIT : ℝ) := by
      refine le_trans ?_ (div_le_div_of_nonneg_right h2 hU_pos.le)
      have hrew : ((8 * shift + 1000 * kInt : ℤ) : ℝ) / ((16 * T_n : ℕ) : ℝ) / (UNIT : ℝ) =
          (-(alpha_v4 / 2) * ((quicklogLoWith logTab4096 xA yC : ℝ) / (UNIT : ℝ)) +
            ((kInt : ℝ) / (UNIT : ℝ)) * (1 / 16 : ℝ)) / β := by
        simp only [shift, β, alpha_v4]; push_cast; field_simp [hT_pos.ne', hU_pos.ne']; ring
      rw [hrew, hkInt_eq]
      refine div_le_div_of_nonneg_right ?_ hβ_pos.le
      have hmul := mul_le_mul_of_nonneg_left hAC_ql (by norm_num [alpha_v4] : (0 : ℝ) ≤ alpha_v4 / 2)
      cases good <;> simp <;> linarith
    exact (Real.exp_le_exp.mpr hle_y).trans h1
  have hF1_exp : Real.exp ((if good then ((B.kap : ℝ) / (KAP_DEN : ℝ)) * (-3 / 16 : ℝ) else 0) / β) ≤
      (F1 : ℝ) / (DEN : ℝ) := by
    have h1 := upperExp_sound hF1_pos hF1_le
    have h2 := ceildivInt_ge_div (a := -(3 * 1000 * kInt)) (b := 16 * T_n) (by omega)
    have hle_y : (if good then ((B.kap : ℝ) / (KAP_DEN : ℝ)) * (-3 / 16 : ℝ) else 0) / β ≤ (yF1 : ℝ) / (UNIT : ℝ) := by
      refine le_trans ?_ (div_le_div_of_nonneg_right h2 hU_pos.le)
      have hrew : ((-(3 * 1000 * kInt) : ℤ) : ℝ) / ((16 * T_n : ℕ) : ℝ) / (UNIT : ℝ) =
          (((kInt : ℝ) / (UNIT : ℝ)) * (-3 / 16 : ℝ)) / β := by
        simp only [β]; push_cast; field_simp [hT_pos.ne', hU_pos.ne']; ring
      rw [hrew, hkInt_eq]; cases good <;> simp
    exact (Real.exp_le_exp.mpr hle_y).trans h1
  have hF2_exp : Real.exp ((if good then ((B.kap : ℝ) / (KAP_DEN : ℝ)) * (9 / 16 : ℝ) else 0) / β) ≤
      (F2 : ℝ) / (DEN : ℝ) := by
    have h1 := upperExp_sound hF2_pos hF2_le
    have h2 := ceildivInt_ge_div (a := 9 * 1000 * kInt) (b := 16 * T_n) (by omega)
    have hle_y : (if good then ((B.kap : ℝ) / (KAP_DEN : ℝ)) * (9 / 16 : ℝ) else 0) / β ≤ (yF2 : ℝ) / (UNIT : ℝ) := by
      refine le_trans ?_ (div_le_div_of_nonneg_right h2 hU_pos.le)
      have hrew : ((9 * 1000 * kInt : ℤ) : ℝ) / ((16 * T_n : ℕ) : ℝ) / (UNIT : ℝ) =
          (((kInt : ℝ) / (UNIT : ℝ)) * (9 / 16 : ℝ)) / β := by
        simp only [β]; push_cast; field_simp [hT_pos.ne', hU_pos.ne']; ring
      rw [hrew, hkInt_eq]; cases good <;> simp
    exact (Real.exp_le_exp.mpr hle_y).trans h1
  -- Single-vertex factor bounds for any `v < V`!
  let yFac0 : ℕ → ℤ := fun p => ceildivInt (-(778 : ℤ) * quicklogLoWith logTab4096 M_V4 p - 36 * la) 778
  let yFac1 : ℕ → ℤ := fun p =>
    ceildivInt (-(778 : ℤ) * quicklogLoWith logTab4096 M_V4 p - 36 * lc - (if good then 72 * e1 else 0)) T_n
  let yFac3 : ℕ → ℤ := fun p =>
    ceildivInt (-(778 : ℤ) * quicklogLoWith logTab4096 M_V4 p - 36 * lc - (if good then 72 * e3 else 0)) T_n
  have hfac_bnds : ∀ v, v < V →
      0 < f0[v]! ∧ 0 < f1[v]! ∧ 0 < f2[v]! ∧ 0 < f3[v]! ∧
      orientedVertR B (2 * v) 0 * ((xA : ℝ) / (TICKS_V4 : ℝ)) ^ (-(alpha_v4 / BMode true)) ≤ (f0[v]! : ℝ) / (DEN : ℝ) ∧
      Real.exp ((BMode true * Real.log (orientedVertR B (2 * v) 1) - alpha_v4 * Real.log ((yC : ℝ) / (TICKS_V4 : ℝ)) -
          (if good then 2 * alpha_v4 * Real.log (tTail sec.ρ 1) else 0)) / β) ≤ (f1[v]! : ℝ) / (DEN : ℝ) ∧
      Real.exp ((BMode true * Real.log (orientedVertR B (2 * v) 2) - alpha_v4 * Real.log ((yC : ℝ) / (TICKS_V4 : ℝ)) -
          (if good then 2 * alpha_v4 * Real.log (tTail sec.ρ 2) else 0)) / β) ≤ (f2[v]! : ℝ) / (DEN : ℝ) ∧
      Real.exp ((BMode true * Real.log (orientedVertR B (2 * v) 3) - alpha_v4 * Real.log ((yC : ℝ) / (TICKS_V4 : ℝ)) -
          (if good then 2 * alpha_v4 * Real.log (tTail sec.ρ 3) else 0)) / β) ≤ (f3[v]! : ℝ) / (DEN : ℝ) := by
    intro v hv
    have hvv := hverts v hv
    rcases of_decide_eq_true (hfac_all v hv) with ⟨hf0p, hf0l, hf1p, hf1l, hf2p, hf2l, hf3p, hf3l⟩
    have hlog_inv : ∀ a : ℕ, 0 < a →
        Real.log ((a : ℝ) / (M_V4 : ℝ)) ≤ -((quicklogLoWith logTab4096 M_V4 a : ℝ) / (UNIT : ℝ)) := fun a ha => by
      have h := quicklogLo_le_log hM_nat ha
      dsimp only [quicklogLo] at h
      have hinv : Real.log ((a : ℝ) / (M_V4 : ℝ)) = -Real.log ((M_V4 : ℝ) / (a : ℝ)) := by
        rw [← Real.log_inv, inv_div]
      linarith
    refine ⟨hf0p, hf1p, hf2p, hf3p, ?_, ?_, ?_, ?_⟩
    · have hv0 : orientedVertR B (2 * v) 0 = (B.v0[v]! : ℝ) / (M_V4 : ℝ) := by
        simp [orientedVertR, orientedVert, Nat.mul_div_right _ (by omega : 0 < 2)]
      rw [hv0]
      have hpos_L : 0 < ((B.v0[v]! : ℝ) / (M_V4 : ℝ)) * ((xA : ℝ) / (TICKS_V4 : ℝ)) ^ (-(alpha_v4 / BMode true)) :=
        mul_pos (div_pos (Nat.cast_pos.mpr hvv.1) hM_pos) (Real.rpow_pos_of_pos hAI_pos _)
      rw [← Real.exp_log hpos_L]
      refine (Real.exp_le_exp.mpr ?_).trans (upperExp_sound hf0p hf0l)
      rw [Real.log_mul (div_pos (Nat.cast_pos.mpr hvv.1) hM_pos).ne' (Real.rpow_pos_of_pos hAI_pos _).ne',
          Real.log_rpow hAI_pos]
      refine le_trans ?_ (div_le_div_of_nonneg_right (ceildivInt_ge_div (b := 778) (by decide)) hU_pos.le)
      have hrew : ((-((778 : ℕ) : ℤ) * quicklogLoWith logTab4096 M_V4 B.v0[v]! - 36 * la : ℤ) : ℝ) /
            ((778 : ℕ) : ℝ) / (UNIT : ℝ) =
          -((quicklogLoWith logTab4096 M_V4 B.v0[v]! : ℝ) / (UNIT : ℝ)) -
            (alpha_v4 / BMode true) * ((la : ℝ) / (UNIT : ℝ)) := by
        norm_num [alpha_v4, BMode, cMode, b_v4]; field_simp [hU_pos.ne']; ring
      rw [hrew]
      have h1 := hlog_inv B.v0[v]! hvv.1
      have h2 := mul_le_mul_of_nonneg_left hla_le (by norm_num [alpha_v4, BMode, cMode, b_v4] : (0 : ℝ) ≤ alpha_v4 / BMode true)
      linarith
    · have hv1 : orientedVertR B (2 * v) 1 = (B.v1[v]! : ℝ) / (M_V4 : ℝ) := by
        simp [orientedVertR, orientedVert, Nat.mul_div_right _ (by omega : 0 < 2), Nat.mul_mod_right]
      rw [hv1]
      refine (Real.exp_le_exp.mpr ?_).trans (upperExp_sound hf1p hf1l)
      refine le_trans ?_ (div_le_div_of_nonneg_right (ceildivInt_ge_div (b := T_n) hT_pos_nat) hU_pos.le)
      have hrew : ((-((778 : ℕ) : ℤ) * quicklogLoWith logTab4096 M_V4 B.v1[v]! - 36 * lc -
            (if good then 72 * e1 else 0) : ℤ) : ℝ) / (T_n : ℝ) / (UNIT : ℝ) =
          (BMode true * (-((quicklogLoWith logTab4096 M_V4 B.v1[v]! : ℝ) / (UNIT : ℝ))) -
            alpha_v4 * ((lc : ℝ) / (UNIT : ℝ)) -
            (if good then 2 * alpha_v4 * ((e1 : ℝ) / (UNIT : ℝ)) else 0)) / β := by
        cases good <;> (simp only [β, alpha_v4, BMode, cMode, b_v4, ↓reduceIte, Bool.false_eq_true]; push_cast; field_simp [hT_pos.ne', hU_pos.ne']; ring)
      rw [hrew]
      refine div_le_div_of_nonneg_right ?_ hβ_pos.le
      have h1 := mul_le_mul_of_nonneg_left (hlog_inv B.v1[v]! hvv.2.1) (BMode_pos true).le
      have h2 := mul_le_mul_of_nonneg_left hlc_le (by norm_num [alpha_v4] : (0 : ℝ) ≤ alpha_v4)
      cases hg : good
      · simp; linarith
      · have h3 := mul_le_mul_of_nonneg_left (he1_le hg) (by norm_num [alpha_v4] : (0 : ℝ) ≤ 2 * alpha_v4)
        simp only [↓reduceIte]; linarith
    · have hv2 : orientedVertR B (2 * v) 2 = (B.v2[v]! : ℝ) / (M_V4 : ℝ) := by
        simp [orientedVertR, orientedVert, Nat.mul_div_right _ (by omega : 0 < 2), Nat.mul_mod_right]
      rw [hv2]
      refine (Real.exp_le_exp.mpr ?_).trans (upperExp_sound hf2p hf2l)
      refine le_trans ?_ (div_le_div_of_nonneg_right (ceildivInt_ge_div (b := T_n) hT_pos_nat) hU_pos.le)
      have hrew : ((-((778 : ℕ) : ℤ) * quicklogLoWith logTab4096 M_V4 B.v2[v]! - 36 * lc -
            (if good then 72 * e1 else 0) : ℤ) : ℝ) / (T_n : ℝ) / (UNIT : ℝ) =
          (BMode true * (-((quicklogLoWith logTab4096 M_V4 B.v2[v]! : ℝ) / (UNIT : ℝ))) -
            alpha_v4 * ((lc : ℝ) / (UNIT : ℝ)) -
            (if good then 2 * alpha_v4 * ((e1 : ℝ) / (UNIT : ℝ)) else 0)) / β := by
        cases good <;> (simp only [β, alpha_v4, BMode, cMode, b_v4, ↓reduceIte, Bool.false_eq_true]; push_cast; field_simp [hT_pos.ne', hU_pos.ne']; ring)
      rw [hrew]
      refine div_le_div_of_nonneg_right ?_ hβ_pos.le
      have h1 := mul_le_mul_of_nonneg_left (hlog_inv B.v2[v]! hvv.2.2.1) (BMode_pos true).le
      have h2 := mul_le_mul_of_nonneg_left hlc_le (by norm_num [alpha_v4] : (0 : ℝ) ≤ alpha_v4)
      have ht21 : tTail sec.ρ 2 = tTail sec.ρ 1 := rfl
      rw [ht21]
      cases hg : good
      · simp; linarith
      · have h3 := mul_le_mul_of_nonneg_left (he1_le hg) (by norm_num [alpha_v4] : (0 : ℝ) ≤ 2 * alpha_v4)
        simp only [↓reduceIte]; linarith
    · have hv3 : orientedVertR B (2 * v) 3 = (B.v3[v]! : ℝ) / (M_V4 : ℝ) := by
        simp [orientedVertR, orientedVert, Nat.mul_div_right _ (by omega : 0 < 2)]
      rw [hv3]
      refine (Real.exp_le_exp.mpr ?_).trans (upperExp_sound hf3p hf3l)
      refine le_trans ?_ (div_le_div_of_nonneg_right (ceildivInt_ge_div (b := T_n) hT_pos_nat) hU_pos.le)
      have hrew : ((-((778 : ℕ) : ℤ) * quicklogLoWith logTab4096 M_V4 B.v3[v]! - 36 * lc -
            (if good then 72 * e3 else 0) : ℤ) : ℝ) / (T_n : ℝ) / (UNIT : ℝ) =
          (BMode true * (-((quicklogLoWith logTab4096 M_V4 B.v3[v]! : ℝ) / (UNIT : ℝ))) -
            alpha_v4 * ((lc : ℝ) / (UNIT : ℝ)) -
            (if good then 2 * alpha_v4 * ((e3 : ℝ) / (UNIT : ℝ)) else 0)) / β := by
        cases good <;> (simp only [β, alpha_v4, BMode, cMode, b_v4, ↓reduceIte, Bool.false_eq_true]; push_cast; field_simp [hT_pos.ne', hU_pos.ne']; ring)
      rw [hrew]
      refine div_le_div_of_nonneg_right ?_ hβ_pos.le
      have h1 := mul_le_mul_of_nonneg_left (hlog_inv B.v3[v]! hvv.2.2.2.1) (BMode_pos true).le
      have h2 := mul_le_mul_of_nonneg_left hlc_le (by norm_num [alpha_v4] : (0 : ℝ) ≤ alpha_v4)
      cases hg : good
      · simp; linarith
      · have h3 := mul_le_mul_of_nonneg_left (he3_le hg) (by norm_num [alpha_v4] : (0 : ℝ) ≤ 2 * alpha_v4)
        simp only [↓reduceIte]; linarith
  -- Now verify any pair `(j, k)` with `k ≤ j < V` and `(mask j && mask k) = good`!
  intro j k hkj hj hmask
  have hk : k < V := by omega
  have hvj := hverts j hj
  have hvk := hverts k hk
  have houter_j := houter j hj
  have hnot_skip : (good && !B.mask[j]!) = false := by
    cases hg : good <;> cases hmj : B.mask[j]! <;> simp only [hg, hmj, Bool.false_and, Bool.true_and, Bool.not_true, Bool.not_false] at hmask ⊢
    exact absurd hmask Bool.false_ne_true
  rw [hnot_skip, ite_eq_right (fun h => absurd h Bool.false_ne_true)] at houter_j
  have hjk := allNat_spec houter_j k (by omega)
  have hmk : ((B.mask[j]! && B.mask[k]!) != good) = false := by simp [hmask]
  rw [hmk, ite_eq_right (fun h => absurd h Bool.false_ne_true)] at hjk
  -- Tag exponential bound!
  set idxT := B.tagIdx[j]! * U + B.tagIdx[k]!
  have hidxT_lt : idxT < U * U := by
    have h1 : B.tagIdx[j]! * U + B.tagIdx[k]! < B.tagIdx[j]! * U + U := Nat.add_lt_add_left hvk.2.2.2.2 _
    have h2 : B.tagIdx[j]! * U + U = (B.tagIdx[j]! + 1) * U := by ring
    have h3 : (B.tagIdx[j]! + 1) * U ≤ U * U := Nat.mul_le_mul_right U hvj.2.2.2.2
    omega
  have htag_dec : 0 < tagMat[idxT]! ∧
      ceildivInt (778 * (B.uniqTags[idxT / U]! * B.uniqTags[idxT % U]!) * (UNIT : ℤ)) (T_n * M2_V4) ≤
        quicklogLoWith logTab4096 tagMat[idxT]! DEN :=
    of_decide_eq_true (htm_all idxT hidxT_lt)
  have hdiv_eq : idxT / U = B.tagIdx[j]! := by
    have : idxT = B.tagIdx[k]! + U * B.tagIdx[j]! := by dsimp only [idxT]; ring
    rw [this, Nat.add_mul_div_left _ _ hUpos, Nat.div_eq_of_lt hvk.2.2.2.2, Nat.zero_add]
  have hmod_eq : idxT % U = B.tagIdx[k]! := by
    have : idxT = B.tagIdx[k]! + U * B.tagIdx[j]! := by dsimp only [idxT]; ring
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hvk.2.2.2.2]
  rw [hdiv_eq, hmod_eq] at htag_dec
  rcases htag_dec with ⟨hpTag_pos, hpTag_le⟩
  set pTag := tagMat[idxT]!
  have hexp_tag : Real.exp (BMode true * (orientedTagR B (2 * j) * orientedTagR B (2 * k)) / β) ≤
      (pTag : ℝ) / (DEN : ℝ) := by
    have h1 := upperExp_sound hpTag_pos hpTag_le
    have h2 := ceildivInt_ge_div (a := 778 * (B.uniqTags[B.tagIdx[j]!]! * B.uniqTags[B.tagIdx[k]!]!) * (UNIT : ℤ))
      (b := T_n * M2_V4) (Nat.mul_pos hT_pos_nat (by norm_num [M2_V4, M_V4]))
    have hrat : BMode true * (orientedTagR B (2 * j) * orientedTagR B (2 * k)) / β =
        (((778 * (B.uniqTags[B.tagIdx[j]!]! * B.uniqTags[B.tagIdx[k]!]!) * (UNIT : ℤ) : ℤ) : ℝ) /
          ((T_n * M2_V4 : ℕ) : ℝ)) / (UNIT : ℝ) := by
      simp only [orientedTagR, Nat.mul_div_right _ (by omega : 0 < 2), M2_V4, β, BMode, cMode, b_v4]
      push_cast; field_simp [hT_pos.ne', hM_pos.ne', hU_pos.ne']
    have hle_y : BMode true * (orientedTagR B (2 * j) * orientedTagR B (2 * k)) / β ≤
        ((ceildivInt (778 * (B.uniqTags[B.tagIdx[j]!]! * B.uniqTags[B.tagIdx[k]!]!) * (UNIT : ℤ))
          (T_n * M2_V4) : ℤ) : ℝ) / (UNIT : ℝ) := by
      rw [hrat]; exact div_le_div_of_nonneg_right h2 hU_pos.le
    exact (Real.exp_le_exp.mpr hle_y).trans h1
  rcases hfac_bnds j hj with ⟨hx, hy, hz, ht, hfj0, hfj1, hfj2, hfj3⟩
  rcases hfac_bnds k hk with ⟨hp, hq, hr, hs, hfk0, hfk1, hfk2, hfk3⟩
  set common := pTag * F0
  set last := pTag * (F1 * (f3[j]! * (f1[k]! + f2[k]!) + (f1[j]! + f2[j]!) * f3[k]!) + F2 * (f3[j]! * f3[k]!))
  set w0 := f0[j]! * f0[k]!
  set w1 := ceildivNat (f1[j]! * f1[k]! * common) D2
  set w2 := ceildivNat (f1[j]! * f2[k]! * common) D2
  set w3 := ceildivNat (f2[j]! * f1[k]! * common) D2
  set w4 := ceildivNat (f2[j]! * f2[k]! * common) D2
  set w5 := ceildivNat last D2
  have hchk_or := if_then_true_eq_true_dec hjk
  have hw_pos : 0 < w0 ∧ 0 < w1 ∧ 0 < w2 ∧ 0 < w3 ∧ 0 < w4 ∧ 0 < w5 := by
    have hcom : 0 < common := Nat.mul_pos hpTag_pos hF0_pos
    have hlast : 0 < last := Nat.mul_pos hpTag_pos (Nat.add_pos_right _ (Nat.mul_pos hF2_pos (Nat.mul_pos ht hs)))
    exact ⟨Nat.mul_pos hx hp, ceildivNat_pos (Nat.mul_pos (Nat.mul_pos hy hq) hcom) hD2_nat,
      ceildivNat_pos (Nat.mul_pos (Nat.mul_pos hy hr) hcom) hD2_nat,
      ceildivNat_pos (Nat.mul_pos (Nat.mul_pos hz hq) hcom) hD2_nat,
      ceildivNat_pos (Nat.mul_pos (Nat.mul_pos hz hr) hcom) hD2_nat,
      ceildivNat_pos hlast hD2_nat⟩
  have hT_lo : 1000 ≤ 2 * T_n := by cases good <;> decide
  have htbl_w := check6_core_sound (w0 := w0) (w1 := w1) (w2 := w2) (w3 := w3) (w4 := w4) (w5 := w5)
    (B := 778) (T := T_n) (N := 1000) hw_pos (by decide) hT_lo (by decide) (by decide) hchk_or
  rw [hB_eq, hβ_eq] at htbl_w
  exact checkPass_H_pair_bound B sec good j k xA yC pTag F0 F1 F2 f0[j]! f1[j]! f2[j]! f3[j]! f0[k]! f1[k]! f2[k]! f3[k]!
    hxA_pos hyC_pos hAI_eq hCI_eq
    ⟨hvj.1, hvj.2.1, hvj.2.2.1, hvj.2.2.2.1⟩ ⟨hvk.1, hvk.2.1, hvk.2.2.1, hvk.2.2.2.1⟩
    β hβ_pos hβ_eq hF0_exp hF1_exp hF2_exp hexp_tag hfj0 hfj1 hfj2 hfj3 hfk0 hfk1 hfk2 hfk3 htbl_w

/-- Lift `TwoExpPred` from unswapped unordered pairs `k ≤ j < V` to ALL ordered oriented pairs `u, w < 2 * V`. -/
lemma oriented_pair_TwoExpPred {B_r β_r : ℝ} {K : ℕ → ℕ → Fin 4 × Fin 4 → ℝ} {V : ℕ}
    (hsym : ∀ u w p, K w u p = K u w (p.2, p.1))
    (hswapL : ∀ u w p, u % 2 = 1 → K u w p = K (u - 1) w (swapIdx p.1, p.2))
    (hswapR : ∀ u w p, w % 2 = 1 → K u w p = K u (w - 1) (p.1, swapIdx p.2))
    (hbase : ∀ j k : ℕ, k ≤ j → j < V → TwoExpPred B_r β_r (group6 (K (2 * j) (2 * k)))) :
    ∀ u w : ℕ, u < 2 * V → w < 2 * V → TwoExpPred B_r β_r (group6 (K u w)) := by
  have heven : ∀ j k : ℕ, j < V → k < V → TwoExpPred B_r β_r (group6 (K (2 * j) (2 * k))) := by
    intro j k hj hk
    by_cases hkj : k ≤ j
    · exact hbase j k hkj hj
    · have hjk : j ≤ k := by omega
      have h := (hbase k j hjk hk).symm
      have heq : group6 (K (2 * j) (2 * k)) = group6 (fun p => K (2 * k) (2 * j) (p.2, p.1)) := by
        congr 1; funext p; exact hsym (2 * k) (2 * j) p
      rwa [heq]
  have hleft : ∀ u k : ℕ, u < 2 * V → k < V → TwoExpPred B_r β_r (group6 (K u (2 * k))) := by
    intro u k hu hk
    rcases Nat.mod_two_eq_zero_or_one u with he | ho
    · have hu_eq : u = 2 * (u / 2) := by omega
      rw [hu_eq]; exact heven (u / 2) k (by omega) hk
    · have hu_eq : u - 1 = 2 * (u / 2) := by omega
      have h := (heven (u / 2) k (by omega) hk).swapLeft
      have heq : group6 (K u (2 * k)) = group6 (fun p => K (2 * (u / 2)) (2 * k) (swapIdx p.1, p.2)) := by
        congr 1; funext p; rw [hswapL u (2 * k) p ho, hu_eq]
      rwa [heq]
  intro u w hu hw
  rcases Nat.mod_two_eq_zero_or_one w with he | ho
  · have hw_eq : w = 2 * (w / 2) := by omega
    rw [hw_eq]; exact hleft u (w / 2) hu (by omega)
  · have hw_eq : w - 1 = 2 * (w / 2) := by omega
    have h := (hleft u (w / 2) hu (by omega)).swapRight
    have heq : group6 (K u w) = group6 (fun p => K u (2 * (w / 2)) (p.1, swapIdx p.2)) := by
      congr 1; funext p; rw [hswapR u w p ho, hw_eq]
    rwa [heq]

lemma orientedVertR_odd (B : BandV4) {u : ℕ} (ho : u % 2 = 1) (s : Fin 4) :
    orientedVertR B u s = orientedVertR B (u - 1) (swapIdx s) := by
  have hdiv : (u - 1) / 2 = u / 2 := by omega
  have hmod : (u - 1) % 2 = 0 := by omega
  fin_cases s <;> simp [orientedVertR, orientedVert, swapIdx, ho, hdiv, hmod]

lemma orientedTag4_odd (B : BandV4) {u : ℕ} (ho : u % 2 = 1) :
    orientedTag4 B u = orientedTag4 B (u - 1) := by
  have hdiv : (u - 1) / 2 = u / 2 := by omega
  funext s; simp [orientedTag4, orientedTagR, hdiv]

lemma orientedTag4_swap (B : BandV4) (u : ℕ) (s : Fin 4) :
    orientedTag4 B u (swapIdx s) = orientedTag4 B u s := by
  fin_cases s <;> simp [orientedTag4, swapIdx]

/-! ### 6. Master Soundness Theorem `bandV4_sound` -/

/-- **Master Pure-Kernel Band Soundness**:
If `checkBandV4 logTab4096 B = true`, then for EVERY word distribution `μ` with
coordinate omission `≥ s_v4` and site entropy `e_site μ i ∈ [B.lo / TICKS_V4, B.hi / TICKS_V4]`,
we have `delta_v4 * e_site μ i ≤ S_site_v4 μ i`. -/
theorem bandV4_sound (B : BandV4) (hok : checkBandV4 logTab4096 B = true)
    {n : ℕ} (μ : FinDist (Word n)) (i : Fin n)
    (hm : s_v4 ≤ (μ.map (fun w => w i)).p false)
    (hlo : (B.lo : ℝ) / (TICKS_V4 : ℝ) ≤ e_site μ i)
    (hhi : e_site μ i ≤ (B.hi : ℝ) / (TICKS_V4 : ℝ)) :
    delta_v4 * e_site μ i ≤ S_site_v4 μ i := by
  unfold checkBandV4 at hok
  dsimp only at hok
  rcases Bool.and_eq_true_iff.mp hok with ⟨h123, htabOk⟩
  rcases Bool.and_eq_true_iff.mp h123 with ⟨h12, hsecOk⟩
  rcases Bool.and_eq_true_iff.mp h12 with ⟨hgridOk, hpriceOk⟩
  rcases checkGrid_sound B hgridOk with ⟨G, hGn, hGe, hleG⟩
  rcases checkRowPrices_sound B G hGn hGe hleG hpriceOk with
    ⟨hVpos, hUpos, hverts, hkap0, hmixProps, hprice⟩
  unfold checkTableV4 at htabOk
  dsimp only at htabOk
  rcases Bool.and_eq_true_iff.mp htabOk with ⟨hpass0, hpass1⟩
  have hM_pos : (0 : ℝ) < (M_V4 : ℝ) := by norm_num [M_V4]
  have hov_pos : ∀ (u : ℕ) (s : Fin 4), u < 2 * B.v0.size → 0 < orientedVertR B u s := by
    intro u s hu
    have hvu := hverts (u / 2) (by omega)
    rcases Nat.mod_two_eq_zero_or_one u with he | ho
    · fin_cases s <;> simp only [orientedVertR, orientedVert, he, beq_self_eq_true, ↓reduceIte]
      · exact div_pos (Nat.cast_pos.mpr hvu.1) hM_pos
      · exact div_pos (Nat.cast_pos.mpr hvu.2.1) hM_pos
      · exact div_pos (Nat.cast_pos.mpr hvu.2.2.1) hM_pos
      · exact div_pos (Nat.cast_pos.mpr hvu.2.2.2.1) hM_pos
    · fin_cases s <;> simp only [orientedVertR, orientedVert, ho, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte]
      · exact div_pos (Nat.cast_pos.mpr hvu.1) hM_pos
      · exact div_pos (Nat.cast_pos.mpr hvu.2.2.1) hM_pos
      · exact div_pos (Nat.cast_pos.mpr hvu.2.1) hM_pos
      · exact div_pos (Nat.cast_pos.mpr hvu.2.2.2.1) hM_pos
  -- Case split on Mode L (`B.isH = false`) vs Mode H (`B.isH = true`)!
  cases hMode : B.isH
  · -- Mode L
    unfold checkPass at hpass0
    have hbase := checkPass_vertex_sound_L B hMode hUpos
      (fun v hv => by
        have h := hverts v hv
        exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2 hMode⟩)
      _ _ _ _ _ _ _ _ _ hpass0
    have horient := oriented_pair_TwoExpPred (V := B.v0.size)
      (K := fun u w => kCellL (orientedVertR B u) (orientedVertR B w) (orientedTag4 B u) (orientedTag4 B w))
      (fun u w p => kCellL_symm _ _ _ _ p)
      (fun u w p ho => by
        rw [orientedTag4_odd B ho]
        have heq : orientedVertR B u = fun s => orientedVertR B (u - 1) (swapIdx s) :=
          funext fun s => orientedVertR_odd B ho s
        rw [heq]; exact kCellL_swapLeft _ _ _ _ (orientedTag4_swap B (u - 1)) p)
      (fun u w p ho => by
        rw [orientedTag4_odd B ho]
        have heq : orientedVertR B w = fun s => orientedVertR B (w - 1) (swapIdx s) :=
          funext fun s => orientedVertR_odd B ho s
        rw [heq]; exact kCellL_swapRight _ _ _ _ (orientedTag4_swap B (w - 1)) p)
      hbase
    refine v4_band_site_bound_L G μ i ((B.lo : ℝ) / (TICKS_V4 : ℝ)) ((B.hi : ℝ) / (TICKS_V4 : ℝ))
      hm hlo hhi (bandXVec B) (fun k₁ k₂ s => (hmixProps k₁ k₂).2.2.2 s) (bandTagVec B)
      (fun x => (B.priceA[x.val]! : ℝ) / (M_V4 : ℝ))
      (fun x => (B.priceF[x.val]! : ℝ) / (M_V4 : ℝ))
      (fun x => (B.priceG[x.val]! : ℝ) / (M_V4 : ℝ))
      (fun _ => by positivity) (fun _ => by positivity) (fun _ => by positivity) ?_ ?_
    · intro k₁ k₂ k₃ k₄ J hcompat
      refine twoExpTable_imp_table_L
        (fun s => (hmixProps k₁ k₂).2.2.2 s) (fun s => (hmixProps k₃ k₄).2.2.2 s)
        (by simp [bandTagVec]) ?_ J hcompat
      have hpred : TwoExpPred (BMode false) (BMode false)
          (group6 (kCellL (bandXVec B k₁ k₂) (bandXVec B k₃ k₄) (bandTagVec B k₁ k₂) (bandTagVec B k₃ k₄))) := by
        rcases hmixProps k₁ k₂ with ⟨hw1_sum, hw1_nn, hmv1, hx1_pos⟩
        rcases hmixProps k₃ k₄ with ⟨hw2_sum, hw2_nn, hmv2, hx2_pos⟩
        let c : Fin (pairMixLen B k₁ k₂) × Fin (pairMixLen B k₃ k₄) → ℝ :=
          fun p => pairMixWeight B k₁ k₂ p.1.val * pairMixWeight B k₃ k₄ p.2.val
        have hc_nn : ∀ p, 0 ≤ c p := fun p => mul_nonneg (hw1_nn p.1) (hw2_nn p.2)
        have hc_sum : ∑ p, c p = 1 := by
          rw [Fintype.sum_prod_type]
          simp only [c, ← Finset.mul_sum, hw2_sum, mul_one, hw1_sum]
        refine TwoExpPred_convex10 (BMode_pos false) (BMode_pos false) le_rfl hc_nn hc_sum
          (fun p q _ => by unfold kCellL; split_ifs; exact mul_nonneg (hov_pos _ 0 (hmv1 p.1).1).le (hov_pos _ 0 (hmv2 p.2).1).le; exact mul_nonneg (mul_nonneg (hov_pos _ q.1 (hmv1 p.1).1).le (hov_pos _ q.2 (hmv2 p.2).1).le) (Real.exp_pos _).le)
          (fun q _ => by unfold kCellL; split_ifs; exact mul_nonneg (hx1_pos 0).le (hx2_pos 0).le; exact mul_nonneg (mul_nonneg (hx1_pos q.1).le (hx2_pos q.2).le) (Real.exp_pos _).le)
          ?_ ?_ (fun p => horient _ _ (hmv1 p.1).1 (hmv2 p.2).1)
        · simp only [kCellL, ↓reduceIte, bandXVec, Fintype.sum_prod_type, c]
          rw [Finset.sum_mul]
          refine le_of_eq (Finset.sum_congr rfl fun u _ => ?_)
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => by ring
        · intro ⟨d, f⟩ hcomp hdf
          have hd0 : d ≠ 0 := by revert hcomp hdf; fin_cases d <;> fin_cases f <;> decide
          have hf0 : f ≠ 0 := by revert hcomp hdf; fin_cases d <;> fin_cases f <;> decide
          rw [div_self (BMode_pos false).ne', Real.rpow_one]
          simp_rw [Real.rpow_one]
          simp only [kCellL, hdf, ↓reduceIte, bandTagVec, hd0, hf0, orientedTag4, Fintype.sum_prod_type, c]
          simpa only [bandXVec, mul_assoc] using mix_exp_tag_le hw1_nn hw2_nn
            (fun u => hov_pos _ d (hmv1 u).1) (fun w => hov_pos _ f (hmv2 w).1)
            (fun u => orientedTagR B (pairMixVert B k₁ k₂ u.val))
            (fun w => orientedTagR B (pairMixVert B k₃ k₄ w.val))
            (hx1_pos d) (hx2_pos f)
      exact TwoExpPred_imp_TwoExpTable (BMode_pos false) (BMode_pos false)
        (fun c => by
          fin_cases c <;> simp only [group6, kCellL, Prod.mk.injEq, ↓reduceIte]
          · exact mul_pos ((hmixProps k₁ k₂).2.2.2 0) ((hmixProps k₃ k₄).2.2.2 0)
          · exact mul_pos (mul_pos ((hmixProps k₁ k₂).2.2.2 1) ((hmixProps k₃ k₄).2.2.2 1)) (Real.exp_pos _)
          · exact mul_pos (mul_pos ((hmixProps k₁ k₂).2.2.2 1) ((hmixProps k₃ k₄).2.2.2 2)) (Real.exp_pos _)
          · exact mul_pos (mul_pos ((hmixProps k₁ k₂).2.2.2 2) ((hmixProps k₃ k₄).2.2.2 1)) (Real.exp_pos _)
          · have h20 : (2 : Fin 4) ≠ 0 := by decide
            simp only [h20, and_self, ↓reduceIte]
            exact mul_pos (mul_pos ((hmixProps k₁ k₂).2.2.2 2) ((hmixProps k₃ k₄).2.2.2 2)) (Real.exp_pos _)
          · have h10 : (1 : Fin 4) ≠ 0 := by decide
            have h20 : (2 : Fin 4) ≠ 0 := by decide
            have h30 : (3 : Fin 4) ≠ 0 := by decide
            simp only [h10, h20, h30, and_self, ↓reduceIte]
            exact add_pos (add_pos (add_pos (add_pos
              (mul_pos (mul_pos ((hmixProps k₁ k₂).2.2.2 1) ((hmixProps k₃ k₄).2.2.2 3)) (Real.exp_pos _))
              (mul_pos (mul_pos ((hmixProps k₁ k₂).2.2.2 2) ((hmixProps k₃ k₄).2.2.2 3)) (Real.exp_pos _)))
              (mul_pos (mul_pos ((hmixProps k₁ k₂).2.2.2 3) ((hmixProps k₃ k₄).2.2.2 1)) (Real.exp_pos _)))
              (mul_pos (mul_pos ((hmixProps k₁ k₂).2.2.2 3) ((hmixProps k₃ k₄).2.2.2 2)) (Real.exp_pos _)))
              (mul_pos (mul_pos ((hmixProps k₁ k₂).2.2.2 3) ((hmixProps k₃ k₄).2.2.2 3)) (Real.exp_pos _)))
        hpred
    · intro k₁ k₂
      simpa only [hMode] using hprice k₁ k₂
  · -- Mode H
    simp only [hMode, ↓reduceIte] at hsecOk hpass1
    rcases checkSecondary_sound B hsecOk with
      ⟨sec, hA0, hC0, hA1, hC1, hρ, hA0p, hA1p, hC0p, hC1p, hr0p, h2r0p⟩
    have hsec_pos : 0 < B.A0 ∧ 0 < B.A1 ∧ 0 < B.C0 ∧ 0 < B.C1 ∧ 0 < B.r0 ∧ 2 * B.r0 < RHO_DEN :=
      ⟨hA0p, hA1p, hC0p, hC1p, hr0p, h2r0p⟩
    have hverts' : ∀ v, v < B.v0.size →
        0 < B.v0[v]! ∧ 0 < B.v1[v]! ∧ 0 < B.v2[v]! ∧ 0 < B.v3[v]! ∧ B.tagIdx[v]! < B.uniqTags.size :=
      fun v hv => let h := hverts v hv; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
    set κ : ℝ := (B.kap : ℝ) / (KAP_DEN : ℝ)
    have hbaseH : ∀ good : Bool, ∀ j k : ℕ, k ≤ j → j < B.v0.size →
        (B.mask[j]! && B.mask[k]!) = good →
        TwoExpPred (BMode true) (if good then BMode true - 2 * alpha_v4 else BMode true)
          (group6 (kCellH sec κ good (orientedVertR B (2 * j)) (orientedVertR B (2 * k))
            (orientedTag4 B (2 * j)) (orientedTag4 B (2 * k)))) := fun good => by
      have hpassG : checkPass logTab4096 logTab256_32 expTab256_32 (mkPenTab32 logTab4096) B good = true := by
        cases good; exact hpass0; exact hpass1
      unfold checkPass at hpassG
      exact checkPass_vertex_sound_H B hMode sec hA0 hC0 hA1 hC1 hρ hsec_pos hUpos hverts'
        _ good _ _ _ _ _ _ _ _ hpassG
    -- Lift to ALL oriented pairs `(u, w)` with `(mask (u/2) && mask (w/2)) = good`!
    have horientH : ∀ u w : ℕ, u < 2 * B.v0.size → w < 2 * B.v0.size →
        let good := B.mask[u / 2]! && B.mask[w / 2]!
        TwoExpPred (BMode true) (if good then BMode true - 2 * alpha_v4 else BMode true)
          (group6 (kCellH sec κ good (orientedVertR B u) (orientedVertR B w)
            (orientedTag4 B u) (orientedTag4 B w))) := by
      have heven : ∀ j k : ℕ, j < B.v0.size → k < B.v0.size →
          let good := B.mask[j]! && B.mask[k]!
          TwoExpPred (BMode true) (if good then BMode true - 2 * alpha_v4 else BMode true)
            (group6 (kCellH sec κ good (orientedVertR B (2 * j)) (orientedVertR B (2 * k))
              (orientedTag4 B (2 * j)) (orientedTag4 B (2 * k)))) := by
        intro j k hj hk
        by_cases hkj : k ≤ j
        · exact hbaseH (B.mask[j]! && B.mask[k]!) j k hkj hj rfl
        · have hjk : j ≤ k := by omega
          have hcomm : (B.mask[k]! && B.mask[j]!) = (B.mask[j]! && B.mask[k]!) := Bool.and_comm _ _
          have h := (hbaseH (B.mask[k]! && B.mask[j]!) k j hjk hk rfl).symm
          rw [hcomm] at h
          have heq : group6 (kCellH sec κ (B.mask[j]! && B.mask[k]!)
                (orientedVertR B (2 * j)) (orientedVertR B (2 * k))
                (orientedTag4 B (2 * j)) (orientedTag4 B (2 * k))) =
              group6 (fun p => kCellH sec κ (B.mask[j]! && B.mask[k]!)
                (orientedVertR B (2 * k)) (orientedVertR B (2 * j))
                (orientedTag4 B (2 * k)) (orientedTag4 B (2 * j)) (p.2, p.1)) := by
            congr 1; funext p; exact kCellH_symm sec κ _ _ _ _ _ p
          dsimp only; rwa [heq]
      have hleft : ∀ u k : ℕ, u < 2 * B.v0.size → k < B.v0.size →
          let good := B.mask[u / 2]! && B.mask[k]!
          TwoExpPred (BMode true) (if good then BMode true - 2 * alpha_v4 else BMode true)
            (group6 (kCellH sec κ good (orientedVertR B u) (orientedVertR B (2 * k))
              (orientedTag4 B u) (orientedTag4 B (2 * k)))) := by
        intro u k hu hk
        rcases Nat.mod_two_eq_zero_or_one u with he | ho
        · have hu_eq : u = 2 * (u / 2) := by omega
          have h := heven (u / 2) k (by omega) hk
          simpa only [← hu_eq] using h
        · have hu_eq : u - 1 = 2 * (u / 2) := by omega
          have h := (heven (u / 2) k (by omega) hk).swapLeft
          have heq : group6 (kCellH sec κ (B.mask[u / 2]! && B.mask[k]!)
                (orientedVertR B u) (orientedVertR B (2 * k))
                (orientedTag4 B u) (orientedTag4 B (2 * k))) =
              group6 (fun p => kCellH sec κ (B.mask[u / 2]! && B.mask[k]!)
                (orientedVertR B (2 * (u / 2))) (orientedVertR B (2 * k))
                (orientedTag4 B (2 * (u / 2))) (orientedTag4 B (2 * k)) (swapIdx p.1, p.2)) := by
            congr 1; funext p
            rw [orientedTag4_odd B ho, hu_eq]
            have hveq : orientedVertR B u = fun s => orientedVertR B (2 * (u / 2)) (swapIdx s) :=
              funext fun s => by rw [orientedVertR_odd B ho s, hu_eq]
            rw [hveq]; exact kCellH_swapLeft sec κ _ _ _ _ _ (orientedTag4_swap B (2 * (u / 2))) p
          dsimp only; rwa [heq]
      intro u w hu hw
      rcases Nat.mod_two_eq_zero_or_one w with he | ho
      · have hw_eq : w = 2 * (w / 2) := by omega
        have h := hleft u (w / 2) hu (by omega)
        simpa only [← hw_eq] using h
      · have hw_eq : w - 1 = 2 * (w / 2) := by omega
        have h := (hleft u (w / 2) hu (by omega)).swapRight
        have heq : group6 (kCellH sec κ (B.mask[u / 2]! && B.mask[w / 2]!)
              (orientedVertR B u) (orientedVertR B w)
              (orientedTag4 B u) (orientedTag4 B w)) =
            group6 (fun p => kCellH sec κ (B.mask[u / 2]! && B.mask[w / 2]!)
              (orientedVertR B u) (orientedVertR B (2 * (w / 2)))
              (orientedTag4 B u) (orientedTag4 B (2 * (w / 2))) (p.1, swapIdx p.2)) := by
          congr 1; funext p
          rw [orientedTag4_odd B ho, hw_eq]
          have hveq : orientedVertR B w = fun s => orientedVertR B (2 * (w / 2)) (swapIdx s) :=
            funext fun s => by rw [orientedVertR_odd B ho s, hw_eq]
          rw [hveq]; exact kCellH_swapRight sec κ _ _ _ _ _ (orientedTag4_swap B (2 * (w / 2))) p
        dsimp only; rwa [heq]
    refine v4_band_site_bound_H G μ i ((B.lo : ℝ) / (TICKS_V4 : ℝ)) ((B.hi : ℝ) / (TICKS_V4 : ℝ))
      sec κ (by positivity) hm hlo hhi (bandXVec B) (fun k₁ k₂ s => (hmixProps k₁ k₂).2.2.2 s)
      (bandTagVec B) (bandFlag B)
      (fun x => (B.priceA[x.val]! : ℝ) / (M_V4 : ℝ))
      (fun x => (B.priceF[x.val]! : ℝ) / (M_V4 : ℝ))
      (fun x => (B.priceG[x.val]! : ℝ) / (M_V4 : ℝ))
      (fun _ => by positivity) (fun _ => by positivity) (fun _ => by positivity) ?_ ?_
    · intro k₁ k₂ k₃ k₄ J hcompat
      set isSpec := bandFlag B k₁ k₂ && bandFlag B k₃ k₄
      set β_H : ℝ := if isSpec then BMode true - 2 * alpha_v4 else BMode true
      have hβ_pos : 0 < β_H := by dsimp only [β_H]; cases isSpec <;> norm_num [BMode, cMode, b_v4, alpha_v4]
      have hβ_le : β_H ≤ BMode true := by dsimp only [β_H]; cases isSpec <;> norm_num [BMode, cMode, b_v4, alpha_v4]
      have hAI_pos : 0 < (if isSpec then sec.A₁ else sec.A₀) := by
        cases isSpec; exact sec.hA₀; exact sec.hA₁
      refine twoExpTable_imp_table_H sec κ (bandFlag B k₁ k₂) (bandFlag B k₃ k₄)
        (fun s => (hmixProps k₁ k₂).2.2.2 s) (fun s => (hmixProps k₃ k₄).2.2.2 s)
        (by simp [bandTagVec]) ?_ J hcompat
      have hpred : TwoExpPred (BMode true) β_H
          (group6 (kCellH sec κ isSpec (bandXVec B k₁ k₂) (bandXVec B k₃ k₄) (bandTagVec B k₁ k₂) (bandTagVec B k₃ k₄))) := by
        rcases hmixProps k₁ k₂ with ⟨hw1_sum, hw1_nn, hmv1, hx1_pos⟩
        rcases hmixProps k₃ k₄ with ⟨hw2_sum, hw2_nn, hmv2, hx2_pos⟩
        let c : Fin (pairMixLen B k₁ k₂) × Fin (pairMixLen B k₃ k₄) → ℝ :=
          fun p => pairMixWeight B k₁ k₂ p.1.val * pairMixWeight B k₃ k₄ p.2.val
        have hc_nn : ∀ p, 0 ≤ c p := fun p => mul_nonneg (hw1_nn p.1) (hw2_nn p.2)
        have hc_sum : ∑ p, c p = 1 := by
          rw [Fintype.sum_prod_type]
          simp only [c, ← Finset.mul_sum, hw2_sum, mul_one, hw1_sum]
        refine TwoExpPred_convex10 (BMode_pos true) hβ_pos hβ_le hc_nn hc_sum
          (K := fun p => kCellH sec κ isSpec
            (orientedVertR B (pairMixVert B k₁ k₂ p.1.val))
            (orientedVertR B (pairMixVert B k₃ k₄ p.2.val))
            (orientedTag4 B (pairMixVert B k₁ k₂ p.1.val))
            (orientedTag4 B (pairMixVert B k₃ k₄ p.2.val)))
          (fun p q _ => by
            unfold kCellH; dsimp only
            by_cases hq0 : q = (0, 0)
            · simp only [hq0, ↓reduceIte]
              exact mul_nonneg (mul_nonneg (hov_pos _ 0 (hmv1 p.1).1).le (hov_pos _ 0 (hmv2 p.2).1).le) (Real.rpow_nonneg hAI_pos.le _)
            · simp only [hq0, ↓reduceIte]; exact (Real.exp_pos _).le)
          (fun q _ => by
            unfold kCellH; dsimp only
            by_cases hq0 : q = (0, 0)
            · simp only [hq0, ↓reduceIte]
              exact mul_nonneg (mul_nonneg (hx1_pos 0).le (hx2_pos 0).le) (Real.rpow_nonneg hAI_pos.le _)
            · simp only [hq0, ↓reduceIte]; exact (Real.exp_pos _).le)
          ?_ ?_ ?_
        · simp only [kCellH, ↓reduceIte, bandXVec, Fintype.sum_prod_type, c]
          rw [Finset.sum_mul, Finset.sum_mul]
          refine le_of_eq (Finset.sum_congr rfl fun u _ => ?_)
          rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun w _ => by ring
        · intro ⟨d, f⟩ hcomp hdf
          have hd0 : d ≠ 0 := by revert hcomp hdf; fin_cases d <;> fin_cases f <;> decide
          have hf0 : f ≠ 0 := by revert hcomp hdf; fin_cases d <;> fin_cases f <;> decide
          -- Factor out the state-only constant `exp(C_{d,f} / BMode true)` after raising to `β_H / BMode true`!
          set Cdf : ℝ := (if isSpec then κ * (psiState d * psiState f) else 0) -
            2 * alpha_v4 * Real.log (if isSpec then sec.C₁ else sec.C₀) -
            (if isMidPair d f then (alpha_v4 / 2) * Real.log ((if isSpec then sec.A₁ else sec.A₀) / (if isSpec then sec.C₁ else sec.C₀)) else 0) -
            (if isSpec then 2 * alpha_v4 * Real.log (tTail sec.ρ d * tTail sec.ρ f) else 0)
          have hrpow_k : ∀ (vx vy : ℝ) (tx ty : ℝ), 0 < vx → 0 < vy →
              (Real.exp ((BMode true * Real.log (vx * vy) + BMode true * (tx * ty) + Cdf) / β_H)) ^ (β_H / BMode true) =
              (vx * vy * Real.exp (tx * ty)) * Real.exp (Cdf / BMode true) := by
            intro vx vy tx ty hvx hvy
            rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
            have hmul : (BMode true * Real.log (vx * vy) + BMode true * (tx * ty) + Cdf) / β_H * (β_H / BMode true) =
                Real.log (vx * vy) + tx * ty + Cdf / BMode true := by
              field_simp [hβ_pos.ne', (BMode_pos true).ne']
            rw [hmul, Real.exp_add, Real.exp_add, Real.exp_log (mul_pos hvx hvy)]
          have hL : (kCellH sec κ isSpec (bandXVec B k₁ k₂) (bandXVec B k₃ k₄)
              (bandTagVec B k₁ k₂) (bandTagVec B k₃ k₄) (d, f)) ^ (β_H / BMode true) =
              (bandXVec B k₁ k₂ d * bandXVec B k₃ k₄ f *
                Real.exp (bandTagVec B k₁ k₂ d * bandTagVec B k₃ k₄ f)) * Real.exp (Cdf / BMode true) := by
            have heq : kCellH sec κ isSpec (bandXVec B k₁ k₂) (bandXVec B k₃ k₄)
                (bandTagVec B k₁ k₂) (bandTagVec B k₃ k₄) (d, f) =
                Real.exp ((BMode true * Real.log (bandXVec B k₁ k₂ d * bandXVec B k₃ k₄ f) +
                  BMode true * (bandTagVec B k₁ k₂ d * bandTagVec B k₃ k₄ f) + Cdf) / β_H) := by
              unfold kCellH; simp only [hdf, ↓reduceIte]; congr 1; simp only [Cdf, β_H]; ring
            rw [heq]; exact hrpow_k _ _ _ _ (hx1_pos d) (hx2_pos f)
          have hR : ∀ p : Fin (pairMixLen B k₁ k₂) × Fin (pairMixLen B k₃ k₄),
              (kCellH sec κ isSpec (orientedVertR B (pairMixVert B k₁ k₂ p.1.val))
                (orientedVertR B (pairMixVert B k₃ k₄ p.2.val))
                (orientedTag4 B (pairMixVert B k₁ k₂ p.1.val))
                (orientedTag4 B (pairMixVert B k₃ k₄ p.2.val)) (d, f)) ^ (β_H / BMode true) =
              (orientedVertR B (pairMixVert B k₁ k₂ p.1.val) d *
                orientedVertR B (pairMixVert B k₃ k₄ p.2.val) f *
                Real.exp (orientedTagR B (pairMixVert B k₁ k₂ p.1.val) *
                  orientedTagR B (pairMixVert B k₃ k₄ p.2.val))) * Real.exp (Cdf / BMode true) := fun p => by
            have heq : kCellH sec κ isSpec (orientedVertR B (pairMixVert B k₁ k₂ p.1.val))
                (orientedVertR B (pairMixVert B k₃ k₄ p.2.val))
                (orientedTag4 B (pairMixVert B k₁ k₂ p.1.val))
                (orientedTag4 B (pairMixVert B k₃ k₄ p.2.val)) (d, f) =
                Real.exp ((BMode true * Real.log (orientedVertR B (pairMixVert B k₁ k₂ p.1.val) d *
                    orientedVertR B (pairMixVert B k₃ k₄ p.2.val) f) +
                  BMode true * (orientedTagR B (pairMixVert B k₁ k₂ p.1.val) *
                    orientedTagR B (pairMixVert B k₃ k₄ p.2.val)) + Cdf) / β_H) := by
              unfold kCellH; simp only [hdf, ↓reduceIte, orientedTag4, hd0, hf0]; congr 1; simp only [Cdf, β_H]; ring
            rw [heq]; exact hrpow_k _ _ _ _ (hov_pos _ d (hmv1 p.1).1) (hov_pos _ f (hmv2 p.2).1)
          rw [hL]; simp_rw [hR, ← mul_assoc, ← Finset.sum_mul]
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          simp only [bandTagVec, hd0, hf0, ↓reduceIte, Fintype.sum_prod_type, c]
          simpa only [bandXVec, mul_assoc] using mix_exp_tag_le hw1_nn hw2_nn
            (fun u => hov_pos _ d (hmv1 u).1) (fun w => hov_pos _ f (hmv2 w).1)
            (fun u => orientedTagR B (pairMixVert B k₁ k₂ u.val))
            (fun w => orientedTagR B (pairMixVert B k₃ k₄ w.val))
            (hx1_pos d) (hx2_pos f)
        · intro p
          have hfl : (B.mask[pairMixVert B k₁ k₂ p.1.val / 2]! &&
              B.mask[pairMixVert B k₃ k₄ p.2.val / 2]!) = isSpec := by
            rw [(hmv1 p.1).2, (hmv2 p.2).2]
          have h := horientH _ _ (hmv1 p.1).1 (hmv2 p.2).1
          simpa only [hfl] using h
      exact TwoExpPred_imp_TwoExpTable (BMode_pos true) hβ_pos
        (fun c => by
          fin_cases c <;> simp only [group6, kCellH, Prod.mk.injEq, ↓reduceIte]
          · exact mul_pos (mul_pos ((hmixProps k₁ k₂).2.2.2 0) ((hmixProps k₃ k₄).2.2.2 0)) (Real.rpow_pos_of_pos hAI_pos _)
          · exact Real.exp_pos _
          · exact Real.exp_pos _
          · exact Real.exp_pos _
          · have h20 : (2 : Fin 4) ≠ 0 := by decide
            simp only [h20, and_self, ↓reduceIte]; exact Real.exp_pos _
          · have h10 : (1 : Fin 4) ≠ 0 := by decide
            have h20 : (2 : Fin 4) ≠ 0 := by decide
            have h30 : (3 : Fin 4) ≠ 0 := by decide
            simp only [h10, h20, h30, and_self, ↓reduceIte]
            exact add_pos (add_pos (add_pos (add_pos (Real.exp_pos _) (Real.exp_pos _)) (Real.exp_pos _)) (Real.exp_pos _)) (Real.exp_pos _))
        hpred
    · intro k₁ k₂
      simpa only [hMode] using hprice k₁ k₂

end C6V4
