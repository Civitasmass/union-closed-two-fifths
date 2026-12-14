/-
Copyright (c) 2026 Jing Qian. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import C6V4Exec
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Data.Rat.Cast.Order

/-!
# High-Precision Directed Integer Logarithms (`C6V4.DirectedLog`)

Provides the `UNIT = 10^21` directed integer logarithm `quicklogLo a b : ℤ` backed by a
4096-entry table `logTab4096` and 4-term alternating Taylor polynomial `t - t^2/2 + t^3/3 - t^4/4`,
matching `verify.py` bit-for-bit, together with `hbLo`, `hbHi`, `binaryPenalty`, and `upperExp`
soundness theorems — all proved purely inside Lean's kernel.
-/

@[expose] public section

open scoped BigOperators

namespace C6V4

/-- Binary entropy `h(x) = -x log x - (1 - x) log (1 - x)`. -/
noncomputable def binEnt (x : ℝ) : ℝ :=
  Real.negMulLog x + Real.negMulLog (1 - x)

lemma binEnt_zero : binEnt 0 = 0 := by simp [binEnt]
lemma binEnt_one : binEnt 1 = 0 := by simp [binEnt]
lemma binEnt_symm (x : ℝ) : binEnt (1 - x) = binEnt x := by simp [binEnt, add_comm]

lemma binEnt_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ binEnt x :=
  add_nonneg (Real.negMulLog_nonneg h0 h1) (Real.negMulLog_nonneg (by linarith) (by linarith))

lemma binEnt_eq {x : ℝ} : binEnt x = -x * Real.log x - (1 - x) * Real.log (1 - x) := by
  simp only [binEnt, Real.negMulLog]; ring

/-- Bernoulli relative entropy `D_bin(z ‖ r)`. -/
noncomputable def klBin (z r : ℝ) : ℝ :=
  (if z = 0 then 0 else z * Real.log (z / r)) +
  (if z = 1 then 0 else (1 - z) * Real.log ((1 - z) / (1 - r)))

lemma klBin_nonneg {z r : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hr0 : 0 < r) (hr1 : r < 1) :
    0 ≤ klBin z r := by
  unfold klBin
  by_cases h0 : z = 0
  · subst h0
    simp only [↓reduceIte, zero_ne_one, sub_zero, one_mul, zero_add]
    have hpos : 0 < 1 - r := by linarith
    have hlog := Real.log_le_sub_one_of_pos hpos
    rw [one_div, Real.log_inv]
    linarith
  · by_cases h1 : z = 1
    · subst h1
      simp only [one_ne_zero, ↓reduceIte, one_mul, add_zero]
      have hlog := Real.log_le_sub_one_of_pos hr0
      rw [one_div, Real.log_inv]
      linarith
    · simp only [h0, h1, ↓reduceIte]
      have hz_pos : 0 < z := lt_of_le_of_ne hz0 (Ne.symm h0)
      have h1z_pos : 0 < 1 - z := by
        have : z < 1 := lt_of_le_of_ne hz1 h1
        linarith
      have h1r_pos : 0 < 1 - r := by linarith
      have hl1 := Real.log_le_sub_one_of_pos (div_pos hr0 hz_pos)
      have hl2 := Real.log_le_sub_one_of_pos (div_pos h1r_pos h1z_pos)
      have hm1 := mul_le_mul_of_nonneg_left hl1 hz_pos.le
      have hm2 := mul_le_mul_of_nonneg_left hl2 h1z_pos.le
      have hrw1 : Real.log (r / z) = -Real.log (z / r) := by rw [← Real.log_inv, inv_div]
      have hrw2 : Real.log ((1 - r) / (1 - z)) = -Real.log ((1 - z) / (1 - r)) := by
        rw [← Real.log_inv, inv_div]
      rw [hrw1] at hm1; rw [hrw2] at hm2
      have ha1 : z * (r / z - 1) = r - z := by field_simp [hz_pos.ne']
      have ha2 : (1 - z) * ((1 - r) / (1 - z) - 1) = z - r := by field_simp [h1z_pos.ne']; ring
      linarith

lemma LOG2_LO_eq : LOG2_LO = reducedLogLo 2 1 := by decide
lemma LOG2_HI_eq : LOG2_HI = LOG2_LO + 150 := by decide

/-! ### Elementary Calculus Inequalities -/

lemma log_one_add_ge_poly4 {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4 ≤ Real.log (1 + t) := by
  let f : ℝ → ℝ := fun x => Real.log (1 + x) - (x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4)
  have hf_deriv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt f (x ^ 4 / (1 + x)) x := by
    intro x hx
    have h1 : 0 < 1 + x := by linarith [Set.mem_Ici.mp hx]
    have hd_log : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + x)) x := by
      have hadd : HasDerivAt (fun x : ℝ => 1 + x) 1 x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id' x)
      simpa using hadd.log h1.ne'
    have hd1 : HasDerivAt (fun x : ℝ => x) 1 x := hasDerivAt_id' x
    have hd2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) (2 * x ^ 1 / 2) x :=
      (hasDerivAt_pow 2 x).div_const 2
    have hd3 : HasDerivAt (fun x : ℝ => x ^ 3 / 3) (3 * x ^ 2 / 3) x :=
      (hasDerivAt_pow 3 x).div_const 3
    have hd4 : HasDerivAt (fun x : ℝ => x ^ 4 / 4) (4 * x ^ 3 / 4) x :=
      (hasDerivAt_pow 4 x).div_const 4
    have hdiff := hd_log.fun_sub (((hd1.fun_sub hd2).fun_add hd3).fun_sub hd4)
    have hval : 1 / (1 + x) - (1 - 2 * x ^ 1 / 2 + 3 * x ^ 2 / 3 - 4 * x ^ 3 / 4) =
        x ^ 4 / (1 + x) := by
      field_simp [h1.ne']; ring
    rwa [hval] at hdiff
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun x hx => (hf_deriv x hx).continuousAt.continuousWithinAt
    · intro x hx
      exact (hf_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : 0 ≤ x := interior_subset hx
      rw [(hf_deriv x hx').deriv]
      positivity
  have h0 : f 0 ≤ f t := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at h0
  dsimp only [f] at h0
  linarith

private lemma hasDerivAt_log_ratio {u : ℝ} (hp1 : 0 < 1 + u) (hm1 : 0 < 1 - u) :
    HasDerivAt (fun u : ℝ => Real.log (1 + u) - Real.log (1 - u)) (2 / (1 - u ^ 2)) u := by
  have hd1 : HasDerivAt (fun u : ℝ => Real.log (1 + u)) (1 / (1 + u)) u := by
    have hadd : HasDerivAt (fun u : ℝ => 1 + u) 1 u := by
      simpa using (hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_id' u)
    simpa using hadd.log hp1.ne'
  have hd2 : HasDerivAt (fun u : ℝ => Real.log (1 - u)) (-1 / (1 - u)) u := by
    have hsub : HasDerivAt (fun u : ℝ => 1 - u) (-1) u := by
      simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)
    simpa using hsub.log hm1.ne'
  have hdiff := hd1.fun_sub hd2
  have hsq : 1 - u ^ 2 ≠ 0 := by nlinarith
  have hval : 1 / (1 + u) - -1 / (1 - u) = 2 / (1 - u ^ 2) := by
    field_simp [hp1.ne', hm1.ne', hsq]; ring
  rwa [hval] at hdiff

private lemma hasDerivAt_atanhPoly (N : ℕ) (u : ℝ) :
    HasDerivAt
      (fun u : ℝ => 2 * ∑ k ∈ Finset.range N, u ^ (2 * k + 1) / (2 * k + 1 : ℝ))
      (2 * ∑ k ∈ Finset.range N, u ^ (2 * k)) u := by
  have hterm : ∀ k ∈ Finset.range N,
      HasDerivAt (fun u : ℝ => u ^ (2 * k + 1) / (2 * k + 1 : ℝ)) (u ^ (2 * k)) u := by
    intro k _
    have hp := (hasDerivAt_pow (2 * k + 1) u).div_const (2 * k + 1 : ℝ)
    have hne : (2 * k + 1 : ℝ) ≠ 0 := by positivity
    have hval : ((2 * k + 1 : ℕ) : ℝ) * u ^ (2 * k + 1 - 1) / (2 * k + 1 : ℝ) = u ^ (2 * k) := by
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      field_simp [hne]
    rwa [hval] at hp
  have hsum := HasDerivAt.fun_sum hterm
  exact hsum.const_mul 2

lemma log_div_ge_series (N : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    2 * (∑ k ∈ Finset.range N, x ^ (2 * k + 1) / (2 * k + 1 : ℝ)) ≤
      Real.log ((1 + x) / (1 - x)) := by
  let g : ℝ → ℝ := fun u =>
    (Real.log (1 + u) - Real.log (1 - u)) -
      2 * ∑ k ∈ Finset.range N, u ^ (2 * k + 1) / (2 * k + 1 : ℝ)
  have hg_deriv : ∀ u ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt g (2 * u ^ (2 * N) / (1 - u ^ 2)) u := by
    intro u hu
    have hp1 : 0 < 1 + u := by linarith [hu.1]
    have hm1 : 0 < 1 - u := by linarith [hu.2]
    have hsq : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2]
    have hdiff := (hasDerivAt_log_ratio hp1 hm1).fun_sub (hasDerivAt_atanhPoly N u)
    have hgeom : (∑ k ∈ Finset.range N, (u ^ 2) ^ k) * (1 - u ^ 2) = 1 - (u ^ 2) ^ N := by
      have h := geom_sum_mul (u ^ 2) N
      linarith
    have hpow : ∀ k, (u ^ 2) ^ k = u ^ (2 * k) := fun k => by rw [← pow_mul]
    simp_rw [hpow] at hgeom
    have hval : 2 / (1 - u ^ 2) - 2 * ∑ k ∈ Finset.range N, u ^ (2 * k) =
        2 * u ^ (2 * N) / (1 - u ^ 2) := by
      field_simp [hsq]
      linarith
    rwa [hval] at hdiff
  have hmono : MonotoneOn g (Set.Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · exact fun u hu => (hg_deriv u hu).continuousAt.continuousWithinAt
    · intro u hu
      exact (hg_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu' : u ∈ Set.Ico (0 : ℝ) 1 := interior_subset hu
      rw [(hg_deriv u hu').deriv]
      have hu0 : 0 ≤ u := hu'.1
      have hden : 0 < 1 - u ^ 2 := by nlinarith [hu'.1, hu'.2]
      positivity
  have h0 : g 0 ≤ g x := hmono ⟨le_rfl, zero_lt_one⟩ ⟨hx0, hx1⟩ hx0
  have hg0 : g 0 = 0 := by
    dsimp only [g]
    have hsum0 : ∑ k ∈ Finset.range N, (0 : ℝ) ^ (2 * k + 1) / (2 * k + 1 : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [zero_pow (by omega), zero_div]
    rw [hsum0]; norm_num
  have hdiv : Real.log ((1 + x) / (1 - x)) = Real.log (1 + x) - Real.log (1 - x) :=
    Real.log_div (by linarith) (by linarith)
  rw [hg0] at h0; dsimp only [g] at h0; linarith

lemma log_div_le_series_rem (N : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 3) :
    Real.log ((1 + x) / (1 - x)) ≤
      2 * (∑ k ∈ Finset.range N, x ^ (2 * k + 1) / (2 * k + 1 : ℝ)) +
        (9 / 4 : ℝ) * x ^ (2 * N + 1) / (2 * N + 1 : ℝ) := by
  let h : ℝ → ℝ := fun u =>
    (2 * ∑ k ∈ Finset.range N, u ^ (2 * k + 1) / (2 * k + 1 : ℝ) +
      (9 / 4 : ℝ) * u ^ (2 * N + 1) / (2 * N + 1 : ℝ)) -
    (Real.log (1 + u) - Real.log (1 - u))
  have hh_deriv : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 3),
      HasDerivAt h (u ^ (2 * N) * (9 / 4 - 2 / (1 - u ^ 2))) u := by
    intro u hu
    have hp1 : 0 < 1 + u := by linarith [hu.1]
    have hm1 : 0 < 1 - u := by linarith [hu.2]
    have hsq : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2]
    have hrem : HasDerivAt (fun u : ℝ => (9 / 4 : ℝ) * u ^ (2 * N + 1) / (2 * N + 1 : ℝ))
        ((9 / 4 : ℝ) * u ^ (2 * N)) u := by
      have hr := ((hasDerivAt_pow (2 * N + 1) u).const_mul (9 / 4 : ℝ)).div_const (2 * N + 1 : ℝ)
      have hne : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
      have hval : (9 / 4 : ℝ) * (((2 * N + 1 : ℕ) : ℝ) * u ^ (2 * N + 1 - 1)) / (2 * (N : ℝ) + 1) =
          (9 / 4 : ℝ) * u ^ (2 * N) := by
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        field_simp [hne]
      rwa [hval] at hr
    have hdiff := ((hasDerivAt_atanhPoly N u).fun_add hrem).fun_sub (hasDerivAt_log_ratio hp1 hm1)
    have hgeom : (∑ k ∈ Finset.range N, (u ^ 2) ^ k) * (1 - u ^ 2) = 1 - (u ^ 2) ^ N := by
      have hg := geom_sum_mul (u ^ 2) N
      linarith
    have hpow : ∀ k, (u ^ 2) ^ k = u ^ (2 * k) := fun k => by rw [← pow_mul]
    simp_rw [hpow] at hgeom
    have hval : 2 * (∑ k ∈ Finset.range N, u ^ (2 * k)) + (9 / 4 : ℝ) * u ^ (2 * N) -
        2 / (1 - u ^ 2) = u ^ (2 * N) * (9 / 4 - 2 / (1 - u ^ 2)) := by
      field_simp [hsq]
      linarith
    rwa [hval] at hdiff
  have hmono : MonotoneOn h (Set.Icc 0 (1 / 3)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 3))
    · exact fun u hu => (hh_deriv u hu).continuousAt.continuousWithinAt
    · intro u hu
      exact (hh_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu' : u ∈ Set.Icc (0 : ℝ) (1 / 3) := interior_subset hu
      rw [(hh_deriv u hu').deriv]
      have hden : 8 / 9 ≤ 1 - u ^ 2 := by nlinarith [hu'.1, hu'.2]
      have hden_pos : 0 < 1 - u ^ 2 := by linarith
      have hfrac : 2 / (1 - u ^ 2) ≤ 9 / 4 := by
        rw [div_le_iff₀ hden_pos]; linarith
      exact mul_nonneg (pow_nonneg hu'.1 _) (by linarith)
  have h0 : h 0 ≤ h x := hmono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx1⟩ hx0
  have hh0 : h 0 = 0 := by
    dsimp only [h]
    have hsum0 : ∑ k ∈ Finset.range N, (0 : ℝ) ^ (2 * k + 1) / (2 * k + 1 : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [zero_pow (by omega), zero_div]
    rw [hsum0, zero_pow (by omega : 2 * N + 1 ≠ 0)]; norm_num
  have hdiv : Real.log ((1 + x) / (1 - x)) = Real.log (1 + x) - Real.log (1 - x) :=
    Real.log_div (by linarith) (by linarith)
  rw [hh0] at h0; dsimp only [h] at h0; linarith

/-! ### Soundness of `reducedLogLo`, `LOG2_HI`, `logLo`, and `quicklogLo` -/

private lemma reducedLogRec_le {u v : ℕ} (hv : 0 < v) :
    ∀ (m j p : ℕ), (p : ℝ) ≤ (UNIT : ℝ) * ((u : ℝ) / (v : ℝ)) ^ j →
      (reducedLogRec u v m j p : ℝ) ≤
        2 * (UNIT : ℝ) * ∑ k ∈ Finset.range m,
          ((u : ℝ) / (v : ℝ)) ^ (j + 2 * k) / ((j + 2 * k : ℕ) : ℝ)
  | 0, _, _, _ => by simp [reducedLogRec]
  | m + 1, j, p, hp => by
      simp only [reducedLogRec, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      have hnext : ((p * u * u / (v * v) : ℕ) : ℝ) ≤ (UNIT : ℝ) * ((u : ℝ) / (v : ℝ)) ^ (j + 2) := by
        have h1 : ((p * u * u / (v * v) : ℕ) : ℝ) ≤ ((p * u * u : ℕ) : ℝ) / ((v * v : ℕ) : ℝ) :=
          Nat.cast_div_le
        have h2 : ((p * u * u : ℕ) : ℝ) / ((v * v : ℕ) : ℝ) = (p : ℝ) * ((u : ℝ) / (v : ℝ)) ^ 2 := by
          push_cast; ring
        have h3 : (p : ℝ) * ((u : ℝ) / (v : ℝ)) ^ 2 ≤
            (UNIT : ℝ) * ((u : ℝ) / (v : ℝ)) ^ j * ((u : ℝ) / (v : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right hp (by positivity)
        have h4 : (UNIT : ℝ) * ((u : ℝ) / (v : ℝ)) ^ j * ((u : ℝ) / (v : ℝ)) ^ 2 =
            (UNIT : ℝ) * ((u : ℝ) / (v : ℝ)) ^ (j + 2) := by
          rw [pow_add]; ring
        linarith
      have ih := reducedLogRec_le hv m (j + 2) (p * u * u / (v * v)) hnext
      have hterm : ((p / j : ℕ) : ℝ) ≤ (UNIT : ℝ) * ((u : ℝ) / (v : ℝ)) ^ j / (j : ℝ) := by
        by_cases hj : j = 0
        · subst hj; simp
        · have h1 : ((p / j : ℕ) : ℝ) ≤ (p : ℝ) / (j : ℝ) := Nat.cast_div_le
          exact h1.trans (div_le_div_of_nonneg_right hp (Nat.cast_nonneg j))
      rw [Finset.sum_range_succ']
      simp only [Nat.mul_zero, Nat.add_zero]
      have hcongr : ∑ k ∈ Finset.range m, ((u : ℝ) / (v : ℝ)) ^ (j + 2 * (k + 1)) / ((j : ℝ) + 2 * ((k + 1 : ℕ) : ℝ)) =
          ∑ k ∈ Finset.range m, ((u : ℝ) / (v : ℝ)) ^ ((j + 2) + 2 * k) / (((j + 2) + 2 * k : ℕ) : ℝ) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have h1 : j + 2 * (k + 1) = (j + 2) + 2 * k := by omega
        rw [h1]; push_cast; ring
      have hzero : (j : ℝ) + 2 * ((0 : ℕ) : ℝ) = (j : ℝ) := by simp
      rw [hcongr, hzero, mul_add]
      have hmul : 2 * (UNIT : ℝ) * (((u : ℝ) / (v : ℝ)) ^ j / (j : ℝ)) =
          2 * ((UNIT : ℝ) * ((u : ℝ) / (v : ℝ)) ^ j / (j : ℝ)) := by ring
      rw [hmul]
      linarith

lemma reducedLogLo_le_log {a b : ℕ} (hb : 0 < b) (hba : b ≤ a) :
    (reducedLogLo a b : ℝ) / (UNIT : ℝ) ≤ Real.log ((a : ℝ) / (b : ℝ)) := by
  have ha : 0 < a := lt_of_lt_of_le hb hba
  have hv : 0 < a + b := by omega
  have haR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hbaR : (b : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr hba
  set u := a - b
  set v := a + b
  have huR : (u : ℝ) = (a : ℝ) - (b : ℝ) := Nat.cast_sub hba
  have hvR : (v : ℝ) = (a : ℝ) + (b : ℝ) := by simp [v]
  set x : ℝ := (u : ℝ) / (v : ℝ)
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := by
    rw [div_lt_one (Nat.cast_pos.mpr hv)]
    rw [huR, hvR]; linarith
  have hrat : (1 + x) / (1 - x) = (a : ℝ) / (b : ℝ) := by
    have hvne : (v : ℝ) ≠ 0 := (Nat.cast_pos.mpr hv).ne'
    have h1x : 1 + x = 2 * (a : ℝ) / (v : ℝ) := by
      simp only [x]; rw [huR, hvR]; field_simp [hvne]; ring
    have hmx : 1 - x = 2 * (b : ℝ) / (v : ℝ) := by
      simp only [x]; rw [huR, hvR]; field_simp [hvne]; ring
    rw [h1x, hmx]; field_simp [hvne, hbR.ne']
  have hp1 : ((UNIT * u / v : ℕ) : ℝ) ≤ (UNIT : ℝ) * x ^ 1 := by
    have h1 : ((UNIT * u / v : ℕ) : ℝ) ≤ ((UNIT * u : ℕ) : ℝ) / (v : ℝ) := Nat.cast_div_le
    rw [Nat.cast_mul, mul_div_assoc] at h1
    simpa [x] using h1
  have hrec := reducedLogRec_le hv 25 1 (UNIT * u / v) hp1
  have hser := log_div_ge_series 25 hx0 hx1
  rw [hrat] at hser
  have hU : (0 : ℝ) < (UNIT : ℝ) := by norm_num [UNIT]
  rw [div_le_iff₀ hU]
  have hidx : ∀ k : ℕ, (1 + 2 * k : ℕ) = 2 * k + 1 := fun k => by omega
  have hsum_eq : (∑ k ∈ Finset.range 25, ((u : ℝ) / (v : ℝ)) ^ (1 + 2 * k) / ((1 + 2 * k : ℕ) : ℝ)) =
      ∑ k ∈ Finset.range 25, x ^ (2 * k + 1) / (2 * k + 1 : ℝ) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hidx k]; simp only [x]; push_cast; ring
  have hrec' : (reducedLogLo a b : ℝ) ≤ 2 * (UNIT : ℝ) *
      ∑ k ∈ Finset.range 25, x ^ (2 * k + 1) / (2 * k + 1 : ℝ) := by
    rw [← hsum_eq]; exact hrec
  nlinarith

private lemma arrayGetZero_makeLogTab (m i : ℕ) (hi : i < m) :
    arrayGetZero (makeLogTab m) i = reducedLogLo (4096 + i) 4096 := by
  unfold arrayGetZero makeLogTab
  have hsz : i < (Array.ofFn (fun j : Fin m => reducedLogLo (4096 + j.val) 4096)).size := by
    rw [Array.size_ofFn]; exact hi
  rw [dite_eq_left hsz, Array.getElem_ofFn]

/-- Soundness of any table built by `makeLogTab m` (abstract `m` avoids kernel array expansion). -/
lemma makeLogTab_spec (m : ℕ) :
    ∀ i < m, (arrayGetZero (makeLogTab m) i : ℝ) / (UNIT : ℝ) ≤
      Real.log (((4096 + i : ℕ) : ℝ) / 4096) := by
  intro i hi
  rw [arrayGetZero_makeLogTab m i hi]
  have h := reducedLogLo_le_log (a := 4096 + i) (b := 4096) (by omega) (by omega)
  rwa [Nat.cast_ofNat] at h

lemma logTab4096_spec :
    ∀ i < 4097, (arrayGetZero logTab4096 i : ℝ) / (UNIT : ℝ) ≤
      Real.log (((4096 + i : ℕ) : ℝ) / 4096) :=
  makeLogTab_spec 4097

lemma log_two_le_LOG2_HI : Real.log 2 ≤ (LOG2_HI : ℝ) / (UNIT : ℝ) := by
  have h1 := log_div_le_series_rem 25 (x := 1 / 3) (by norm_num) le_rfl
  have hrat : (1 + (1 / 3 : ℝ)) / (1 - (1 / 3 : ℝ)) = 2 := by norm_num
  rw [hrat] at h1
  have hnum : 2 * (∑ k ∈ Finset.range 25, ((1 / 3 : ℝ) ^ (2 * k + 1)) / (2 * k + 1 : ℝ)) +
      (9 / 4 : ℝ) * (1 / 3 : ℝ) ^ (2 * 25 + 1) / (2 * 25 + 1 : ℝ) ≤ (LOG2_HI : ℝ) / (UNIT : ℝ) := by
    norm_num [Finset.sum_range_succ, LOG2_HI, UNIT]
  exact h1.trans hnum

lemma LOG2_LO_le_log_two : (LOG2_LO : ℝ) / (UNIT : ℝ) ≤ Real.log 2 := by
  rw [LOG2_LO_eq]
  have h := reducedLogLo_le_log (a := 2) (b := 1) (by omega) (by omega)
  simpa using h

/-! ### Bit-Shift Reduction Helpers -/

private lemma zpow_two_rel (a b : ℕ) :
    let k0 : ℤ := (Nat.log2 a : ℤ) - (Nat.log2 b : ℤ)
    let a1 : ℕ := if k0 < 0 then a * 2 ^ k0.natAbs else a
    let b1 : ℕ := if k0 < 0 then b else b * 2 ^ k0.natAbs
    ((a : ℝ) / (b : ℝ)) = ((a1 : ℝ) / (b1 : ℝ)) * (2 : ℝ) ^ k0 := by
  intro k0 a1 b1
  by_cases hk : k0 < 0
  · simp only [a1, b1, hk, ↓reduceIte, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hka : (k0.natAbs : ℤ) = -k0 := Int.ofNat_natAbs_of_nonpos hk.le
    have hpow : (2 : ℝ) ^ k0.natAbs * (2 : ℝ) ^ k0 = 1 := by
      rw [← zpow_natCast (2 : ℝ) k0.natAbs, hka, zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ (by norm_num))]
    calc (a : ℝ) / (b : ℝ)
        = ((a : ℝ) / (b : ℝ)) * ((2 : ℝ) ^ k0.natAbs * (2 : ℝ) ^ k0) := by rw [hpow, mul_one]
      _ = (a : ℝ) * (2 : ℝ) ^ k0.natAbs / (b : ℝ) * (2 : ℝ) ^ k0 := by ring
  · simp only [a1, b1, hk, ↓reduceIte, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hk_nn : 0 ≤ k0 := not_lt.mp hk
    have hka : (k0.natAbs : ℤ) = k0 := Int.natAbs_of_nonneg hk_nn
    have hpow : (2 : ℝ) ^ k0 = (2 : ℝ) ^ k0.natAbs := by
      rw [← zpow_natCast (2 : ℝ) k0.natAbs, hka]
    rw [hpow]
    have h2ne : (2 : ℝ) ^ k0.natAbs ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp [h2ne]

private lemma range_reduce_bounds {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    let k0 : ℤ := (Nat.log2 a : ℤ) - (Nat.log2 b : ℤ)
    let a1 : ℕ := if k0 < 0 then a * 2 ^ k0.natAbs else a
    let b1 : ℕ := if k0 < 0 then b else b * 2 ^ k0.natAbs
    let a2 : ℕ := if a1 < b1 then 2 * a1 else a1
    let k : ℤ := if a1 < b1 then k0 - 1 else k0
    0 < b1 ∧ b1 ≤ a2 ∧ a2 < 2 * b1 ∧
      ((a : ℝ) / (b : ℝ)) = ((a2 : ℝ) / (b1 : ℝ)) * (2 : ℝ) ^ k := by
  intro k0 a1 b1 a2 k
  have ha_lo : 2 ^ Nat.log2 a ≤ a := Nat.log2_self_le ha.ne'
  have ha_hi : a < 2 ^ (Nat.log2 a + 1) := Nat.lt_log2_self
  have hb_lo : 2 ^ Nat.log2 b ≤ b := Nat.log2_self_le hb.ne'
  have hb_hi : b < 2 ^ (Nat.log2 b + 1) := Nat.lt_log2_self
  have hpow_succ : ∀ n, 2 ^ (n + 1) = 2 * 2 ^ n := fun n => by ring
  have h1 : b1 < 2 * a1 ∧ a1 < 2 * b1 ∧ 0 < b1 := by
    by_cases hk : k0 < 0
    · have hlt : Nat.log2 a < Nat.log2 b := by omega
      have habs : k0.natAbs = Nat.log2 b - Nat.log2 a := by omega
      have hadd : Nat.log2 a + k0.natAbs = Nat.log2 b := by omega
      have ha1_lo : 2 ^ Nat.log2 b ≤ a1 := by
        simp only [a1, hk, ↓reduceIte]
        calc 2 ^ Nat.log2 b = 2 ^ Nat.log2 a * 2 ^ k0.natAbs := by rw [← pow_add, hadd]
          _ ≤ a * 2 ^ k0.natAbs := Nat.mul_le_mul_right _ ha_lo
      have ha1_hi : a1 < 2 * 2 ^ Nat.log2 b := by
        simp only [a1, hk, ↓reduceIte]
        calc a * 2 ^ k0.natAbs < 2 ^ (Nat.log2 a + 1) * 2 ^ k0.natAbs :=
              Nat.mul_lt_mul_of_pos_right ha_hi (by positivity)
          _ = 2 * 2 ^ Nat.log2 b := by rw [hpow_succ, mul_assoc, ← pow_add, hadd]
      have hb1_eq : b1 = b := by simp [b1, hk]
      rw [hb1_eq]; rw [hpow_succ] at hb_hi; omega
    · have hge : Nat.log2 b ≤ Nat.log2 a := by omega
      have habs : k0.natAbs = Nat.log2 a - Nat.log2 b := by omega
      have hadd : Nat.log2 b + k0.natAbs = Nat.log2 a := by omega
      have hb1_lo : 2 ^ Nat.log2 a ≤ b1 := by
        simp only [b1, hk, ↓reduceIte]
        calc 2 ^ Nat.log2 a = 2 ^ Nat.log2 b * 2 ^ k0.natAbs := by rw [← pow_add, hadd]
          _ ≤ b * 2 ^ k0.natAbs := Nat.mul_le_mul_right _ hb_lo
      have hb1_hi : b1 < 2 * 2 ^ Nat.log2 a := by
        simp only [b1, hk, ↓reduceIte]
        calc b * 2 ^ k0.natAbs < 2 ^ (Nat.log2 b + 1) * 2 ^ k0.natAbs :=
              Nat.mul_lt_mul_of_pos_right hb_hi (by positivity)
          _ = 2 * 2 ^ Nat.log2 a := by rw [hpow_succ, mul_assoc, ← pow_add, hadd]
      have ha1_eq : a1 = a := by simp [a1, hk]
      have hb1_pos : 0 < b1 := by simp only [b1, hk, ↓reduceIte]; positivity
      rw [ha1_eq]; rw [hpow_succ] at ha_hi; omega
  have hrel := zpow_two_rel a b
  refine ⟨h1.2.2, ?_, ?_, ?_⟩
  · dsimp only [a2]; split_ifs <;> omega
  · dsimp only [a2]; split_ifs <;> omega
  · dsimp only [a2, k]
    split_ifs
    · have hrel' : (a : ℝ) / (b : ℝ) = (a1 : ℝ) / (b1 : ℝ) * (2 : ℝ) ^ k0 := hrel
      have h2 : (2 : ℝ) ^ (k0 - 1) = (2 : ℝ) ^ k0 / 2 := by
        rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
      rw [hrel', Nat.cast_mul, Nat.cast_ofNat, h2]
      ring
    · exact hrel

private lemma kterm_le_log (k : ℤ) :
    ((if 0 ≤ k then k * (LOG2_LO : ℤ) else k * (LOG2_HI : ℤ) : ℤ) : ℝ) / (UNIT : ℝ) ≤
      (k : ℝ) * Real.log 2 := by
  split_ifs with hk
  · have hkR : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    push_cast
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left LOG2_LO_le_log_two hkR
  · have hkR : (k : ℝ) ≤ 0 := by exact_mod_cast (not_le.mp hk).le
    push_cast
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonpos_left log_two_le_LOG2_HI hkR

theorem logLo_le_log {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (logLo a b : ℝ) / (UNIT : ℝ) ≤ Real.log ((a : ℝ) / (b : ℝ)) := by
  unfold logLo
  dsimp only
  have hrb := range_reduce_bounds ha hb
  rcases hrb with ⟨hb1_pos, hle, _, hrel⟩
  set k0 : ℤ := (Nat.log2 a : ℤ) - (Nat.log2 b : ℤ)
  set a1 : ℕ := if k0 < 0 then a * 2 ^ k0.natAbs else a
  set b1 : ℕ := if k0 < 0 then b else b * 2 ^ k0.natAbs
  set a2 : ℕ := if a1 < b1 then 2 * a1 else a1
  set k : ℤ := if a1 < b1 then k0 - 1 else k0
  have ha2_pos : 0 < a2 := lt_of_lt_of_le hb1_pos hle
  have hlog_split : Real.log ((a : ℝ) / (b : ℝ)) =
      Real.log ((a2 : ℝ) / (b1 : ℝ)) + (k : ℝ) * Real.log 2 := by
    rw [hrel, Real.log_mul (div_pos (Nat.cast_pos.mpr ha2_pos) (Nat.cast_pos.mpr hb1_pos)).ne'
        (zpow_ne_zero _ (by norm_num)), Real.log_zpow]
  rw [hlog_split, Int.cast_add, add_div]
  have hred : ((reducedLogLo a2 b1 : ℤ) : ℝ) / (UNIT : ℝ) ≤ Real.log ((a2 : ℝ) / (b1 : ℝ)) := by
    simpa only [Int.cast_natCast] using reducedLogLo_le_log hb1_pos hle
  exact add_le_add hred (kterm_le_log k)

private lemma sq_div_two_le_ceil (t : ℕ) :
    ((t : ℝ) / (UNIT : ℝ)) ^ 2 / 2 ≤
      (((t * t + 2 * UNIT - 1) / (2 * UNIT) : ℕ) : ℝ) / (UNIT : ℝ) := by
  have hU : (0 : ℝ) < (UNIT : ℝ) := by norm_num [UNIT]
  have h2U : 0 < 2 * UNIT := by norm_num [UNIT]
  have hnat : t * t ≤ ((t * t + 2 * UNIT - 1) / (2 * UNIT)) * (2 * UNIT) := by
    have hdiv := Nat.div_add_mod (t * t + 2 * UNIT - 1) (2 * UNIT)
    have hmod := Nat.mod_lt (t * t + 2 * UNIT - 1) h2U
    rw [Nat.mul_comm] at hdiv
    omega
  have hR : (t : ℝ) * (t : ℝ) ≤ (((t * t + 2 * UNIT - 1) / (2 * UNIT) : ℕ) : ℝ) * (2 * (UNIT : ℝ)) := by
    exact_mod_cast hnat
  have hL : ((t : ℝ) / (UNIT : ℝ)) ^ 2 / 2 = (t : ℝ) * (t : ℝ) / (2 * (UNIT : ℝ) * (UNIT : ℝ)) := by ring
  rw [hL, div_le_div_iff₀ (by positivity) hU]
  nlinarith

private lemma corr_le_cubic_quartic {t : ℕ} (ht : t ≤ UNIT) :
    (((t * t * t * (4 * UNIT - 3 * t) / (12 * UNIT * UNIT * UNIT) : ℕ) : ℝ)) / (UNIT : ℝ) ≤
      ((t : ℝ) / (UNIT : ℝ)) ^ 3 / 3 - ((t : ℝ) / (UNIT : ℝ)) ^ 4 / 4 := by
  have hU : (0 : ℝ) < (UNIT : ℝ) := by norm_num [UNIT]
  have h1 : (((t * t * t * (4 * UNIT - 3 * t) / (12 * UNIT * UNIT * UNIT) : ℕ) : ℝ)) ≤
      ((t * t * t * (4 * UNIT - 3 * t) : ℕ) : ℝ) / ((12 * UNIT * UNIT * UNIT : ℕ) : ℝ) :=
    Nat.cast_div_le
  have h2 := div_le_div_of_nonneg_right h1 hU.le
  have hsub : ((4 * UNIT - 3 * t : ℕ) : ℝ) = 4 * (UNIT : ℝ) - 3 * (t : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have heq : ((t * t * t * (4 * UNIT - 3 * t) : ℕ) : ℝ) / ((12 * UNIT * UNIT * UNIT : ℕ) : ℝ) / (UNIT : ℝ) =
      ((t : ℝ) / (UNIT : ℝ)) ^ 3 / 3 - ((t : ℝ) / (UNIT : ℝ)) ^ 4 / 4 := by
    simp only [Nat.cast_mul, hsub]; push_cast; field_simp [hU.ne']; ring
  linarith

private lemma quicklogLoWith_eq_mul (tab : Array ℕ) (a b : ℕ) :
    quicklogLoWith tab a b =
      (let k0 : ℤ := (Nat.log2 a : ℤ) - (Nat.log2 b : ℤ)
       let a1 : ℕ := if k0 < 0 then a * 2 ^ k0.natAbs else a
       let b1 : ℕ := if k0 < 0 then b else b * 2 ^ k0.natAbs
       let a2 : ℕ := if a1 < b1 then 2 * a1 else a1
       let k : ℤ := if a1 < b1 then k0 - 1 else k0
       let idx : ℕ := (a2 * 4096) / b1
       let v : ℕ := idx * b1
       let t : ℕ := ((a2 * 4096 - v) * UNIT) / v
       let t2 : ℕ := (t * t + 2 * UNIT - 1) / (2 * UNIT)
       let corr : ℕ := (t * t * t * (4 * UNIT - 3 * t)) / (12 * UNIT * UNIT * UNIT)
       let kterm : ℤ := if 0 ≤ k then k * (LOG2_LO : ℤ) else k * (LOG2_HI : ℤ)
       (arrayGetZero tab (idx - 4096) : ℤ) + kterm + (t : ℤ) - (t2 : ℤ) + (corr : ℤ)) := by
  unfold quicklogLoWith UNIT2 UNIT4 UNIT12_3
  have ha1 : (if Nat.log2 a < Nat.log2 b then a <<< (Nat.log2 b - Nat.log2 a) else a) =
      (if (Nat.log2 a : ℤ) - (Nat.log2 b : ℤ) < 0 then a * 2 ^ ((Nat.log2 a : ℤ) - (Nat.log2 b : ℤ)).natAbs else a) := by
    by_cases h : Nat.log2 a < Nat.log2 b
    · have hk : (Nat.log2 a : ℤ) - (Nat.log2 b : ℤ) < 0 := by omega
      have hna : ((Nat.log2 a : ℤ) - (Nat.log2 b : ℤ)).natAbs = Nat.log2 b - Nat.log2 a := by omega
      simp only [h, hk, ↓reduceIte, hna, Nat.shiftLeft_eq]
    · have hk : ¬((Nat.log2 a : ℤ) - (Nat.log2 b : ℤ) < 0) := by omega
      simp only [h, hk, ↓reduceIte]
  have hb1 : (if Nat.log2 a < Nat.log2 b then b else b <<< (Nat.log2 a - Nat.log2 b)) =
      (if (Nat.log2 a : ℤ) - (Nat.log2 b : ℤ) < 0 then b else b * 2 ^ ((Nat.log2 a : ℤ) - (Nat.log2 b : ℤ)).natAbs) := by
    by_cases h : Nat.log2 a < Nat.log2 b
    · have hk : (Nat.log2 a : ℤ) - (Nat.log2 b : ℤ) < 0 := by omega
      simp only [h, hk, ↓reduceIte]
    · have hk : ¬((Nat.log2 a : ℤ) - (Nat.log2 b : ℤ) < 0) := by omega
      have hna : ((Nat.log2 a : ℤ) - (Nat.log2 b : ℤ)).natAbs = Nat.log2 a - Nat.log2 b := by omega
      simp only [h, hk, ↓reduceIte, hna, Nat.shiftLeft_eq]
  have hsh1 : ∀ x : ℕ, x <<< 1 = 2 * x := fun x => by rw [Nat.shiftLeft_eq]; ring
  have hsh12 : ∀ x : ℕ, x <<< 12 = x * 4096 := fun x => by rw [Nat.shiftLeft_eq]
  dsimp only
  simp only [ha1, hb1, hsh1, hsh12]

theorem quicklogLoWith_le_log {tab : Array ℕ}
    (htab_spec : ∀ i < 4097, (arrayGetZero tab i : ℝ) / (UNIT : ℝ) ≤
      Real.log (((4096 + i : ℕ) : ℝ) / 4096))
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (quicklogLoWith tab a b : ℝ) / (UNIT : ℝ) ≤ Real.log ((a : ℝ) / (b : ℝ)) := by
  rw [quicklogLoWith_eq_mul]
  dsimp only
  have hrb := range_reduce_bounds ha hb
  rcases hrb with ⟨hb1_pos, hle, hlt2, hrel⟩
  set k0 : ℤ := (Nat.log2 a : ℤ) - (Nat.log2 b : ℤ)
  set a1 : ℕ := if k0 < 0 then a * 2 ^ k0.natAbs else a
  set b1 : ℕ := if k0 < 0 then b else b * 2 ^ k0.natAbs
  set a2 : ℕ := if a1 < b1 then 2 * a1 else a1
  set k : ℤ := if a1 < b1 then k0 - 1 else k0
  set idx : ℕ := (a2 * 4096) / b1
  set v : ℕ := idx * b1
  set t : ℕ := ((a2 * 4096 - v) * UNIT) / v
  have ha2_pos : 0 < a2 := lt_of_lt_of_le hb1_pos hle
  have hidx_lo : 4096 ≤ idx := by
    have : 4096 * b1 ≤ a2 * 4096 := by nlinarith
    exact (Nat.le_div_iff_mul_le hb1_pos).mpr this
  have hidx_hi : idx < 8192 := by
    have : a2 * 4096 < 8192 * b1 := by nlinarith
    exact (Nat.div_lt_iff_lt_mul hb1_pos).mpr this
  have hv_pos : 0 < v := by positivity
  have hv_le : v ≤ a2 * 4096 := Nat.div_mul_le_self (a2 * 4096) b1
  have hv_rem : a2 * 4096 - v < b1 := by
    have hdiv := Nat.div_add_mod (a2 * 4096) b1
    have hmod := Nat.mod_lt (a2 * 4096) hb1_pos
    have hv_eq : v = b1 * (a2 * 4096 / b1) := Nat.mul_comm idx b1
    omega
  have ht_le_U : t ≤ UNIT := by
    have hv_ge : b1 ≤ v := by
      have : 1 * b1 ≤ idx * b1 := Nat.mul_le_mul_right b1 (by omega)
      simpa using this
    have hnum_le : (a2 * 4096 - v) * UNIT ≤ v * UNIT :=
      Nat.mul_le_mul_right UNIT (by omega)
    exact (Nat.div_le_iff_le_mul_add_pred hv_pos).mpr (by omega)
  have htab := htab_spec (idx - 4096) (by omega)
  have hidx_eq : ((4096 + (idx - 4096) : ℕ) : ℝ) = (idx : ℝ) := by
    have : 4096 + (idx - 4096) = idx := by omega
    rw [this]
  rw [hidx_eq] at htab
  set t_true : ℝ := ((a2 * 4096 - v : ℕ) : ℝ) / (v : ℝ)
  have ht_true_nn : 0 ≤ t_true := by positivity
  have ht_le_true : (t : ℝ) / (UNIT : ℝ) ≤ t_true := by
    have h1 : (t : ℝ) ≤ (((a2 * 4096 - v) * UNIT : ℕ) : ℝ) / (v : ℝ) := Nat.cast_div_le
    have hU : (0 : ℝ) < (UNIT : ℝ) := by norm_num [UNIT]
    rw [div_le_iff₀ hU]
    calc (t : ℝ) ≤ (((a2 * 4096 - v) * UNIT : ℕ) : ℝ) / (v : ℝ) := h1
      _ = t_true * (UNIT : ℝ) := by simp only [t_true, Nat.cast_mul]; ring
  have h1t : 1 + t_true = ((a2 : ℝ) / (b1 : ℝ)) / ((idx : ℝ) / 4096) := by
    have hvR : (v : ℝ) = (idx : ℝ) * (b1 : ℝ) := by simp [v]
    have hvne : (v : ℝ) ≠ 0 := (Nat.cast_pos.mpr hv_pos).ne'
    have hidxne : (idx : ℝ) ≠ 0 := by positivity
    have hb1ne : (b1 : ℝ) ≠ 0 := (Nat.cast_pos.mpr hb1_pos).ne'
    simp only [t_true]
    rw [Nat.cast_sub hv_le, Nat.cast_mul, Nat.cast_ofNat, hvR]
    field_simp [hidxne, hb1ne]; ring
  have hlog_split : Real.log ((a : ℝ) / (b : ℝ)) =
      Real.log ((idx : ℝ) / 4096) + (k : ℝ) * Real.log 2 + Real.log (1 + t_true) := by
    have hpos1 : (0 : ℝ) < (a2 : ℝ) / (b1 : ℝ) := div_pos (Nat.cast_pos.mpr ha2_pos) (Nat.cast_pos.mpr hb1_pos)
    have hpos2 : (0 : ℝ) < (idx : ℝ) / 4096 := by positivity
    have hmul : (a2 : ℝ) / (b1 : ℝ) = ((idx : ℝ) / 4096) * (1 + t_true) := by
      rw [h1t]; field_simp [hpos2.ne']
    rw [hrel, Real.log_mul hpos1.ne' (zpow_ne_zero _ (by norm_num)), Real.log_zpow,
        hmul, Real.log_mul hpos2.ne' (by linarith)]
    ring
  have hlog_t : ((t : ℝ) / (UNIT : ℝ)) - ((t : ℝ) / (UNIT : ℝ)) ^ 2 / 2 +
      ((t : ℝ) / (UNIT : ℝ)) ^ 3 / 3 - ((t : ℝ) / (UNIT : ℝ)) ^ 4 / 4 ≤ Real.log (1 + t_true) := by
    have hpoly := log_one_add_ge_poly4 (by positivity : (0 : ℝ) ≤ (t : ℝ) / (UNIT : ℝ))
    have hmono := Real.log_le_log (by positivity : 0 < 1 + (t : ℝ) / (UNIT : ℝ))
      (show 1 + (t : ℝ) / (UNIT : ℝ) ≤ 1 + t_true by linarith)
    exact hpoly.trans hmono
  have hsq := sq_div_two_le_ceil t
  have hcorr := corr_le_cubic_quartic ht_le_U
  have hkterm := kterm_le_log k
  rw [hlog_split]
  simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast]
  have hdiv_split : ∀ x1 x2 x3 x4 x5 u : ℝ,
      (x1 + x2 + x3 - x4 + x5) / u = x1 / u + x2 / u + x3 / u - x4 / u + x5 / u := by
    intro _ _ _ _ _ _; ring
  rw [hdiv_split]
  linarith

theorem quicklogLo_le_log {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (quicklogLo a b : ℝ) / (UNIT : ℝ) ≤ Real.log ((a : ℝ) / (b : ℝ)) :=
  quicklogLoWith_le_log logTab4096_spec ha hb

/-! ### Binary Entropy, `binaryPenalty`, and `upperExp` Soundness -/

lemma hbLo_le_binEnt {x n : ℕ} (hn : 0 < n) (hx : x ≤ n) :
    ((hbLo x n : ℤ) : ℝ) / ((n * UNIT : ℕ) : ℝ) ≤ binEnt ((x : ℝ) / (n : ℝ)) := by
  unfold hbLo
  split_ifs with h
  · rcases h with rfl | rfl
    · simp [binEnt_zero]
    · have hxR : (x : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
      simp [div_self hxR, binEnt_one]
  · push Not at h
    have hx_pos : 0 < x := Nat.pos_of_ne_zero h.1
    have hnx_pos : 0 < n - x := by omega
    have h1 := logLo_le_log hn hx_pos
    have h2 := logLo_le_log hn hnx_pos
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hnx : ((n - x : ℕ) : ℝ) / (n : ℝ) = 1 - (x : ℝ) / (n : ℝ) := by
      rw [Nat.cast_sub hx, sub_div, div_self hnR.ne']
    have h1mx : (0 : ℝ) ≤ 1 - (x : ℝ) / (n : ℝ) := by rw [← hnx]; positivity
    have hlog1 : Real.log ((n : ℝ) / (x : ℝ)) = -Real.log ((x : ℝ) / (n : ℝ)) := by
      rw [← Real.log_inv, inv_div]
    have hlog2 : Real.log ((n : ℝ) / ((n - x : ℕ) : ℝ)) = -Real.log (1 - (x : ℝ) / (n : ℝ)) := by
      rw [← hnx, ← Real.log_inv, inv_div]
    rw [hlog1] at h1; rw [hlog2] at h2; rw [binEnt_eq]
    have hmul1 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (x : ℝ) / (n : ℝ))
    have hmul2 := mul_le_mul_of_nonneg_left h2 h1mx
    push_cast
    have hrew : ((x : ℝ) * (logLo n x : ℝ) + ((n - x : ℕ) : ℝ) * (logLo n (n - x) : ℝ)) /
        ((n : ℝ) * (UNIT : ℝ)) =
        ((x : ℝ) / (n : ℝ)) * ((logLo n x : ℝ) / (UNIT : ℝ)) +
        (1 - (x : ℝ) / (n : ℝ)) * ((logLo n (n - x) : ℝ) / (UNIT : ℝ)) := by
      rw [← hnx]; ring
    rw [hrew]; linarith

lemma binEnt_le_hbHi {x n : ℕ} (hn : 0 < n) (hx : x ≤ n) :
    binEnt ((x : ℝ) / (n : ℝ)) ≤ ((hbHi x n : ℤ) : ℝ) / ((n * UNIT : ℕ) : ℝ) := by
  unfold hbHi
  split_ifs with h
  · rcases h with rfl | rfl
    · simp [binEnt_zero]
    · have hxR : (x : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
      simp [div_self hxR, binEnt_one]
  · push Not at h
    have hx_pos : 0 < x := Nat.pos_of_ne_zero h.1
    have hnx_pos : 0 < n - x := by omega
    have h1 := logLo_le_log hx_pos hn
    have h2 := logLo_le_log hnx_pos hn
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hnx : ((n - x : ℕ) : ℝ) / (n : ℝ) = 1 - (x : ℝ) / (n : ℝ) := by
      rw [Nat.cast_sub hx, sub_div, div_self hnR.ne']
    have h1mx : (0 : ℝ) ≤ 1 - (x : ℝ) / (n : ℝ) := by rw [← hnx]; positivity
    rw [hnx] at h2; rw [binEnt_eq]
    have hmul1 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (x : ℝ) / (n : ℝ))
    have hmul2 := mul_le_mul_of_nonneg_left h2 h1mx
    push_cast
    have hrew : (-((x : ℝ) * (logLo x n : ℝ)) - ((n - x : ℕ) : ℝ) * (logLo (n - x) n : ℝ)) /
        ((n : ℝ) * (UNIT : ℝ)) =
        -((x : ℝ) / (n : ℝ)) * ((logLo x n : ℝ) / (UNIT : ℝ)) -
        (1 - (x : ℝ) / (n : ℝ)) * ((logLo (n - x) n : ℝ) / (UNIT : ℝ)) := by
      rw [← hnx]; ring
    rw [hrew]; linarith

/-- Soundness of `upperExp` verification: `0 < p` and `y ≤ quicklogLo p DEN` imply `exp(y / UNIT) ≤ p / DEN`. -/
lemma upperExp_sound {y : ℤ} {p : ℕ} (hp : 0 < p) (hchk : y ≤ quicklogLo p DEN) :
    Real.exp ((y : ℝ) / (UNIT : ℝ)) ≤ (p : ℝ) / (DEN : ℝ) := by
  have hU : (0 : ℝ) < (UNIT : ℝ) := by norm_num [UNIT]
  have hD : (0 : ℝ) < (DEN : ℝ) := by norm_num [DEN]
  have hql := quicklogLo_le_log hp (by norm_num [DEN] : 0 < DEN)
  have hy_le : (y : ℝ) / (UNIT : ℝ) ≤ (quicklogLo p DEN : ℝ) / (UNIT : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hchk) hU.le
  have hle_log : (y : ℝ) / (UNIT : ℝ) ≤ Real.log ((p : ℝ) / (DEN : ℝ)) := hy_le.trans hql
  calc Real.exp ((y : ℝ) / (UNIT : ℝ))
      ≤ Real.exp (Real.log ((p : ℝ) / (DEN : ℝ))) := Real.exp_le_exp.mpr hle_log
    _ = (p : ℝ) / (DEN : ℝ) := Real.exp_log (div_pos (Nat.cast_pos.mpr hp) hD)

/-- Soundness of `binaryPenalty` at both endpoints `i/d` and `(i+1)/d` relative to midpoint `(2i+1)/(2d)`. -/
lemma binaryPenalty_sound {i d : ℕ} (hd : 0 < d) (hi : i < d) :
    (d : ℝ) * klBin ((i : ℝ) / (d : ℝ)) (((2 * i + 1 : ℕ) : ℝ) / ((2 * d : ℕ) : ℝ)) ≤
      ((binaryPenalty i d).1 : ℝ) / (UNIT : ℝ) ∧
    (d : ℝ) * klBin (((i + 1 : ℕ) : ℝ) / (d : ℝ)) (((2 * i + 1 : ℕ) : ℝ) / ((2 * d : ℕ) : ℝ)) ≤
      ((binaryPenalty i d).2 : ℝ) / (UNIT : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  set a : ℕ := 2 * i + 1
  set b : ℕ := 2 * d - a
  have ha_pos : 0 < a := by omega
  have hb_pos : 0 < b := by omega
  have ha_le : a ≤ 2 * d := by omega
  set r : ℝ := (a : ℝ) / ((2 * d : ℕ) : ℝ)
  have h1mr : 1 - r = (b : ℝ) / ((2 * d : ℕ) : ℝ) := by
    simp only [r, b]
    rw [Nat.cast_sub ha_le, sub_div, div_self (by positivity : ((2 * d : ℕ) : ℝ) ≠ 0)]
  have hterm_gen : ∀ (j : ℕ), j ≤ d →
      (d : ℝ) * klBin ((j : ℝ) / (d : ℝ)) r ≤
        (((if j = 0 then (0 : ℤ) else -(j : ℤ) * logLo a (2 * j)) -
          (if j < d then ((d - j : ℕ) : ℤ) * logLo b (2 * (d - j)) else 0) : ℤ) : ℝ) / (UNIT : ℝ) := by
    intro j hj
    unfold klBin
    have h1 : (d : ℝ) * (if (j : ℝ) / (d : ℝ) = 0 then 0 else ((j : ℝ) / (d : ℝ)) * Real.log (((j : ℝ) / (d : ℝ)) / r)) ≤
        (((if j = 0 then (0 : ℤ) else -(j : ℤ) * logLo a (2 * j)) : ℤ) : ℝ) / (UNIT : ℝ) := by
      by_cases hj0 : j = 0
      · subst hj0; simp
      · have hj_pos : 0 < j := Nat.pos_of_ne_zero hj0
        have hjR : (j : ℝ) / (d : ℝ) ≠ 0 := (div_pos (Nat.cast_pos.mpr hj_pos) hdR).ne'
        simp only [hj0, hjR, ↓reduceIte, Int.cast_neg, Int.cast_mul, Int.cast_natCast]
        have hql := logLo_le_log ha_pos (by omega : 0 < 2 * j)
        have hrat : ((j : ℝ) / (d : ℝ)) / r = ((2 * j : ℕ) : ℝ) / (a : ℝ) := by
          simp only [r]; push_cast; field_simp [hdR.ne', (Nat.cast_pos.mpr ha_pos).ne']
        rw [hrat, show Real.log (((2 * j : ℕ) : ℝ) / (a : ℝ)) = -Real.log ((a : ℝ) / ((2 * j : ℕ) : ℝ)) from by
            rw [← Real.log_inv, inv_div]]
        have hmul := mul_le_mul_of_nonneg_left hql (Nat.cast_nonneg j)
        have hL : (d : ℝ) * ((j : ℝ) / (d : ℝ) * -Real.log ((a : ℝ) / ((2 * j : ℕ) : ℝ))) =
            -(j : ℝ) * Real.log ((a : ℝ) / ((2 * j : ℕ) : ℝ)) := by field_simp [hdR.ne']
        have hR : -(j : ℝ) * (logLo a (2 * j) : ℝ) / (UNIT : ℝ) =
            -(j : ℝ) * ((logLo a (2 * j) : ℝ) / (UNIT : ℝ)) := by ring
        rw [hL, hR]; linarith
    have h2 : (d : ℝ) * (if (j : ℝ) / (d : ℝ) = 1 then 0 else (1 - (j : ℝ) / (d : ℝ)) * Real.log ((1 - (j : ℝ) / (d : ℝ)) / (1 - r))) ≤
        -(((if j < d then ((d - j : ℕ) : ℤ) * logLo b (2 * (d - j)) else 0 : ℤ) : ℝ) / (UNIT : ℝ)) := by
      by_cases hjd : j < d
      · have hne1 : (j : ℝ) / (d : ℝ) ≠ 1 := by
          rw [ne_eq, div_eq_one_iff_eq hdR.ne']
          exact ne_of_lt (Nat.cast_lt.mpr hjd)
        have hdj_pos : 0 < d - j := by omega
        simp only [hjd, hne1, ↓reduceIte, Int.cast_mul, Int.cast_natCast]
        have h1mj : 1 - (j : ℝ) / (d : ℝ) = ((d - j : ℕ) : ℝ) / (d : ℝ) := by
          rw [Nat.cast_sub hj, sub_div, div_self hdR.ne']
        have hql := logLo_le_log hb_pos (by omega : 0 < 2 * (d - j))
        have hrat : (1 - (j : ℝ) / (d : ℝ)) / (1 - r) = ((2 * (d - j) : ℕ) : ℝ) / (b : ℝ) := by
          rw [h1mj, h1mr]; push_cast; field_simp [hdR.ne', (Nat.cast_pos.mpr hb_pos).ne']
        rw [hrat, show Real.log (((2 * (d - j) : ℕ) : ℝ) / (b : ℝ)) =
            -Real.log ((b : ℝ) / ((2 * (d - j) : ℕ) : ℝ)) from by rw [← Real.log_inv, inv_div]]
        have hmul := mul_le_mul_of_nonneg_left hql (Nat.cast_nonneg (d - j))
        have hL : (d : ℝ) * ((1 - (j : ℝ) / (d : ℝ)) * -Real.log ((b : ℝ) / ((2 * (d - j) : ℕ) : ℝ))) =
            -((d - j : ℕ) : ℝ) * Real.log ((b : ℝ) / ((2 * (d - j) : ℕ) : ℝ)) := by
          rw [h1mj]; field_simp [hdR.ne']
        have hR : -(((d - j : ℕ) : ℝ) * (logLo b (2 * (d - j)) : ℝ) / (UNIT : ℝ)) =
            -((d - j : ℕ) : ℝ) * ((logLo b (2 * (d - j)) : ℝ) / (UNIT : ℝ)) := by ring
        rw [hL, hR]; linarith
      · have heq : j = d := by omega
        subst heq
        simp [div_self hdR.ne']
    calc (d : ℝ) * ((if (j : ℝ) / (d : ℝ) = 0 then 0 else (j : ℝ) / (d : ℝ) * Real.log ((j : ℝ) / (d : ℝ) / r)) +
            (if (j : ℝ) / (d : ℝ) = 1 then 0 else (1 - (j : ℝ) / (d : ℝ)) * Real.log ((1 - (j : ℝ) / (d : ℝ)) / (1 - r))))
        = (d : ℝ) * (if (j : ℝ) / (d : ℝ) = 0 then 0 else (j : ℝ) / (d : ℝ) * Real.log ((j : ℝ) / (d : ℝ) / r)) +
          (d : ℝ) * (if (j : ℝ) / (d : ℝ) = 1 then 0 else (1 - (j : ℝ) / (d : ℝ)) * Real.log ((1 - (j : ℝ) / (d : ℝ)) / (1 - r))) :=
          mul_add _ _ _
      _ ≤ (((if j = 0 then (0 : ℤ) else -(j : ℤ) * logLo a (2 * j)) : ℤ) : ℝ) / (UNIT : ℝ) +
          -(((if j < d then ((d - j : ℕ) : ℤ) * logLo b (2 * (d - j)) else 0 : ℤ) : ℝ) / (UNIT : ℝ)) :=
          add_le_add h1 h2
      _ = (((if j = 0 then (0 : ℤ) else -(j : ℤ) * logLo a (2 * j)) -
            (if j < d then ((d - j : ℕ) : ℤ) * logLo b (2 * (d - j)) else 0) : ℤ) : ℝ) / (UNIT : ℝ) := by
          rw [Int.cast_sub, sub_div]; ring
  constructor
  · simpa only [binaryPenalty, a, b, r] using hterm_gen i hi.le
  · have hstep := hterm_gen (i + 1) hi
    have hne : i + 1 ≠ 0 := Nat.succ_ne_zero i
    simpa only [binaryPenalty, a, b, r, hne, ↓reduceIte, neg_mul] using hstep

/-- Soundness of fast 4096-table `binaryPenaltyFast logTab4096 i d` at both endpoints. -/
lemma binaryPenaltyFast_sound {i d : ℕ} (hd : 0 < d) (hi : i < d) :
    (d : ℝ) * klBin ((i : ℝ) / (d : ℝ)) (((2 * i + 1 : ℕ) : ℝ) / ((2 * d : ℕ) : ℝ)) ≤
      ((binaryPenaltyFast logTab4096 i d).1 : ℝ) / (UNIT : ℝ) ∧
    (d : ℝ) * klBin (((i + 1 : ℕ) : ℝ) / (d : ℝ)) (((2 * i + 1 : ℕ) : ℝ) / ((2 * d : ℕ) : ℝ)) ≤
      ((binaryPenaltyFast logTab4096 i d).2 : ℝ) / (UNIT : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  set a : ℕ := 2 * i + 1
  set b : ℕ := 2 * d - a
  have ha_pos : 0 < a := by omega
  have hb_pos : 0 < b := by omega
  have ha_le : a ≤ 2 * d := by omega
  set r : ℝ := (a : ℝ) / ((2 * d : ℕ) : ℝ)
  have h1mr : 1 - r = (b : ℝ) / ((2 * d : ℕ) : ℝ) := by
    simp only [r, b]
    rw [Nat.cast_sub ha_le, sub_div, div_self (by positivity : ((2 * d : ℕ) : ℝ) ≠ 0)]
  have hterm_gen : ∀ (j : ℕ), j ≤ d →
      (d : ℝ) * klBin ((j : ℝ) / (d : ℝ)) r ≤
        (((if j = 0 then (0 : ℤ) else -(j : ℤ) * quicklogLoWith logTab4096 a (2 * j)) -
          (if j < d then ((d - j : ℕ) : ℤ) * quicklogLoWith logTab4096 b (2 * (d - j)) else 0) : ℤ) : ℝ) / (UNIT : ℝ) := by
    intro j hj
    unfold klBin
    have h1 : (d : ℝ) * (if (j : ℝ) / (d : ℝ) = 0 then 0 else ((j : ℝ) / (d : ℝ)) * Real.log (((j : ℝ) / (d : ℝ)) / r)) ≤
        (((if j = 0 then (0 : ℤ) else -(j : ℤ) * quicklogLoWith logTab4096 a (2 * j)) : ℤ) : ℝ) / (UNIT : ℝ) := by
      by_cases hj0 : j = 0
      · subst hj0; simp
      · have hj_pos : 0 < j := Nat.pos_of_ne_zero hj0
        have hjR : (j : ℝ) / (d : ℝ) ≠ 0 := (div_pos (Nat.cast_pos.mpr hj_pos) hdR).ne'
        simp only [hj0, hjR, ↓reduceIte, Int.cast_neg, Int.cast_mul, Int.cast_natCast]
        have hql := quicklogLo_le_log ha_pos (by omega : 0 < 2 * j)
        have hrat : ((j : ℝ) / (d : ℝ)) / r = ((2 * j : ℕ) : ℝ) / (a : ℝ) := by
          simp only [r]; push_cast; field_simp [hdR.ne', (Nat.cast_pos.mpr ha_pos).ne']
        rw [hrat, show Real.log (((2 * j : ℕ) : ℝ) / (a : ℝ)) = -Real.log ((a : ℝ) / ((2 * j : ℕ) : ℝ)) from by
            rw [← Real.log_inv, inv_div]]
        have hmul := mul_le_mul_of_nonneg_left hql (Nat.cast_nonneg j)
        have hL : (d : ℝ) * ((j : ℝ) / (d : ℝ) * -Real.log ((a : ℝ) / ((2 * j : ℕ) : ℝ))) =
            -(j : ℝ) * Real.log ((a : ℝ) / ((2 * j : ℕ) : ℝ)) := by field_simp [hdR.ne']
        have hR : -(j : ℝ) * (quicklogLoWith logTab4096 a (2 * j) : ℝ) / (UNIT : ℝ) =
            -(j : ℝ) * ((quicklogLoWith logTab4096 a (2 * j) : ℝ) / (UNIT : ℝ)) := by ring
        dsimp only [quicklogLo] at hmul
        rw [hL, hR]; linarith
    have h2 : (d : ℝ) * (if (j : ℝ) / (d : ℝ) = 1 then 0 else (1 - (j : ℝ) / (d : ℝ)) * Real.log ((1 - (j : ℝ) / (d : ℝ)) / (1 - r))) ≤
        -(((if j < d then ((d - j : ℕ) : ℤ) * quicklogLoWith logTab4096 b (2 * (d - j)) else 0 : ℤ) : ℝ) / (UNIT : ℝ)) := by
      by_cases hjd : j < d
      · have hne1 : (j : ℝ) / (d : ℝ) ≠ 1 := by
          rw [ne_eq, div_eq_one_iff_eq hdR.ne']
          exact ne_of_lt (Nat.cast_lt.mpr hjd)
        have hdj_pos : 0 < d - j := by omega
        simp only [hjd, hne1, ↓reduceIte, Int.cast_mul, Int.cast_natCast]
        have h1mj : 1 - (j : ℝ) / (d : ℝ) = ((d - j : ℕ) : ℝ) / (d : ℝ) := by
          rw [Nat.cast_sub hj, sub_div, div_self hdR.ne']
        have hql := quicklogLo_le_log hb_pos (by omega : 0 < 2 * (d - j))
        have hrat : (1 - (j : ℝ) / (d : ℝ)) / (1 - r) = ((2 * (d - j) : ℕ) : ℝ) / (b : ℝ) := by
          rw [h1mj, h1mr]; push_cast; field_simp [hdR.ne', (Nat.cast_pos.mpr hb_pos).ne']
        rw [hrat, show Real.log (((2 * (d - j) : ℕ) : ℝ) / (b : ℝ)) =
            -Real.log ((b : ℝ) / ((2 * (d - j) : ℕ) : ℝ)) from by rw [← Real.log_inv, inv_div]]
        have hmul := mul_le_mul_of_nonneg_left hql (Nat.cast_nonneg (d - j))
        have hL : (d : ℝ) * ((1 - (j : ℝ) / (d : ℝ)) * -Real.log ((b : ℝ) / ((2 * (d - j) : ℕ) : ℝ))) =
            -((d - j : ℕ) : ℝ) * Real.log ((b : ℝ) / ((2 * (d - j) : ℕ) : ℝ)) := by
          rw [h1mj]; field_simp [hdR.ne']
        have hR : -(((d - j : ℕ) : ℝ) * (quicklogLoWith logTab4096 b (2 * (d - j)) : ℝ) / (UNIT : ℝ)) =
            -((d - j : ℕ) : ℝ) * ((quicklogLoWith logTab4096 b (2 * (d - j)) : ℝ) / (UNIT : ℝ)) := by ring
        dsimp only [quicklogLo] at hmul
        rw [hL, hR]; linarith
      · have heq : j = d := by omega
        subst heq
        simp [div_self hdR.ne']
    calc (d : ℝ) * ((if (j : ℝ) / (d : ℝ) = 0 then 0 else (j : ℝ) / (d : ℝ) * Real.log ((j : ℝ) / (d : ℝ) / r)) +
            (if (j : ℝ) / (d : ℝ) = 1 then 0 else (1 - (j : ℝ) / (d : ℝ)) * Real.log ((1 - (j : ℝ) / (d : ℝ)) / (1 - r))))
        = (d : ℝ) * (if (j : ℝ) / (d : ℝ) = 0 then 0 else (j : ℝ) / (d : ℝ) * Real.log ((j : ℝ) / (d : ℝ) / r)) +
          (d : ℝ) * (if (j : ℝ) / (d : ℝ) = 1 then 0 else (1 - (j : ℝ) / (d : ℝ)) * Real.log ((1 - (j : ℝ) / (d : ℝ)) / (1 - r))) :=
          mul_add _ _ _
      _ ≤ (((if j = 0 then (0 : ℤ) else -(j : ℤ) * quicklogLoWith logTab4096 a (2 * j)) : ℤ) : ℝ) / (UNIT : ℝ) +
          -(((if j < d then ((d - j : ℕ) : ℤ) * quicklogLoWith logTab4096 b (2 * (d - j)) else 0 : ℤ) : ℝ) / (UNIT : ℝ)) :=
          add_le_add h1 h2
      _ = (((if j = 0 then (0 : ℤ) else -(j : ℤ) * quicklogLoWith logTab4096 a (2 * j)) -
            (if j < d then ((d - j : ℕ) : ℤ) * quicklogLoWith logTab4096 b (2 * (d - j)) else 0) : ℤ) : ℝ) / (UNIT : ℝ) := by
          rw [Int.cast_sub, sub_div]; ring
  constructor
  · simpa only [binaryPenaltyFast, a, b, r] using hterm_gen i hi.le
  · have hstep := hterm_gen (i + 1) hi
    have hne : i + 1 ≠ 0 := Nat.succ_ne_zero i
    simpa only [binaryPenaltyFast, a, b, r, hne, ↓reduceIte, neg_mul] using hstep

end C6V4
