/-
Copyright (c) 2026 Jing Qian. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import C6V4.TwoStage
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Low-Entropy Site Bound (`C6V4.LowEntropy`)

Proves Section 3 of `PROOF.md`: whenever `m_i ≥ s_v4 = 599989/10^6` and `e_i ≤ 10^-10`,
`S_site_v4 μ i ≥ delta_v4 * e_site μ i`, plus `binEnt_s_v4_le : binEnt s_v4 ≤ 674/1000`.
All proofs are 100% pure kernel.
-/

@[expose] public section

open scoped BigOperators

namespace C6V4

lemma hasDerivAt_binEnt {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt binEnt (Real.log (1 - x) - Real.log x) x := by
  have h1mx : 0 < 1 - x := by linarith
  have h1 : HasDerivAt Real.negMulLog (-(Real.log x + 1)) x := by
    have hl := ((hasDerivAt_id' x).fun_mul (Real.hasDerivAt_log hx0.ne')).fun_neg
    have hval : -(1 * Real.log x + x * x⁻¹) = -(Real.log x + 1) := by field_simp [hx0.ne']
    rw [hval] at hl
    have hfun : (fun t : ℝ => -(t * Real.log t)) = Real.negMulLog := by funext t; simp [Real.negMulLog]
    rwa [hfun] at hl
  have h2 : HasDerivAt (fun t => Real.negMulLog (1 - t)) (Real.log (1 - x) + 1) x := by
    have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)
    have hl := (hsub.fun_mul (hsub.log h1mx.ne')).fun_neg
    have hval : -((-1) * Real.log (1 - x) + (1 - x) * (-1 / (1 - x))) = Real.log (1 - x) + 1 := by
      field_simp [h1mx.ne']; ring
    rw [hval] at hl
    have hfun : (fun t : ℝ => -((1 - t) * Real.log (1 - t))) = fun t => Real.negMulLog (1 - t) := by
      funext t; simp [Real.negMulLog]; ring
    rwa [hfun] at hl
  have hsum := h1.fun_add h2
  have hval : -(Real.log x + 1) + (Real.log (1 - x) + 1) = Real.log (1 - x) - Real.log x := by ring
  rwa [hval] at hsum

lemma binEnt_strictAntiOn_half : StrictAntiOn binEnt (Set.Icc (1 / 2 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc (1 / 2 : ℝ) 1)
  · exact (Real.continuous_negMulLog.add
      (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))).continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_binEnt (by linarith [hx.1]) hx.2).deriv]
    have hlt : 1 - x < x := by linarith [hx.1]
    have h1mx : 0 < 1 - x := by linarith [hx.2]
    linarith [Real.log_lt_log h1mx hlt]

lemma binEnt_antitoneOn_half : AntitoneOn binEnt (Set.Icc (1 / 2 : ℝ) 1) :=
  binEnt_strictAntiOn_half.antitoneOn

private lemma hbHi_s_v4_check :
    hbHi 599989 1000000 * 1000 ≤ 674 * ((1000000 * UNIT : ℕ) : ℤ) := by decide

lemma binEnt_s_v4_le : binEnt s_v4 ≤ (674 : ℝ) / 1000 := by
  have h1 := binEnt_le_hbHi (x := 599989) (n := 1000000) (by decide) (by decide)
  have h2 : (hbHi 599989 1000000 : ℝ) * 1000 ≤ 674 * ((1000000 * UNIT : ℕ) : ℝ) := by
    exact_mod_cast hbHi_s_v4_check
  have hden : (0 : ℝ) < ((1000000 * UNIT : ℕ) : ℝ) := by norm_num [UNIT]
  have h3 : (hbHi 599989 1000000 : ℝ) / ((1000000 * UNIT : ℕ) : ℝ) ≤ (674 : ℝ) / 1000 := by
    rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 1000)]
    linarith
  exact le_trans (by simpa [s_v4] using h1) h3

/-! ### Supporting-Line Inequality on `A(x) = binEnt x / x` -/

noncomputable def entRatio (x : ℝ) : ℝ := binEnt x / x

lemma entRatio_one : entRatio 1 = 0 := by simp [entRatio, binEnt_one]

lemma entRatio_continuousOn : ContinuousOn entRatio (Set.Ioc (0 : ℝ) 1) := by
  refine ContinuousOn.div ?_ continuousOn_id (fun x hx => hx.1.ne')
  exact (Real.continuous_negMulLog.add
    (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))).continuousOn

lemma hasDerivAt_entRatio {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt entRatio (Real.log (1 - x) / x ^ 2) x := by
  have hdiv := (hasDerivAt_binEnt hx0 hx1).div (hasDerivAt_id' x) hx0.ne'
  have hval : ((Real.log (1 - x) - Real.log x) * x - binEnt x * 1) / x ^ 2 =
      Real.log (1 - x) / x ^ 2 := by
    rw [binEnt_eq]; field_simp [hx0.ne']; ring
  rwa [hval] at hdiv

lemma entRatio_strictAntiOn : StrictAntiOn entRatio (Set.Ioc (0 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc 0 1) entRatio_continuousOn
  intro x hx
  rw [interior_Ioc] at hx
  rw [(hasDerivAt_entRatio hx.1 hx.2).deriv]
  have hlog : Real.log (1 - x) < 0 := Real.log_neg (by linarith [hx.2]) (by linarith [hx.1])
  exact div_neg_of_neg_of_pos hlog (sq_pos_of_pos hx.1)

lemma exists_entRatio_eq {r : ℝ} (hr : 0 < r) : ∃ q ∈ Set.Ioo (0 : ℝ) 1, entRatio q = r := by
  set a : ℝ := Real.exp (-(r + 1)) / 2
  have ha0 : 0 < a := by positivity
  have ha1 : a < 1 := by
    have hexp : Real.exp (-(r + 1)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    simp only [a]; linarith
  have hAa : r < entRatio a := by
    have h1ma : 0 ≤ Real.negMulLog (1 - a) := Real.negMulLog_nonneg (by linarith) (by linarith)
    have hge : -Real.log a ≤ entRatio a := by
      unfold entRatio binEnt
      rw [Real.negMulLog, add_div]
      have h1 : -a * Real.log a / a = -Real.log a := by field_simp [ha0.ne']
      have h2 : 0 ≤ Real.negMulLog (1 - a) / a := div_nonneg h1ma ha0.le
      linarith
    have hloga : Real.log a = -(r + 1) - Real.log 2 := by
      simp only [a, Real.log_div (Real.exp_pos _).ne' (by norm_num : (2 : ℝ) ≠ 0), Real.log_exp]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  have hcont : ContinuousOn entRatio (Set.Icc a 1) :=
    entRatio_continuousOn.mono fun x hx => ⟨lt_of_lt_of_le ha0 hx.1, hx.2⟩
  have hmem : r ∈ Set.Icc (entRatio 1) (entRatio a) := by
    rw [entRatio_one]; exact ⟨hr.le, hAa.le⟩
  rcases intermediate_value_Icc' ha1.le hcont hmem with ⟨q, hq_mem, hq_eq⟩
  refine ⟨q, ⟨lt_of_lt_of_le ha0 hq_mem.1, ?_⟩, hq_eq⟩
  by_contra hge
  have hq1 : q = 1 := le_antisymm hq_mem.2 (le_of_not_gt hge)
  rw [hq1, entRatio_one] at hq_eq; linarith

private lemma phi_superlinear {y x : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1)
    (_hx0 : 0 < x) (hx1 : x < 1) :
    (1 - y * x) * Real.log (1 - y * x) ≤ y * ((1 - x) * Real.log (1 - x)) := by
  have h := Real.concaveOn_negMulLog.2 (Set.mem_Ici.mpr zero_le_one)
    (Set.mem_Ici.mpr (by linarith : 0 ≤ 1 - x)) (by linarith : 0 ≤ 1 - y) hy0.le (by ring)
  simp only [smul_eq_mul, Real.negMulLog_one, mul_zero, zero_add] at h
  have hrew : (1 - y) * 1 + y * (1 - x) = 1 - y * x := by ring
  rw [hrew, Real.negMulLog, Real.negMulLog] at h; linarith

private lemma ratio_antitoneOn {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    AntitoneOn (fun x => Real.log (1 - y * x) / (y * Real.log (1 - x))) (Set.Ioo (0 : ℝ) 1) := by
  have hd : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun t => Real.log (1 - y * t) / (y * Real.log (1 - t)))
        (((1 - y * x) * Real.log (1 - y * x) - y * ((1 - x) * Real.log (1 - x))) /
          (y * (1 - y * x) * (1 - x) * (Real.log (1 - x)) ^ 2)) x := by
    intro x hx
    have h1mx : 0 < 1 - x := by linarith [hx.2]
    have h1myx : 0 < 1 - y * x := by nlinarith [hx.1, hx.2]
    have hlogx : Real.log (1 - x) < 0 := Real.log_neg h1mx (by linarith [hx.1])
    have hden_ne : y * Real.log (1 - x) ≠ 0 := mul_ne_zero hy0.ne' hlogx.ne
    have hu : HasDerivAt (fun t => Real.log (1 - y * t)) (-y / (1 - y * x)) x := by
      have hin : HasDerivAt (fun t : ℝ => 1 - y * t) (-y) x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_id' x).const_mul y)
      simpa using hin.log h1myx.ne'
    have hv : HasDerivAt (fun t => y * Real.log (1 - t)) (-y / (1 - x)) x := by
      have hin : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)
      have hl := (hin.log h1mx.ne').const_mul y
      have hval : y * (-1 / (1 - x)) = -y / (1 - x) := by ring
      rwa [hval] at hl
    have hdiv := hu.div hv hden_ne
    have hval : ((-y / (1 - y * x)) * (y * Real.log (1 - x)) -
        Real.log (1 - y * x) * (-y / (1 - x))) / (y * Real.log (1 - x)) ^ 2 =
        ((1 - y * x) * Real.log (1 - y * x) - y * ((1 - x) * Real.log (1 - x))) /
          (y * (1 - y * x) * (1 - x) * (Real.log (1 - x)) ^ 2) := by
      field_simp [hy0.ne', h1mx.ne', h1myx.ne', hlogx.ne]; ring
    rwa [hval] at hdiv
  apply antitoneOn_of_deriv_nonpos (convex_Ioo 0 1)
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · intro x hx; exact (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := interior_subset hx
    rw [(hd x hx').deriv]
    have hnum : (1 - y * x) * Real.log (1 - y * x) - y * ((1 - x) * Real.log (1 - x)) ≤ 0 := by
      linarith [phi_superlinear hy0 hy1 hx'.1 hx'.2]
    have h1mx : 0 < 1 - x := by linarith [hx'.2]
    have h1myx : 0 < 1 - y * x := by nlinarith [hx'.1, hx'.2]
    have hlogx : Real.log (1 - x) < 0 := Real.log_neg h1mx (by linarith [hx'.1])
    have hlog_sq : 0 < (Real.log (1 - x)) ^ 2 := sq_pos_of_ne_zero hlogx.ne
    have hden : 0 < y * (1 - y * x) * (1 - x) * (Real.log (1 - x)) ^ 2 := by positivity
    exact div_nonpos_of_nonpos_of_nonneg hnum hden.le

lemma entRatio_supporting_line {y q x : ℝ}
    (hy0 : 0 < y) (hy1 : y ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    let c := Real.log (1 - y * q) / (y * Real.log (1 - q))
    entRatio (y * q) + c * (entRatio x - entRatio q) ≤ entRatio (y * x) := by
  intro c
  let g : ℝ → ℝ := fun t => entRatio (y * t) - entRatio (y * q) - c * (entRatio t - entRatio q)
  have hg_cont : ContinuousOn g (Set.Ioc (0 : ℝ) 1) := by
    have h1 : ContinuousOn (fun t => entRatio (y * t)) (Set.Ioc (0 : ℝ) 1) :=
      entRatio_continuousOn.comp (continuousOn_const.mul continuousOn_id)
        fun t ht => ⟨mul_pos hy0 ht.1, by nlinarith [ht.1, ht.2]⟩
    exact (h1.sub continuousOn_const).sub
      (continuousOn_const.mul (entRatio_continuousOn.sub continuousOn_const))
  have hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt g ((Real.log (1 - t) / t ^ 2) *
        (Real.log (1 - y * t) / (y * Real.log (1 - t)) - c)) t := by
    intro t ht
    have hyt0 : 0 < y * t := mul_pos hy0 ht.1
    have hyt1 : y * t < 1 := by nlinarith [ht.1, ht.2]
    have hd1 : HasDerivAt (fun u => entRatio (y * u))
        ((Real.log (1 - y * t) / (y * t) ^ 2) * y) t := by
      have hlin : HasDerivAt (fun u : ℝ => y * u) y t := by
        simpa using (hasDerivAt_id' t).const_mul y
      exact (hasDerivAt_entRatio hyt0 hyt1).comp t hlin
    have hd2 : HasDerivAt (fun u => entRatio u - entRatio q) (Real.log (1 - t) / t ^ 2) t := by
      simpa using (hasDerivAt_entRatio ht.1 ht.2).sub_const (entRatio q)
    have hdiff := (hd1.sub_const (entRatio (y * q))).fun_sub (hd2.const_mul c)
    have hlogt : Real.log (1 - t) < 0 := Real.log_neg (by linarith [ht.2]) (by linarith [ht.1])
    have hval : (Real.log (1 - y * t) / (y * t) ^ 2) * y - c * (Real.log (1 - t) / t ^ 2) =
        (Real.log (1 - t) / t ^ 2) * (Real.log (1 - y * t) / (y * Real.log (1 - t)) - c) := by
      field_simp [hy0.ne', ht.1.ne', hlogt.ne]
    rwa [hval] at hdiff
  have hgq : g q = 0 := by simp [g]
  have hanti := ratio_antitoneOn hy0 hy1
  by_cases hxq : x ≤ q
  · have hdec : AntitoneOn g (Set.Ioc 0 q) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 q)
      · exact hg_cont.mono fun t ht => ⟨ht.1, ht.2.trans hq1.le⟩
      · intro t ht; rw [interior_Ioc] at ht
        exact (hg_deriv t ⟨ht.1, ht.2.trans hq1⟩).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Ioc] at ht
        have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hq1⟩
        rw [(hg_deriv t ht').deriv]
        have hlogt : Real.log (1 - t) < 0 := Real.log_neg (by linarith [ht'.2]) (by linarith [ht'.1])
        have hfac1 : Real.log (1 - t) / t ^ 2 ≤ 0 :=
          (div_neg_of_neg_of_pos hlogt (sq_pos_of_pos ht'.1)).le
        have hfac2 : 0 ≤ Real.log (1 - y * t) / (y * Real.log (1 - t)) - c := by
          have := hanti ht' ⟨hq0, hq1⟩ ht.2.le; linarith
        exact mul_nonpos_of_nonpos_of_nonneg hfac1 hfac2
    have hle := hdec ⟨hx0, hxq⟩ ⟨hq0, le_rfl⟩ hxq
    rw [hgq] at hle; dsimp only [g] at hle; linarith
  · have hqx : q ≤ x := le_of_not_ge hxq
    have hinc : MonotoneOn g (Set.Icc q 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc q 1)
      · exact hg_cont.mono fun t ht => ⟨lt_of_lt_of_le hq0 ht.1, ht.2⟩
      · intro t ht; rw [interior_Icc] at ht
        exact (hg_deriv t ⟨hq0.trans ht.1, ht.2⟩).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Icc] at ht
        have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨hq0.trans ht.1, ht.2⟩
        rw [(hg_deriv t ht').deriv]
        have hlogt : Real.log (1 - t) < 0 := Real.log_neg (by linarith [ht'.2]) (by linarith [ht'.1])
        have hfac1 : Real.log (1 - t) / t ^ 2 ≤ 0 :=
          (div_neg_of_neg_of_pos hlogt (sq_pos_of_pos ht'.1)).le
        have hfac2 : Real.log (1 - y * t) / (y * Real.log (1 - t)) - c ≤ 0 := by
          have := hanti ⟨hq0, hq1⟩ ht' ht.1.le; linarith
        exact mul_nonneg_of_nonpos_of_nonpos hfac1 hfac2
    have hle := hinc ⟨le_rfl, hq1.le⟩ ⟨hqx, hx1⟩ hqx
    rw [hgq] at hle; dsimp only [g] at hle; linarith

lemma uR_prod_ge_sq_entRatio {n : ℕ} (μ : FinDist (Word n)) (i : Fin n)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hm_pos : 0 < (μ.map (fun x => x i)).p false)
    (hAq : entRatio q = e_site μ i / (μ.map (fun x => x i)).p false) :
    ((μ.map (fun x => x i)).p false) ^ 2 * entRatio (q ^ 2) ≤ uR_site (μ.prod μ) i := by
  set m := (μ.map (fun x => x i)).p false
  set π := pastDist μ i
  set Q := omitForecast μ i
  have hm_eq : ∑ p : Word n, π.p p * Q p = m := mean_omitForecast μ i
  have he_eq : ∑ p : Word n, π.p p * binEnt (Q p) = e_site μ i := (e_site_eq_sum_binEnt μ i).symm
  have hstep1 : ∀ y : ℝ, 0 < y → y ≤ 1 →
      m * (y * entRatio (y * q)) ≤ ∑ p : Word n, π.p p * binEnt (y * Q p) := by
    intro y hy0 hy1
    set c := Real.log (1 - y * q) / (y * Real.log (1 - q))
    have hterm : ∀ p : Word n,
        y * (π.p p * Q p * entRatio (y * q) + c * (π.p p * binEnt (Q p) - π.p p * Q p * entRatio q)) ≤
        π.p p * binEnt (y * Q p) := by
      intro p
      by_cases hQ0 : Q p = 0
      · simp [hQ0, binEnt_zero]
      · have hQp_pos : 0 < Q p := lt_of_le_of_ne (omitForecast_nonneg μ i p) (Ne.symm hQ0)
        have hQp_le : Q p ≤ 1 := omitForecast_le_one μ i p
        have hsupp := entRatio_supporting_line hy0 hy1 hq0 hq1 hQp_pos hQp_le
        have hmul := mul_le_mul_of_nonneg_left hsupp (mul_nonneg (π.nonneg p) (mul_nonneg hy0.le hQp_pos.le))
        have hL : π.p p * (y * Q p) * entRatio (y * Q p) = π.p p * binEnt (y * Q p) := by
          unfold entRatio; field_simp [(mul_pos hy0 hQp_pos).ne']
        have hR : π.p p * (y * Q p) * (entRatio (y * q) + c * (entRatio (Q p) - entRatio q)) =
            y * (π.p p * Q p * entRatio (y * q) + c * (π.p p * binEnt (Q p) - π.p p * Q p * entRatio q)) := by
          unfold entRatio; field_simp [hQp_pos.ne']
        linarith
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun p _ => hterm p
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, hm_eq,
        ← Finset.mul_sum, Finset.sum_sub_distrib, he_eq, ← Finset.sum_mul, hm_eq] at hsum
    have hcancel : e_site μ i - m * entRatio q = 0 := by
      rw [hAq]; field_simp [hm_pos.ne']; ring
    rw [hcancel, mul_zero, add_zero] at hsum; linarith
  rw [uR_site_prod_eq_sum_binEnt]
  have h1 : ∑ p₁ : Word n, π.p p₁ * (m * (Q p₁ * entRatio (Q p₁ * q))) ≤
      ∑ p₁ : Word n, ∑ p₂ : Word n, π.p p₁ * π.p p₂ * binEnt (Q p₁ * Q p₂) := by
    refine Finset.sum_le_sum fun p₁ _ => ?_
    have hrew : ∑ p₂ : Word n, π.p p₁ * π.p p₂ * binEnt (Q p₁ * Q p₂) =
        π.p p₁ * ∑ p₂ : Word n, π.p p₂ * binEnt (Q p₁ * Q p₂) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p₂ _ => by ring
    rw [hrew]
    by_cases hQ1 : Q p₁ = 0
    · simp [hQ1, binEnt_zero]
    · have hQ1_pos : 0 < Q p₁ := lt_of_le_of_ne (omitForecast_nonneg μ i p₁) (Ne.symm hQ1)
      exact mul_le_mul_of_nonneg_left (hstep1 (Q p₁) hQ1_pos (omitForecast_le_one μ i p₁)) (π.nonneg p₁)
  have h2_exact : m ^ 2 * entRatio (q ^ 2) ≤
      ∑ p₁ : Word n, π.p p₁ * (m * (Q p₁ * entRatio (Q p₁ * q))) := by
    have hs := hstep1 q hq0 hq1.le
    have hmul := mul_le_mul_of_nonneg_left hs (div_nonneg hm_pos.le hq0.le)
    have hL : (m / q) * (m * (q * entRatio (q * q))) = m ^ 2 * entRatio (q ^ 2) := by
      rw [sq, sq]; field_simp [hq0.ne']
    have hR : (m / q) * ∑ p₁ : Word n, π.p p₁ * binEnt (q * Q p₁) =
        ∑ p₁ : Word n, π.p p₁ * (m * (Q p₁ * entRatio (Q p₁ * q))) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p₁ _ => ?_
      by_cases hQ1 : Q p₁ = 0
      · simp [hQ1, binEnt_zero]
      · have hQ1_pos : 0 < Q p₁ := lt_of_le_of_ne (omitForecast_nonneg μ i p₁) (Ne.symm hQ1)
        unfold entRatio; rw [mul_comm (Q p₁) q]; field_simp [hq0.ne', hQ1_pos.ne']
    linarith
  exact h2_exact.trans h1

lemma binEnt_ge_small {d : ℝ} (_hd0 : 0 < d) (hd1 : d < 1) :
    d * (1 - Real.log d - d) ≤ binEnt d := by
  have h1md : 0 < 1 - d := by linarith
  have hlog : Real.log (1 - d) ≤ -d := by linarith [Real.log_le_sub_one_of_pos h1md]
  rw [binEnt_eq]
  have hmul : (1 - d) * Real.log (1 - d) ≤ (1 - d) * (-d) := mul_le_mul_of_nonneg_left hlog h1md.le
  linarith

lemma binEnt_le_small {d : ℝ} (_hd0 : 0 < d) (hd1 : d < 1) :
    binEnt d ≤ d * (1 - Real.log d) := by
  have h1md : 0 < 1 - d := by linarith
  have hlog : -Real.log (1 - d) ≤ d / (1 - d) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos one_pos h1md)
    rw [one_div, Real.log_inv] at h1
    have h2 : (1 - d)⁻¹ - 1 = d / (1 - d) := by field_simp [h1md.ne']; ring
    linarith
  rw [binEnt_eq]
  have hmul : -(1 - d) * Real.log (1 - d) ≤ (1 - d) * (d / (1 - d)) := by
    have := mul_le_mul_of_nonneg_left hlog h1md.le; linarith
  have hcancel : (1 - d) * (d / (1 - d)) = d := mul_div_cancel₀ d h1md.ne'
  linarith

/-! ### Pure-Kernel Integer Checks for `e ≤ 10^-10`, `d₀ = 7 * 10^-12` -/

private lemma low_v4_check_q0 :
    (1000000 : ℤ) * 999999999993 * (UNIT : ℤ) <
      599989 * 10000000000 * hbLo 999999999993 1000000000000 := by decide

private lemma low_v4_check_denom_pos :
    (0 : ℤ) < (UNIT : ℤ) + logLo 1000000000000 7 := by decide

private lemma low_v4_check_excess :
    (800 : ℤ) * 1000000 * 17780002 *
      (1000000000000 * ((UNIT : ℤ) + logLo 1000000000000 7)) ≤
    (1217 : ℤ) * 2 * 599989 * 10000000 *
      (1000000000000 * ((UNIT : ℤ) + logLo 1000000000000 7) -
        1000000000000 * (LOG2_HI : ℤ) - 14 * (UNIT : ℤ)) := by decide

/-- **Section 3 Low-Entropy Bound**:
Whenever `m_i ≥ s_v4 = 599989/10^6` and `e_i ≤ 10^-10`, `delta_v4 * e_i ≤ S_site_v4 μ i`. -/
theorem low_entropy_site_bound_v4 {n : ℕ} (μ : FinDist (Word n)) (i : Fin n)
    (hm : s_v4 ≤ (μ.map (fun x => x i)).p false)
    (he : e_site μ i ≤ (1 : ℝ) / 10000000000) :
    delta_v4 * e_site μ i ≤ S_site_v4 μ i := by
  have hS_lin := S_site_v4_ge_low_linear μ i
  have he_nn : 0 ≤ e_site μ i := FinDist.Hcond_nonneg _ _ _
  have hu_nn : 0 ≤ uR_site (μ.prod μ) i := FinDist.Hcond_nonneg _ _ _
  by_cases he0 : e_site μ i = 0
  · rw [he0] at hS_lin ⊢
    have hcoef_nn : (0 : ℝ) ≤ b_v4 + (3 / 4 : ℝ) * cL_v4 := by norm_num [b_v4, cL_v4, alpha_v4]
    have := mul_nonneg hcoef_nn hu_nn
    linarith
  have he_pos : 0 < e_site μ i := lt_of_le_of_ne he_nn (Ne.symm he0)
  set m := (μ.map (fun x => x i)).p false
  have hm_pos : 0 < m := lt_of_lt_of_le (by norm_num [s_v4]) hm
  rcases exists_entRatio_eq (div_pos he_pos hm_pos) with ⟨q, ⟨hq0, hq1⟩, hAq⟩
  have hu_ge : m ^ 2 * entRatio (q ^ 2) ≤ uR_site (μ.prod μ) i :=
    uR_prod_ge_sq_entRatio μ i hq0 hq1 hm_pos hAq
  -- Step 1: `q > 1 - 7e-12 = 999999999993 / 10^12`.
  have hq_gt : (999999999993 : ℝ) / 1000000000000 < q := by
    have hhb := hbLo_le_binEnt (x := 999999999993) (n := 1000000000000) (by decide) (by decide)
    have hq0_num : ((1000000 : ℝ) * 999999999993 * (UNIT : ℝ)) <
        599989 * 10000000000 * ((hbLo 999999999993 1000000000000 : ℤ) : ℝ) := by
      exact_mod_cast low_v4_check_q0
    have hAq0 : (1 : ℝ) / 10000000000 / s_v4 < entRatio (999999999993 / 1000000000000) := by
      unfold entRatio s_v4
      have hbin : ((hbLo 999999999993 1000000000000 : ℤ) : ℝ) / ((1000000000000 * UNIT : ℕ) : ℝ) ≤
          binEnt (999999999993 / 1000000000000) := by simpa using hhb
      have h1 : (1 : ℝ) / 10000000000 / ((599989 : ℝ) / 1000000) <
          (((hbLo 999999999993 1000000000000 : ℤ) : ℝ) / ((1000000000000 * UNIT : ℕ) : ℝ)) /
          ((999999999993 : ℝ) / 1000000000000) := by
        push_cast
        rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]
        have hden : (0 : ℝ) < 1000000000000 * (UNIT : ℝ) := by norm_num [UNIT]
        rw [mul_comm (((hbLo 999999999993 1000000000000 : ℤ) : ℝ) / (1000000000000 * (UNIT : ℝ))),
            ← mul_div_assoc ((599989 : ℝ) / 1000000), lt_div_iff₀ hden]
        linarith
      exact h1.trans_le (div_le_div_of_nonneg_right hbin (by norm_num))
    have hAq_lt : entRatio q < entRatio (999999999993 / 1000000000000) := by
      have hle : e_site μ i / m ≤ (1 : ℝ) / 10000000000 / s_v4 := by
        calc e_site μ i / m ≤ (1 : ℝ) / 10000000000 / m := div_le_div_of_nonneg_right he hm_pos.le
          _ ≤ (1 : ℝ) / 10000000000 / s_v4 :=
              div_le_div_of_nonneg_left (by norm_num) (by norm_num [s_v4]) hm
      linarith
    by_contra hle
    have := entRatio_strictAntiOn.antitoneOn ⟨hq0, hq1.le⟩ ⟨by norm_num, by norm_num⟩ (le_of_not_gt hle)
    linarith
  -- Step 2: Elementary ratio bound.
  set d : ℝ := 1 - q
  have hd0 : 0 < d := by linarith
  have hd_lt : d < (7 : ℝ) / 1000000000000 := by linarith
  have h1pq_gt : 1 < 1 + q := by linarith
  have h1pq_lt : 1 + q < 2 := by linarith
  have hd2_pos : 0 < d * (1 + q) := by positivity
  have hd2_lt1 : d * (1 + q) < 1 := by nlinarith
  have hbe_q2 : d * (1 + q) * (1 - Real.log (d * (1 + q)) - d * (1 + q)) ≤ binEnt (q ^ 2) := by
    have hsym : binEnt (q ^ 2) = binEnt (d * (1 + q)) := by
      rw [← binEnt_symm]; congr 1; simp only [d]; ring
    rw [hsym]; exact binEnt_ge_small hd2_pos hd2_lt1
  have hbe_q : binEnt q ≤ d * (1 - Real.log d) := by
    rw [← binEnt_symm]; exact binEnt_le_small hd0 (by linarith)
  have hlog_d_lt : Real.log d < Real.log ((7 : ℝ) / 1000000000000) := Real.log_lt_log hd0 hd_lt
  have hlog_d0_le : (logLo 1000000000000 7 : ℝ) / (UNIT : ℝ) ≤ -Real.log ((7 : ℝ) / 1000000000000) := by
    have hql := logLo_le_log (a := 1000000000000) (b := 7) (by decide) (by decide)
    have hinv : Real.log ((1000000000000 : ℝ) / 7) = -Real.log ((7 : ℝ) / 1000000000000) := by
      rw [← Real.log_inv, inv_div]
    simpa [hinv] using hql
  have hU : (0 : ℝ) < (UNIT : ℝ) := by norm_num [UNIT]
  have hD_pos_int : (0 : ℝ) < (UNIT : ℝ) + (logLo 1000000000000 7 : ℝ) := by
    exact_mod_cast low_v4_check_denom_pos
  set L : ℝ := 1 + (logLo 1000000000000 7 : ℝ) / (UNIT : ℝ)
  have hL_pos : 0 < L := by
    simp only [L]
    rw [show (1 : ℝ) + (logLo 1000000000000 7 : ℝ) / (UNIT : ℝ) =
        ((UNIT : ℝ) + (logLo 1000000000000 7 : ℝ)) / (UNIT : ℝ) by field_simp [hU.ne']]
    exact div_pos hD_pos_int hU
  have h1m_logd_ge : L ≤ 1 - Real.log d := by linarith
  have h1m_logd_pos : 0 < 1 - Real.log d := lt_of_lt_of_le hL_pos h1m_logd_ge
  have hlog_1pq : Real.log (1 + q) ≤ (LOG2_HI : ℝ) / (UNIT : ℝ) :=
    (Real.log_le_log (by linarith) h1pq_lt.le).trans log_two_le_LOG2_HI
  have hnum_ge : 1 - Real.log d - ((LOG2_HI : ℝ) / (UNIT : ℝ) + 14 / 1000000000000) ≤
      1 - Real.log (d * (1 + q)) - d * (1 + q) := by
    rw [Real.log_mul hd0.ne' (by linarith)]
    have h2d : d * (1 + q) ≤ 14 / 1000000000000 := by nlinarith
    linarith
  have hfrac_ge : 1 - ((LOG2_HI : ℝ) / (UNIT : ℝ) + 14 / 1000000000000) / L ≤
      (1 - Real.log (d * (1 + q)) - d * (1 + q)) / (1 - Real.log d) := by
    have h1 : (1 - Real.log d - ((LOG2_HI : ℝ) / (UNIT : ℝ) + 14 / 1000000000000)) / (1 - Real.log d) =
        1 - ((LOG2_HI : ℝ) / (UNIT : ℝ) + 14 / 1000000000000) / (1 - Real.log d) := by
      field_simp [h1m_logd_pos.ne']
    have hnum_nn : 0 ≤ (LOG2_HI : ℝ) / (UNIT : ℝ) + 14 / 1000000000000 := by
      have : (0 : ℝ) ≤ (LOG2_HI : ℝ) := by positivity
      positivity
    have h2 := div_le_div_of_nonneg_left hnum_nn hL_pos h1m_logd_ge
    calc 1 - ((LOG2_HI : ℝ) / (UNIT : ℝ) + 14 / 1000000000000) / L
        ≤ 1 - ((LOG2_HI : ℝ) / (UNIT : ℝ) + 14 / 1000000000000) / (1 - Real.log d) := by linarith
      _ = (1 - Real.log d - ((LOG2_HI : ℝ) / (UNIT : ℝ) + 14 / 1000000000000)) / (1 - Real.log d) := h1.symm
      _ ≤ (1 - Real.log (d * (1 + q)) - d * (1 + q)) / (1 - Real.log d) :=
          div_le_div_of_nonneg_right hnum_ge h1m_logd_pos.le
  have hbe_q_pos : 0 < binEnt q := by
    have : e_site μ i / m = binEnt q / q := hAq.symm
    have hpos : 0 < binEnt q / q := by rw [← this]; exact div_pos he_pos hm_pos
    exact (div_pos_iff_of_pos_right hq0).mp hpos
  have hc_real :
      (800 : ℝ) * 1000000 * 17780002 *
        (1000000000000 * ((UNIT : ℝ) + (logLo 1000000000000 7 : ℝ))) ≤
      (1217 : ℝ) * 2 * 599989 * 10000000 *
        (1000000000000 * ((UNIT : ℝ) + (logLo 1000000000000 7 : ℝ)) -
          1000000000000 * (LOG2_HI : ℝ) - 14 * (UNIT : ℝ)) := by
    exact_mod_cast low_v4_check_excess
  have hrew_fac : 1 - ((LOG2_HI : ℝ) / (UNIT : ℝ) + 14 / 1000000000000) / L =
      (1000000000000 * ((UNIT : ℝ) + (logLo 1000000000000 7 : ℝ)) -
        1000000000000 * (LOG2_HI : ℝ) - 14 * (UNIT : ℝ)) /
      (1000000000000 * ((UNIT : ℝ) + (logLo 1000000000000 7 : ℝ))) := by
    simp only [L]; field_simp [hU.ne', hD_pos_int.ne']; ring
  have hfactor_nn : 0 ≤ 1 - ((LOG2_HI : ℝ) / (UNIT : ℝ) + 14 / 1000000000000) / L := by
    rw [hrew_fac]
    have hnum_pos : 0 ≤ 1000000000000 * ((UNIT : ℝ) + (logLo 1000000000000 7 : ℝ)) -
        1000000000000 * (LOG2_HI : ℝ) - 14 * (UNIT : ℝ) := by nlinarith
    exact div_nonneg hnum_pos (by linarith)
  have hu_over_e : 2 * s_v4 * (1 - ((LOG2_HI : ℝ) / (UNIT : ℝ) + 14 / 1000000000000) / L) *
      e_site μ i ≤ uR_site (μ.prod μ) i := by
    have he_formula : e_site μ i = m * (binEnt q / q) := by
      have := hAq.symm; unfold entRatio at this; field_simp [hm_pos.ne'] at this ⊢; linarith
    have h1pq_div_q : (2 : ℝ) ≤ (1 + q) / q := by rw [le_div_iff₀ hq0]; linarith
    have hq_ratio : 2 * (1 - ((LOG2_HI : ℝ) / (UNIT : ℝ) + 14 / 1000000000000) / L) * binEnt q ≤
        binEnt (q ^ 2) / q := by
      have hA : (1 - ((LOG2_HI : ℝ) / (UNIT : ℝ) + 14 / 1000000000000) / L) * (d * (1 - Real.log d)) ≤
          d * (1 - Real.log (d * (1 + q)) - d * (1 + q)) := by
        have := mul_le_mul_of_nonneg_right hfrac_ge (mul_nonneg hd0.le h1m_logd_pos.le)
        have hrew : (1 - Real.log (d * (1 + q)) - d * (1 + q)) / (1 - Real.log d) *
            (d * (1 - Real.log d)) = d * (1 - Real.log (d * (1 + q)) - d * (1 + q)) := by
          field_simp [h1m_logd_pos.ne']
        linarith
      have hB := (mul_le_mul_of_nonneg_left hbe_q hfactor_nn).trans hA
      have hC := mul_le_mul h1pq_div_q hB (mul_nonneg hfactor_nn hbe_q_pos.le) (by positivity)
      have hD : ((1 + q) / q) * (d * (1 - Real.log (d * (1 + q)) - d * (1 + q))) ≤ binEnt (q ^ 2) / q := by
        have hrew : ((1 + q) / q) * (d * (1 - Real.log (d * (1 + q)) - d * (1 + q))) =
            (d * (1 + q) * (1 - Real.log (d * (1 + q)) - d * (1 + q))) / q := by ring
        rw [hrew]; exact div_le_div_of_nonneg_right hbe_q2 hq0.le
      linarith
    have hmain : 2 * s_v4 * (1 - ((LOG2_HI : ℝ) / (UNIT : ℝ) + 14 / 1000000000000) / L) *
        e_site μ i ≤ m ^ 2 * entRatio (q ^ 2) := by
      rw [he_formula]; unfold entRatio
      have hmul1 := mul_le_mul hm hq_ratio (by positivity) hm_pos.le
      have hmul2 := mul_le_mul_of_nonneg_left hmul1 (div_nonneg hm_pos.le hq0.le)
      have hL : m / q * (s_v4 * (2 * (1 - ((LOG2_HI : ℝ) / (UNIT : ℝ) + 14 / 1000000000000) / L) * binEnt q)) =
          2 * s_v4 * (1 - ((LOG2_HI : ℝ) / (UNIT : ℝ) + 14 / 1000000000000) / L) * (m * (binEnt q / q)) := by ring
      have hR : m / q * (m * (binEnt (q ^ 2) / q)) = m ^ 2 * (binEnt (q ^ 2) / q ^ 2) := by
        rw [sq, sq]; ring
      linarith
    exact hmain.trans hu_ge
  -- Step 3: Combine `(b + 3*cL/4) * (2 * s * fac) >= 1 + b + delta`.
  have hcoef : 1 + b_v4 + delta_v4 ≤
      (b_v4 + (3 / 4 : ℝ) * cL_v4) * (2 * s_v4 * (1 - ((LOG2_HI : ℝ) / (UNIT : ℝ) + 14 / 1000000000000) / L)) := by
    rw [hrew_fac]
    have hden_pos : 0 < 1000000000000 * ((UNIT : ℝ) + (logLo 1000000000000 7 : ℝ)) := by linarith
    unfold b_v4 cL_v4 alpha_v4 delta_v4 s_v4
    rw [← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ hden_pos]
    linarith
  have hcomb : (1 + b_v4 + delta_v4) * e_site μ i ≤ (b_v4 + (3 / 4 : ℝ) * cL_v4) * uR_site (μ.prod μ) i := by
    have h1 := mul_le_mul_of_nonneg_right hcoef he_pos.le
    have h2 := mul_le_mul_of_nonneg_left hu_over_e (by norm_num [b_v4, cL_v4, alpha_v4] : (0 : ℝ) ≤ b_v4 + (3 / 4 : ℝ) * cL_v4)
    linarith
  linarith

end C6V4
