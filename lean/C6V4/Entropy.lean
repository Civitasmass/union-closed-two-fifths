/-
Copyright (c) 2026 Jing Qian. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import C6V4.DirectedLog
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Field

/-!
# Finite Shannon Entropy and Information Inequalities (`C6V4.Entropy`)

Self-contained discrete probability distributions (`FinDist`), Shannon entropy `ent`,
pushforwards `map`, products `prod`, conditional entropy `Hcond`, chain rule,
conditioning reduces entropy (`Hcond_le_Hcond_comp`), subadditivity, grouped
log-sum inequality, cardinality upper bound, and prefix chain rule via `prefMask`.
-/

@[expose] public section

open scoped BigOperators

namespace C6V4

/-- A finite probability distribution on `Ω`. -/
structure FinDist (Ω : Type*) [Fintype Ω] where
  p : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ p ω
  sum_eq_one : ∑ ω, p ω = 1

namespace FinDist

variable {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]

@[ext]
lemma ext {μ ν : FinDist Ω} (h : ∀ ω, μ.p ω = ν.p ω) : μ = ν := by
  cases μ; cases ν; simp only [mk.injEq]; exact funext h

lemma le_one (μ : FinDist Ω) (ω : Ω) : μ.p ω ≤ 1 := by
  rw [← μ.sum_eq_one]
  exact Finset.single_le_sum (fun x _ => μ.nonneg x) (Finset.mem_univ ω)

/-- Shannon entropy in nats: `H(μ) = ∑ ω, -p(ω) log p(ω)`. -/
noncomputable def ent (μ : FinDist Ω) : ℝ :=
  ∑ ω, Real.negMulLog (μ.p ω)

lemma ent_nonneg (μ : FinDist Ω) : 0 ≤ μ.ent :=
  Finset.sum_nonneg fun ω _ => Real.negMulLog_nonneg (μ.nonneg ω) (μ.le_one ω)

/-- Pushforward distribution along `f : Ω → α`. -/
noncomputable def map [DecidableEq α] (μ : FinDist Ω) (f : Ω → α) : FinDist α where
  p a := ∑ ω, if f ω = a then μ.p ω else 0
  nonneg a := Finset.sum_nonneg fun ω _ => by split_ifs; exact μ.nonneg ω; exact le_rfl
  sum_eq_one := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, μ.sum_eq_one]

lemma map_p_eq_sum_filter [DecidableEq α] (μ : FinDist Ω) (f : Ω → α) (a : α) :
    (μ.map f).p a = ∑ ω ∈ Finset.univ.filter (fun ω => f ω = a), μ.p ω := by
  simp [map, Finset.sum_filter]

lemma map_id [DecidableEq Ω] (μ : FinDist Ω) : μ.map id = μ := by
  ext ω; simp [map]

lemma map_comp [DecidableEq α] [DecidableEq β] (μ : FinDist Ω) (f : Ω → α) (g : α → β) :
    (μ.map f).map g = μ.map (g ∘ f) := by
  ext b
  simp only [map, Function.comp_apply]
  have h1 : ∀ a : α, (if g a = b then ∑ ω : Ω, if f ω = a then μ.p ω else 0 else 0) =
      ∑ ω : Ω, if g a = b then (if f ω = a then μ.p ω else 0) else 0 := fun a => by
    split_ifs <;> simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  calc ∑ a : α, (if g a = b then if f ω = a then μ.p ω else 0 else 0)
      = ∑ a : α, if f ω = a then (if g a = b then μ.p ω else 0) else 0 :=
        Finset.sum_congr rfl fun a _ => by split_ifs <;> rfl
    _ = if g (f ω) = b then μ.p ω else 0 := by simp

lemma map_eq_of_support [DecidableEq α] (μ : FinDist Ω) {f g : Ω → α}
    (h : ∀ ω, μ.p ω > 0 → f ω = g ω) : μ.map f = μ.map g := by
  ext a
  simp only [map]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hp : μ.p ω = 0
  · simp [hp]
  · have hpos : μ.p ω > 0 := lt_of_le_of_ne (μ.nonneg ω) (Ne.symm hp)
    rw [h ω hpos]

lemma sum_map_mul [DecidableEq α] (μ : FinDist Ω) (f : Ω → α) (g : α → ℝ) :
    ∑ a, (μ.map f).p a * g a = ∑ ω, μ.p ω * g (f ω) := by
  simp only [map, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  calc ∑ a : α, (if f ω = a then μ.p ω else 0) * g a
      = ∑ a : α, if f ω = a then μ.p ω * g a else 0 :=
        Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
    _ = μ.p ω * g (f ω) := by simp

lemma ent_map_of_injective [DecidableEq α] (μ : FinDist Ω) {f : Ω → α}
    (hf : Function.Injective f) : (μ.map f).ent = μ.ent := by
  unfold ent
  have hterm : ∀ a : α, (μ.map f).p a =
      ∑ ω : Ω, if f ω = a then μ.p ω else 0 := fun _ => rfl
  classical
  have h1 : ∑ a : α, Real.negMulLog ((μ.map f).p a) =
      ∑ a ∈ Finset.univ.image f, Real.negMulLog ((μ.map f).p a) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
    have hzero : (μ.map f).p a = 0 := by
      simp only [map]
      refine Finset.sum_eq_zero fun ω _ => ?_
      split_ifs with h
      · exfalso; exact ha (Finset.mem_image.mpr ⟨ω, Finset.mem_univ _, h⟩)
      · rfl
    simp [hzero]
  rw [h1, Finset.sum_image (fun x _ y _ h => hf h)]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have hp : (μ.map f).p (f ω) = μ.p ω := by
    simp only [map]
    calc ∑ ω' : Ω, (if f ω' = f ω then μ.p ω' else 0)
        = ∑ ω' : Ω, (if ω' = ω then μ.p ω' else 0) :=
          Finset.sum_congr rfl fun ω' _ => by simp [hf.eq_iff]
      _ = μ.p ω := by simp
  rw [hp]

lemma ent_map_of_equiv [DecidableEq α] (μ : FinDist Ω) (e : Ω ≃ α) :
    (μ.map e).ent = μ.ent :=
  ent_map_of_injective μ e.injective

/-- Product distribution on `Ω × α`. -/
noncomputable def prod (μ : FinDist Ω) (ν : FinDist α) : FinDist (Ω × α) where
  p x := μ.p x.1 * ν.p x.2
  nonneg x := mul_nonneg (μ.nonneg x.1) (ν.nonneg x.2)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ν.sum_eq_one, mul_one, μ.sum_eq_one]

lemma map_fst_prod [DecidableEq Ω] (μ : FinDist Ω) (ν : FinDist α) :
    (μ.prod ν).map Prod.fst = μ := by
  ext ω
  simp only [map, prod, Fintype.sum_prod_type]
  calc ∑ x : Ω, ∑ y : α, (if x = ω then μ.p x * ν.p y else 0)
      = ∑ x : Ω, if x = ω then μ.p x * ∑ y : α, ν.p y else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs
        · rw [Finset.mul_sum]
        · simp
    _ = μ.p ω * ∑ y : α, ν.p y := by simp
    _ = μ.p ω := by rw [ν.sum_eq_one, mul_one]

lemma map_snd_prod [DecidableEq α] (μ : FinDist Ω) (ν : FinDist α) :
    (μ.prod ν).map Prod.snd = ν := by
  ext a
  simp only [map, prod, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  calc ∑ y : α, ∑ x : Ω, (if y = a then μ.p x * ν.p y else 0)
      = ∑ y : α, if y = a then (∑ x : Ω, μ.p x) * ν.p y else 0 := by
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs
        · rw [Finset.sum_mul]
        · simp
    _ = (∑ x : Ω, μ.p x) * ν.p a := by simp
    _ = ν.p a := by rw [μ.sum_eq_one, one_mul]

lemma ent_prod (μ : FinDist Ω) (ν : FinDist α) : (μ.prod ν).ent = μ.ent + ν.ent := by
  simp only [ent, prod, Fintype.sum_prod_type, Real.negMulLog_mul]
  simp only [Finset.sum_add_distrib]
  have h1 : ∑ x : Ω, ∑ y : α, μ.p x * Real.negMulLog (ν.p y) = ∑ y : α, Real.negMulLog (ν.p y) := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, μ.sum_eq_one, one_mul]
  have h2 : ∑ x : Ω, ∑ y : α, ν.p y * Real.negMulLog (μ.p x) = ∑ x : Ω, Real.negMulLog (μ.p x) := by
    simp_rw [← Finset.sum_mul, ν.sum_eq_one, one_mul]
  rw [h1, h2, add_comm]

/-- Cardinality upper bound: if `μ` is supported on `S` (`S.Nonempty`), `μ.ent ≤ Real.log S.card`. -/
lemma ent_le_log_card (μ : FinDist Ω) (S : Finset Ω) (hS : S.Nonempty)
    (hsupp : ∀ ω, ω ∉ S → μ.p ω = 0) : μ.ent ≤ Real.log (S.card : ℝ) := by
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hsumS : ∑ ω ∈ S, μ.p ω = 1 := by
    rw [← μ.sum_eq_one]
    exact Finset.sum_subset (Finset.subset_univ S) fun ω _ hnot => hsupp ω hnot
  have hentS : μ.ent = ∑ ω ∈ S, Real.negMulLog (μ.p ω) := by
    unfold ent
    symm
    exact Finset.sum_subset (Finset.subset_univ S) fun ω _ hnot => by simp [hsupp ω hnot]
  rw [hentS]
  have hterm : ∀ ω ∈ S, Real.negMulLog (μ.p ω) - μ.p ω * Real.log (S.card : ℝ) ≤
      (1 : ℝ) / (S.card : ℝ) - μ.p ω := by
    intro ω _
    by_cases hp : μ.p ω = 0
    · simp only [hp, Real.negMulLog_zero, zero_mul, sub_zero]
      positivity
    · have hp_pos : 0 < μ.p ω := lt_of_le_of_ne (μ.nonneg ω) (Ne.symm hp)
      have harg : 0 < 1 / ((S.card : ℝ) * μ.p ω) := by positivity
      have hlog := Real.log_le_sub_one_of_pos harg
      have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
      have hL : μ.p ω * Real.log (1 / ((S.card : ℝ) * μ.p ω)) =
          Real.negMulLog (μ.p ω) - μ.p ω * Real.log (S.card : ℝ) := by
        rw [one_div, Real.log_inv, Real.log_mul hcard_pos.ne' hp_pos.ne', Real.negMulLog]
        ring
      have hR : μ.p ω * (1 / ((S.card : ℝ) * μ.p ω) - 1) = (1 : ℝ) / (S.card : ℝ) - μ.p ω := by
        field_simp [hcard_pos.ne', hp_pos.ne']
      linarith
  have htot := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsumS, one_mul] at htot
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hsumS] at htot
  have h1 : (S.card : ℝ) * ((1 : ℝ) / (S.card : ℝ)) = 1 := mul_one_div_cancel hcard_pos.ne'
  linarith

/-- Binary entropy of a `Bool`-valued distribution equals `binEnt (μ.p false)`. -/
lemma ent_bool (μ : FinDist Bool) : μ.ent = binEnt (μ.p false) := by
  have hsum : μ.p false + μ.p true = 1 := by
    have := μ.sum_eq_one
    simp only [Fintype.sum_bool, add_comm] at this
    exact this
  have htrue : μ.p true = 1 - μ.p false := by linarith
  simp only [ent, Fintype.sum_bool, htrue, binEnt, add_comm]

/-- Entropy of a random variable `f : Ω → α` under `μ`. -/
noncomputable def H [DecidableEq α] (μ : FinDist Ω) (f : Ω → α) : ℝ :=
  (μ.map f).ent

/-- Conditional entropy `H(f | g) = H(f, g) - H(g)`. -/
noncomputable def Hcond [DecidableEq α] [DecidableEq β] (μ : FinDist Ω)
    (f : Ω → α) (g : Ω → β) : ℝ :=
  H μ (fun ω => (f ω, g ω)) - H μ g

lemma H_comp_eq [DecidableEq α] [DecidableEq β] (μ : FinDist Ω) (f : Ω → α) (g : α → β) :
    H (μ.map f) g = H μ (g ∘ f) := by
  simp only [H, map_comp]

lemma H_eq_of_equiv [DecidableEq α] [DecidableEq β] (μ : FinDist Ω) (f : Ω → α) (e : α ≃ β) :
    H μ (fun ω => e (f ω)) = H μ f := by
  change H μ (e ∘ f) = H μ f
  rw [← H_comp_eq, H, H, ent_map_of_equiv]

lemma H_const [DecidableEq α] (μ : FinDist Ω) (c : α) : H μ (fun _ => c) = 0 := by
  have h : (μ.map (fun _ => c)).p = fun a => if c = a then 1 else 0 := by
    funext a
    simp only [map]
    split_ifs with hca
    · simp [μ.sum_eq_one]
    · simp
  unfold H ent
  simp only [h]
  refine Finset.sum_eq_zero fun a _ => ?_
  split_ifs <;> simp

lemma H_pair_eq [DecidableEq α] [DecidableEq β] (μ : FinDist Ω) (f : Ω → α) (g : Ω → β) :
    H μ (fun ω => (f ω, g ω)) = H μ g + Hcond μ f g := by
  unfold Hcond; ring

lemma H_swap [DecidableEq α] [DecidableEq β] (μ : FinDist Ω) (f : Ω → α) (g : Ω → β) :
    H μ (fun ω => (f ω, g ω)) = H μ (fun ω => (g ω, f ω)) :=
  (H_eq_of_equiv μ (fun ω => (f ω, g ω)) (Equiv.prodComm α β)).symm

/-- Conditional distribution of `f` given `g = b` (when `(μ.map g).p b > 0`). -/
noncomputable def condDist [DecidableEq α] [DecidableEq β] (μ : FinDist Ω)
    (f : Ω → α) (g : Ω → β) (b : β) (hb : 0 < (μ.map g).p b) : FinDist α where
  p a := (μ.map (fun ω => (f ω, g ω))).p (a, b) / (μ.map g).p b
  nonneg a := div_nonneg ((μ.map _).nonneg _) hb.le
  sum_eq_one := by
    rw [← Finset.sum_div]
    have hsum : ∑ a : α, (μ.map (fun ω => (f ω, g ω))).p (a, b) = (μ.map g).p b := by
      simp only [map]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      calc ∑ a : α, (if (f ω, g ω) = (a, b) then μ.p ω else 0)
          = ∑ a : α, if f ω = a then (if g ω = b then μ.p ω else 0) else 0 :=
            Finset.sum_congr rfl fun a _ => by
              simp only [Prod.mk.injEq]; split_ifs <;> tauto
        _ = if g ω = b then μ.p ω else 0 := by simp
    rw [hsum, div_self hb.ne']

lemma Hcond_eq_sum_condDist [DecidableEq α] [DecidableEq β] (μ : FinDist Ω)
    (f : Ω → α) (g : Ω → β) :
    Hcond μ f g = ∑ b : β, if hb : 0 < (μ.map g).p b then
      (μ.map g).p b * (condDist μ f g b hb).ent else 0 := by
  have hmarg : ∀ b : β, ∑ a : α, (μ.map (fun ω => (f ω, g ω))).p (a, b) = (μ.map g).p b := by
    intro b
    simp only [map]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    calc ∑ a : α, (if (f ω, g ω) = (a, b) then μ.p ω else 0)
        = ∑ a : α, if f ω = a then (if g ω = b then μ.p ω else 0) else 0 :=
          Finset.sum_congr rfl fun a _ => by
            simp only [Prod.mk.injEq]; split_ifs <;> tauto
      _ = if g ω = b then μ.p ω else 0 := by simp
  have hpair : H μ (fun ω => (f ω, g ω)) =
      ∑ b : β, ∑ a : α, Real.negMulLog ((μ.map (fun ω => (f ω, g ω))).p (a, b)) := by
    unfold H ent
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  unfold Hcond
  rw [hpair, H, ent, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : 0 < (μ.map g).p b
  · simp only [hb, ↓reduceDIte, condDist, ent, Finset.mul_sum]
    have hq_ne : (μ.map g).p b ≠ 0 := hb.ne'
    have hterm : ∀ a : α, (μ.map g).p b *
        Real.negMulLog ((μ.map (fun ω => (f ω, g ω))).p (a, b) / (μ.map g).p b) =
        Real.negMulLog ((μ.map (fun ω => (f ω, g ω))).p (a, b)) +
        (μ.map (fun ω => (f ω, g ω))).p (a, b) * Real.log ((μ.map g).p b) := by
      intro a
      set p := (μ.map (fun ω => (f ω, g ω))).p (a, b)
      set q := (μ.map g).p b
      by_cases hp : p = 0
      · simp [hp]
      · simp only [Real.negMulLog, Real.log_div hp hq_ne]
        field_simp [hq_ne]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hmarg b, Real.negMulLog]
    ring
  · simp only [hb, ↓reduceDIte]
    have hq0 : (μ.map g).p b = 0 := le_antisymm (le_of_not_gt hb) ((μ.map g).nonneg b)
    have hp0 : ∀ a : α, (μ.map (fun ω => (f ω, g ω))).p (a, b) = 0 := by
      intro a
      have hle : (μ.map (fun ω => (f ω, g ω))).p (a, b) ≤ (μ.map g).p b := by
        rw [← hmarg b]
        exact Finset.single_le_sum (fun x _ => (μ.map (fun ω => (f ω, g ω))).nonneg (x, b)) (Finset.mem_univ a)
      linarith [(μ.map (fun ω => (f ω, g ω))).nonneg (a, b)]
    simp [hq0, hp0]

lemma Hcond_nonneg [DecidableEq α] [DecidableEq β] (μ : FinDist Ω)
    (f : Ω → α) (g : Ω → β) : 0 ≤ Hcond μ f g := by
  rw [Hcond_eq_sum_condDist]
  refine Finset.sum_nonneg fun b _ => ?_
  split_ifs with hb
  · exact mul_nonneg hb.le (ent_nonneg _)
  · exact le_rfl

/-- Subadditivity of joint entropy: `H(f, g) ≤ H(f) + H(g)`. -/
lemma H_pair_le [DecidableEq α] [DecidableEq β] (μ : FinDist Ω)
    (f : Ω → α) (g : Ω → β) :
    H μ (fun ω => (f ω, g ω)) ≤ H μ f + H μ g := by
  set p := (μ.map (fun ω => (f ω, g ω))).p
  set px := (μ.map f).p
  set qy := (μ.map g).p
  have hmarg1 : ∀ a : α, ∑ b : β, p (a, b) = px a := by
    intro a
    simp only [p, px, map]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    calc ∑ b : β, (if (f ω, g ω) = (a, b) then μ.p ω else 0)
        = ∑ b : β, if g ω = b then (if f ω = a then μ.p ω else 0) else 0 :=
          Finset.sum_congr rfl fun b _ => by simp only [Prod.mk.injEq]; split_ifs <;> tauto
      _ = if f ω = a then μ.p ω else 0 := by simp
  have hmarg2 : ∀ b : β, ∑ a : α, p (a, b) = qy b := by
    intro b
    simp only [p, qy, map]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    calc ∑ a : α, (if (f ω, g ω) = (a, b) then μ.p ω else 0)
        = ∑ a : α, if f ω = a then (if g ω = b then μ.p ω else 0) else 0 :=
          Finset.sum_congr rfl fun a _ => by simp only [Prod.mk.injEq]; split_ifs <;> tauto
      _ = if g ω = b then μ.p ω else 0 := by simp
  have hterm : ∀ x : α × β,
      (if p x = 0 then 0 else p x * Real.log (px x.1 * qy x.2 / p x)) ≤
      px x.1 * qy x.2 - p x := by
    intro x
    by_cases hp : p x = 0
    · simp only [hp, ↓reduceIte, sub_zero]
      exact mul_nonneg ((μ.map f).nonneg x.1) ((μ.map g).nonneg x.2)
    · simp only [hp, ↓reduceIte]
      have hp_pos : 0 < p x := lt_of_le_of_ne ((μ.map _).nonneg x) (Ne.symm hp)
      have hpx_pos : 0 < px x.1 := by
        have hle : p x ≤ px x.1 := by
          rw [← hmarg1 x.1]
          exact Finset.single_le_sum (fun b _ => (μ.map _).nonneg (x.1, b)) (Finset.mem_univ x.2)
        linarith
      have hqy_pos : 0 < qy x.2 := by
        have hle : p x ≤ qy x.2 := by
          rw [← hmarg2 x.2]
          exact Finset.single_le_sum (fun a _ => (μ.map _).nonneg (a, x.2)) (Finset.mem_univ x.1)
        linarith
      have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < px x.1 * qy x.2 / p x)
      have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
      have hR : p x * (px x.1 * qy x.2 / p x - 1) = px x.1 * qy x.2 - p x := by
        field_simp [hp_pos.ne']
      linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun x _ => hterm x
  have hRHS : ∑ x : α × β, (px x.1 * qy x.2 - p x) = 0 := by
    rw [Finset.sum_sub_distrib, Fintype.sum_prod_type]
    have h1 : ∑ x : α, ∑ y : β, px x * qy y = 1 := by
      simp_rw [← Finset.mul_sum]
      change ∑ x : α, px x * (∑ y : β, (μ.map g).p y) = 1
      rw [(μ.map g).sum_eq_one]
      simp only [mul_one]
      exact (μ.map f).sum_eq_one
    have h2 : ∑ x : α × β, p x = 1 := (μ.map (fun ω => (f ω, g ω))).sum_eq_one
    linarith
  have hLHS : ∑ x : α × β, (if p x = 0 then 0 else p x * Real.log (px x.1 * qy x.2 / p x)) =
      H μ (fun ω => (f ω, g ω)) - H μ f - H μ g := by
    have hsplit : ∀ x : α × β,
        (if p x = 0 then 0 else p x * Real.log (px x.1 * qy x.2 / p x)) =
        Real.negMulLog (p x) + p x * Real.log (px x.1) + p x * Real.log (qy x.2) := by
      intro x
      by_cases hp : p x = 0
      · simp only [hp, ↓reduceIte, Real.negMulLog_zero, zero_mul, add_zero]
      · simp only [hp, ↓reduceIte]
        have hp_pos : 0 < p x := lt_of_le_of_ne ((μ.map _).nonneg x) (Ne.symm hp)
        have hpx_pos : 0 < px x.1 := by
          have hle : p x ≤ px x.1 := by
            rw [← hmarg1 x.1]
            exact Finset.single_le_sum (fun b _ => (μ.map _).nonneg (x.1, b)) (Finset.mem_univ x.2)
          linarith
        have hqy_pos : 0 < qy x.2 := by
          have hle : p x ≤ qy x.2 := by
            rw [← hmarg2 x.2]
            exact Finset.single_le_sum (fun a _ => (μ.map _).nonneg (a, x.2)) (Finset.mem_univ x.1)
          linarith
        rw [Real.log_div (mul_pos hpx_pos hqy_pos).ne' hp_pos.ne',
            Real.log_mul hpx_pos.ne' hqy_pos.ne', Real.negMulLog]
        ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have h1 : ∑ x : α × β, p x * Real.log (px x.1) = -H μ f := by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.sum_mul, hmarg1]
      simp only [H, ent, Real.negMulLog, neg_mul, Finset.sum_neg_distrib, neg_neg]
      rfl
    have h2 : ∑ x : α × β, p x * Real.log (qy x.2) = -H μ g := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp_rw [← Finset.sum_mul, hmarg2]
      simp only [H, ent, Real.negMulLog, neg_mul, Finset.sum_neg_distrib, neg_neg]
      rfl
    rw [h1, h2]
    change H μ (fun ω => (f ω, g ω)) + -H μ f + -H μ g = _
    ring
  linarith

lemma Hcond_le_H [DecidableEq α] [DecidableEq β] (μ : FinDist Ω)
    (f : Ω → α) (g : Ω → β) : Hcond μ f g ≤ H μ f := by
  unfold Hcond; linarith [H_pair_le μ f g]

lemma H_pair_of_comp [DecidableEq α] [DecidableEq β] (μ : FinDist Ω)
    (g : Ω → α) (φ : α → β) : H μ (fun ω => (g ω, φ (g ω))) = H μ g := by
  have h1 : H μ (fun ω => (g ω, φ (g ω))) = H (μ.map g) (fun a => (a, φ a)) :=
    (H_comp_eq μ g (fun a => (a, φ a))).symm
  rw [h1, H]
  exact ent_map_of_injective (μ.map g) fun x y h => (Prod.mk.inj h).1

lemma H_comp_le [DecidableEq α] [DecidableEq β] (μ : FinDist Ω)
    (g : Ω → α) (φ : α → β) : H μ (φ ∘ g) ≤ H μ g := by
  have h1 : H μ g = H μ (fun ω => (g ω, φ (g ω))) := (H_pair_of_comp μ g φ).symm
  have h2 : H μ (fun ω => (g ω, φ (g ω))) = H μ (φ ∘ g) + Hcond μ g (φ ∘ g) :=
    H_pair_eq μ g (φ ∘ g)
  linarith [Hcond_nonneg μ g (φ ∘ g)]

lemma Hcond_comp_eq_zero [DecidableEq α] [DecidableEq β] (μ : FinDist Ω)
    (g : Ω → α) (φ : α → β) : Hcond μ (fun ω => φ (g ω)) g = 0 := by
  unfold Hcond
  rw [H_swap, H_pair_of_comp, sub_self]

/-- Conditioning on finer information reduces entropy: `H(f | g) ≤ H(f | φ ∘ g)`. -/
lemma Hcond_le_Hcond_comp [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (μ : FinDist Ω) (f : Ω → α) (g : Ω → β) (φ : β → γ) :
    Hcond μ f g ≤ Hcond μ f (fun ω => φ (g ω)) := by
  have hstep : Hcond μ f (fun ω => (g ω, φ (g ω))) = Hcond μ f g := by
    unfold Hcond
    rw [H_pair_of_comp]
    have heq : H μ (fun ω => (f ω, (g ω, φ (g ω)))) = H μ (fun ω => (f ω, g ω)) := by
      change H μ ((fun p : α × β => (p.1, (p.2, φ p.2))) ∘ (fun ω => (f ω, g ω))) = _
      rw [← H_comp_eq, H, H]
      exact ent_map_of_injective _ fun x y h => by
        cases x; cases y; simp only [Prod.mk.injEq] at h; simp [h.1, h.2.1]
    rw [heq]
  rw [← hstep]
  have hfib : Hcond μ f (fun ω => (g ω, φ (g ω))) =
      ∑ c : γ, if hc : 0 < (μ.map (fun ω => φ (g ω))).p c then
        (μ.map (fun ω => φ (g ω))).p c *
          Hcond (condDist μ (fun ω => (f ω, g ω)) (fun ω => φ (g ω)) c hc) Prod.fst Prod.snd
      else 0 := by
    have hL : Hcond μ f (fun ω => (g ω, φ (g ω))) =
        Hcond μ (fun ω => (f ω, g ω)) (fun ω => φ (g ω)) - Hcond μ g (fun ω => φ (g ω)) := by
      unfold Hcond
      have h1 : H μ (fun ω => (f ω, (g ω, φ (g ω)))) =
          H μ (fun ω => ((f ω, g ω), φ (g ω))) :=
        H_eq_of_equiv μ (fun ω => ((f ω, g ω), φ (g ω))) (Equiv.prodAssoc α β γ)
      rw [h1]; ring
    rw [hL, Hcond_eq_sum_condDist μ (fun ω => (f ω, g ω)) (fun ω => φ (g ω)),
        Hcond_eq_sum_condDist μ g (fun ω => φ (g ω)), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs with hc
    · rw [← mul_sub]
      congr 1
      unfold Hcond H
      rw [show ((condDist μ (fun ω => (f ω, g ω)) (fun ω => φ (g ω)) c hc).map (fun x => (x.1, x.2))) =
          condDist μ (fun ω => (f ω, g ω)) (fun ω => φ (g ω)) c hc from map_id _]
      congr 1
      have hsnd : (condDist μ (fun ω => (f ω, g ω)) (fun ω => φ (g ω)) c hc).map Prod.snd =
          condDist μ g (fun ω => φ (g ω)) c hc := by
        ext b
        simp only [map, condDist]
        rw [Fintype.sum_prod_type]
        calc ∑ a : α, ∑ b' : β, (if b' = b then
                (μ.map (fun ω => ((f ω, g ω), φ (g ω)))).p ((a, b'), c) / (μ.map (fun ω => φ (g ω))).p c
              else 0)
            = ∑ a : α, (μ.map (fun ω => ((f ω, g ω), φ (g ω)))).p ((a, b), c) /
                (μ.map (fun ω => φ (g ω))).p c :=
              Finset.sum_congr rfl fun a _ => by simp
          _ = (∑ a : α, (μ.map (fun ω => ((f ω, g ω), φ (g ω)))).p ((a, b), c)) /
                (μ.map (fun ω => φ (g ω))).p c := (Finset.sum_div _ _ _).symm
          _ = (μ.map (fun ω => (g ω, φ (g ω)))).p (b, c) / (μ.map (fun ω => φ (g ω))).p c := by
              congr 1
              simp only [FinDist.map]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun ω _ => ?_
              calc ∑ a : α, (if ((f ω, g ω), φ (g ω)) = ((a, b), c) then μ.p ω else 0)
                  = ∑ a : α, if f ω = a then (if (g ω, φ (g ω)) = (b, c) then μ.p ω else 0) else 0 :=
                    Finset.sum_congr rfl fun a _ => by simp only [Prod.mk.injEq]; split_ifs <;> tauto
                _ = if (g ω, φ (g ω)) = (b, c) then μ.p ω else 0 := by simp
      rw [hsnd]
    · simp
  rw [hfib, Hcond_eq_sum_condDist μ f (fun ω => φ (g ω))]
  refine Finset.sum_le_sum fun c _ => ?_
  split_ifs with hc
  · refine mul_le_mul_of_nonneg_left ?_ hc.le
    have hfst : (condDist μ (fun ω => (f ω, g ω)) (fun ω => φ (g ω)) c hc).map Prod.fst =
        condDist μ f (fun ω => φ (g ω)) c hc := by
      ext a
      simp only [map, condDist]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      calc ∑ b : β, ∑ a' : α, (if a' = a then
              (μ.map (fun ω => ((f ω, g ω), φ (g ω)))).p ((a', b), c) / (μ.map (fun ω => φ (g ω))).p c
            else 0)
          = ∑ b : β, (μ.map (fun ω => ((f ω, g ω), φ (g ω)))).p ((a, b), c) /
              (μ.map (fun ω => φ (g ω))).p c :=
            Finset.sum_congr rfl fun b _ => by simp
        _ = (∑ b : β, (μ.map (fun ω => ((f ω, g ω), φ (g ω)))).p ((a, b), c)) /
              (μ.map (fun ω => φ (g ω))).p c := (Finset.sum_div _ _ _).symm
        _ = (μ.map (fun ω => (f ω, φ (g ω)))).p (a, c) / (μ.map (fun ω => φ (g ω))).p c := by
            congr 1
            simp only [FinDist.map]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ω _ => ?_
            calc ∑ b : β, (if ((f ω, g ω), φ (g ω)) = ((a, b), c) then μ.p ω else 0)
                = ∑ b : β, if g ω = b then (if (f ω, φ (g ω)) = (a, c) then μ.p ω else 0) else 0 :=
                  Finset.sum_congr rfl fun b _ => by simp only [Prod.mk.injEq]; split_ifs <;> tauto
              _ = if (f ω, φ (g ω)) = (a, c) then μ.p ω else 0 := by simp
    calc Hcond (condDist μ (fun ω => (f ω, g ω)) (fun ω => φ (g ω)) c hc) Prod.fst Prod.snd
        ≤ H (condDist μ (fun ω => (f ω, g ω)) (fun ω => φ (g ω)) c hc) Prod.fst := Hcond_le_H _ _ _
      _ = (condDist μ f (fun ω => φ (g ω)) c hc).ent := by unfold H; rw [hfst]
  · exact le_rfl

/-- Conditional subadditivity: `H(f₁, f₂ | g) ≤ H(f₁ | g) + H(f₂ | g)`. -/
lemma Hcond_pair_le [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (μ : FinDist Ω) (f₁ : Ω → α) (f₂ : Ω → β) (g : Ω → γ) :
    Hcond μ (fun ω => (f₁ ω, f₂ ω)) g ≤ Hcond μ f₁ g + Hcond μ f₂ g := by
  have hchain : Hcond μ (fun ω => (f₁ ω, f₂ ω)) g =
      Hcond μ f₁ g + Hcond μ f₂ (fun ω => (f₁ ω, g ω)) := by
    unfold Hcond
    have h1 : H μ (fun ω => ((f₁ ω, f₂ ω), g ω)) = H μ (fun ω => (f₂ ω, (f₁ ω, g ω))) := by
      let e : (α × β) × γ ≃ β × (α × γ) :=
        { toFun := fun p => (p.1.2, (p.1.1, p.2))
          invFun := fun q => ((q.2.1, q.1), q.2.2)
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
      exact (H_eq_of_equiv μ (fun ω => ((f₁ ω, f₂ ω), g ω)) e).symm
    rw [h1]; ring
  rw [hchain]
  have hdrop : Hcond μ f₂ (fun ω => (f₁ ω, g ω)) ≤ Hcond μ f₂ g :=
    Hcond_le_Hcond_comp μ f₂ (fun ω => (f₁ ω, g ω)) Prod.snd
  linarith

/-- Conditional chain rule when `h` is a deterministic function of `f`. -/
lemma Hcond_split_comp [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (μ : FinDist Ω) (f : Ω → α) (φ : α → β) (g : Ω → γ) :
    Hcond μ f g = Hcond μ (fun ω => φ (f ω)) g + Hcond μ f (fun ω => (φ (f ω), g ω)) := by
  unfold Hcond
  have h1 : H μ (fun ω => (f ω, (φ (f ω), g ω))) = H μ (fun ω => (f ω, g ω)) := by
    change H μ ((fun p : α × γ => (p.1, (φ p.1, p.2))) ∘ (fun ω => (f ω, g ω))) = _
    rw [← H_comp_eq, H, H]
    exact ent_map_of_injective _ fun x y h => by
      cases x; cases y; simp only [Prod.mk.injEq] at h; simp [h.1, h.2.2]
  rw [h1]; ring

/-- Conditional entropy is invariant under applying an equivalence to the condition. -/
lemma Hcond_comp_right_equiv [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (μ : FinDist Ω) (f : Ω → α) (g : Ω → β) (e : β ≃ γ) :
    Hcond μ f (fun ω => e (g ω)) = Hcond μ f g := by
  unfold Hcond
  rw [H_eq_of_equiv μ g e]
  exact congrArg (· - H μ g)
    (H_eq_of_equiv μ (fun ω => (f ω, g ω)) (Equiv.prodCongr (Equiv.refl α) e))

lemma Hcond_map [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (μ : FinDist Ω) (h : Ω → γ) (f : γ → α) (g : γ → β) :
    Hcond (μ.map h) f g = Hcond μ (f ∘ h) (g ∘ h) := by
  unfold Hcond
  rw [H_comp_eq, H_comp_eq]
  rfl

/-- Grouped log-sum inequality (discrete data processing for relative entropy):
for `p ≥ 0`, `B > 0`, and grouping map `φ : α → β`,
`∑ b, P b * log(P b / BB b) ≤ ∑ a, p a * log(p a / B a)` (with `0 * log 0 = 0`). -/
lemma log_sum_grouped [DecidableEq β] (p B : α → ℝ) (φ : α → β)
    (hp : ∀ a, 0 ≤ p a) (hB : ∀ a, 0 < B a) :
    (∑ b : β,
      let P := ∑ a, if φ a = b then p a else 0
      let BB := ∑ a, if φ a = b then B a else 0
      if P = 0 then 0 else P * Real.log (P / BB)) ≤
    ∑ a : α, if p a = 0 then 0 else p a * Real.log (p a / B a) := by
  have hsplit : ∑ a : α, (if p a = 0 then 0 else p a * Real.log (p a / B a)) =
      ∑ b : β, ∑ a : α, if φ a = b then
        (if p a = 0 then 0 else p a * Real.log (p a / B a)) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => by simp
  rw [hsplit]
  refine Finset.sum_le_sum fun b _ => ?_
  set P := ∑ a : α, if φ a = b then p a else 0
  set BB := ∑ a : α, if φ a = b then B a else 0
  by_cases hP : P = 0
  · simp only [hP, ↓reduceIte]
    have ha0 : ∀ a, φ a = b → p a = 0 := by
      intro a ha
      have hle : p a ≤ P := by
        calc p a = (if φ a = b then p a else 0) := by simp [ha]
          _ ≤ ∑ a' : α, if φ a' = b then p a' else 0 :=
            Finset.single_le_sum (f := fun a' => if φ a' = b then p a' else 0)
              (fun a' _ => by split_ifs; exact hp a'; exact le_rfl) (Finset.mem_univ a)
      linarith [hp a]
    have hzero : ∑ a : α, (if φ a = b then (if p a = 0 then 0 else p a * Real.log (p a / B a)) else 0) = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      split_ifs with h1 h2
      · rfl
      · exact absurd (ha0 a h1) h2
      · rfl
    linarith
  · simp only [hP, ↓reduceIte]
    have hP_nonneg : 0 ≤ P :=
      Finset.sum_nonneg fun a _ => by split_ifs; exact hp a; exact le_rfl
    have hP_pos : 0 < P := lt_of_le_of_ne hP_nonneg (Ne.symm hP)
    have hex : ∃ a, φ a = b ∧ 0 < p a := by
      by_contra hnone
      push Not at hnone
      have : P = 0 := Finset.sum_eq_zero fun a _ => by
        split_ifs with ha
        · exact le_antisymm (hnone a ha) (hp a)
        · rfl
      exact hP this
    rcases hex with ⟨a0, ha0, _⟩
    have hBB_pos : 0 < BB := by
      have hle : B a0 ≤ BB := by
        calc B a0 = (if φ a0 = b then B a0 else 0) := by simp [ha0]
          _ ≤ ∑ a : α, if φ a = b then B a else 0 :=
            Finset.single_le_sum (f := fun a => if φ a = b then B a else 0)
              (fun a _ => by split_ifs; exact (hB a).le; exact le_rfl) (Finset.mem_univ a0)
      linarith [hB a0]
    have hterm : ∀ a : α,
        (if φ a = b then (if p a = 0 then 0 else p a * Real.log (P * B a / (BB * p a))) else 0) ≤
        (if φ a = b then P / BB * B a - p a else 0) := by
      intro a
      have hBa : 0 < B a := hB a
      split_ifs with ha hpa
      · rw [hpa, sub_zero]; positivity
      · have hpa_pos : 0 < p a := lt_of_le_of_ne (hp a) (Ne.symm hpa)
        have harg : 0 < P * B a / (BB * p a) := by positivity
        have hlog := Real.log_le_sub_one_of_pos harg
        have hmul := mul_le_mul_of_nonneg_left hlog hpa_pos.le
        have hR : p a * (P * B a / (BB * p a) - 1) = P / BB * B a - p a := by
          field_simp [hBB_pos.ne', hpa_pos.ne']
        linarith
      · exact le_rfl
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun a _ => hterm a
    have hRHS : ∑ a : α, (if φ a = b then P / BB * B a - p a else 0) = 0 := by
      have h1 : ∀ a : α, (if φ a = b then P / BB * B a - p a else 0) =
          P / BB * (if φ a = b then B a else 0) - (if φ a = b then p a else 0) := fun a => by
        split_ifs <;> ring
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change P / BB * BB - P = 0
      field_simp [hBB_pos.ne']; ring
    have hLHS : ∑ a : α, (if φ a = b then (if p a = 0 then 0 else p a * Real.log (P * B a / (BB * p a))) else 0) =
        P * Real.log (P / BB) -
          ∑ a : α, if φ a = b then (if p a = 0 then 0 else p a * Real.log (p a / B a)) else 0 := by
      have h1 : ∀ a : α,
          (if φ a = b then (if p a = 0 then 0 else p a * Real.log (P * B a / (BB * p a))) else 0) =
          (if φ a = b then p a else 0) * Real.log (P / BB) -
          (if φ a = b then (if p a = 0 then 0 else p a * Real.log (p a / B a)) else 0) := by
        intro a
        split_ifs with ha hpa
        · simp [hpa]
        · have hpa_pos : 0 < p a := lt_of_le_of_ne (hp a) (Ne.symm hpa)
          have hdiv : P * B a / (BB * p a) = (P / BB) / (p a / B a) := by
            field_simp [hBB_pos.ne', hpa_pos.ne', (hB a).ne']
          rw [hdiv, Real.log_div (div_pos hP_pos hBB_pos).ne' (div_pos hpa_pos (hB a)).ne']
          ring
        · ring
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rfl
    linarith

/-! ### Prefix Masking and Chain Rule on `Fin n → σ` -/

/-- Prefix mask keeping coordinates `< i` and setting coordinates `≥ i` to `default`. -/
def prefMask {σ : Type*} [Inhabited σ] {n : ℕ} (i : ℕ) (w : Fin n → σ) : Fin n → σ :=
  fun j => if j.val < i then w j else default

lemma prefMask_zero {σ : Type*} [Inhabited σ] {n : ℕ} (w : Fin n → σ) :
    prefMask 0 w = fun _ => default := by
  funext j; simp [prefMask]

lemma prefMask_full {σ : Type*} [Inhabited σ] {n : ℕ} (w : Fin n → σ) :
    prefMask n w = w := by
  funext j; simp [prefMask, j.isLt]

lemma prefMask_map_comm {σ τ : Type*} [Inhabited σ] [Inhabited τ] {n : ℕ}
    (i : ℕ) (g : σ → τ) (w : Fin n → σ) :
    prefMask i (fun j => g (w j)) =
      (fun u : Fin n → σ => fun j : Fin n => if j.val < i then g (u j) else default) (prefMask i w) := by
  funext j
  simp only [prefMask]
  split_ifs <;> rfl

lemma H_prefMask_succ {σ : Type*} [Fintype σ] [DecidableEq σ] [Inhabited σ] {n : ℕ}
    (μ : FinDist Ω) (X : Ω → (Fin n → σ)) (i : Fin n) :
    H μ (fun ω => prefMask (i.val + 1) (X ω)) =
    H μ (fun ω => prefMask i.val (X ω)) +
      Hcond μ (fun ω => X ω i) (fun ω => prefMask i.val (X ω)) := by
  rw [← H_pair_eq]
  apply le_antisymm
  · have h1 : (fun ω => prefMask (i.val + 1) (X ω)) =
        (fun p : σ × (Fin n → σ) => Function.update p.2 i p.1) ∘
          (fun ω => (X ω i, prefMask i.val (X ω))) := by
      funext ω j
      simp only [Function.comp_apply, prefMask, Function.update]
      by_cases hj : j = i
      · subst hj; simp
      · have hne : j.val ≠ i.val := fun h => hj (Fin.ext h)
        simp only [hj, ↓reduceDIte]
        split_ifs with h1 h2 <;> first | rfl | omega
    rw [h1]
    exact H_comp_le μ _ _
  · have h2 : (fun ω => (X ω i, prefMask i.val (X ω))) =
        (fun u : Fin n → σ => (u i, prefMask i.val u)) ∘
          (fun ω => prefMask (i.val + 1) (X ω)) := by
      funext ω
      simp only [Function.comp_apply]
      apply Prod.ext
      · simp [prefMask]
      · funext j; simp only [prefMask]
        split_ifs with h1 h2 <;> first | rfl | omega
    rw [h2]
    exact H_comp_le μ _ _

/-- Coordinate-by-coordinate chain rule for words `X : Ω → (Fin n → σ)`. -/
lemma H_word_chain_rule {σ : Type*} [Fintype σ] [DecidableEq σ] [Inhabited σ] {n : ℕ}
    (μ : FinDist Ω) (X : Ω → (Fin n → σ)) :
    H μ X = ∑ i : Fin n, Hcond μ (fun ω => X ω i) (fun ω => prefMask i.val (X ω)) := by
  have haux : ∀ k : ℕ, (hk : k ≤ n) →
      H μ (fun ω => prefMask k (X ω)) =
        ∑ i : Fin n, if i.val < k then
          Hcond μ (fun ω => X ω i) (fun ω => prefMask i.val (X ω)) else 0 := by
    intro k
    induction k with
    | zero =>
        intro _
        simp only [prefMask_zero, H_const, Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero]
    | succ k ih =>
        intro hk
        let ik : Fin n := ⟨k, hk⟩
        have hstep := H_prefMask_succ μ X ik
        rw [hstep, ih (Nat.le_of_succ_le hk)]
        have hsplit : ∀ i : Fin n,
            (if i.val < k + 1 then
              Hcond μ (fun ω => X ω i) (fun ω => prefMask i.val (X ω)) else 0) =
            (if i.val < k then
              Hcond μ (fun ω => X ω i) (fun ω => prefMask i.val (X ω)) else 0) +
            (if i = ik then
              Hcond μ (fun ω => X ω i) (fun ω => prefMask i.val (X ω)) else 0) := by
          intro i
          by_cases hlt : i.val < k
          · have hne : i ≠ ik := fun h => by
              have : i.val = k := congrArg Fin.val h
              omega
            have hlt1 : i.val < k + 1 := by omega
            simp [hlt, hlt1, hne]
          · by_cases heq : i = ik
            · subst heq; simp [ik]
            · have hne : i.val ≠ k := fun h => heq (Fin.ext h)
              have hnot1 : ¬ i.val < k + 1 := by omega
              simp [hlt, hnot1, heq]
        simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp
  have hfull := haux n le_rfl
  simpa [prefMask_full] using hfull

end FinDist

end C6V4
