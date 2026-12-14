/-
Copyright (c) 2026 Jing Qian. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import C6V4.Secondary

/-!
# Stage-2 History-Transfer Lifting & Master Band Reduction (`C6V4.Transfer`)

Formalizes:
1. Parametric Stage-2 History-Transfer Lifting (Equation (7), `stage2_history_transfer_bound`).
2. Stage-1 History Extension `extStage1Dist` and Equation (9) (`stage2_L2_ge_G`).
3. Master Band Reduction Theorems for Mode L (`v4_band_site_bound_L`) and
   Mode H (`v4_band_site_bound_H`), deducing `delta_v4 * e_site μ i ≤ S_site_v4 μ i`
   from Equations (10), (11), and (12).
-/

@[expose] public section

open scoped BigOperators

namespace C6V4

/-! ### 1. Parametric Stage-2 History-Transfer Lifting (Equation (7)) -/

section HistoryTransfer

variable {n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]

/-- Conditional kernel `P_E(K = k | pairState(P_i) = s, P_{<i} = pp)` with fallback point mass. -/
noncomputable def extKer (E : FinDist ((Word n × Word n) × κ)) (i : Fin n)
    (pp : Word n × Word n) (s : Fin 4) (k : κ) : ℝ :=
  let M := E.map (fun x => (pairState (x.1.1 i) (x.1.2 i), pastPair i x.1))
  if 0 < M.p (s, pp) then
    (E.map (fun x => (x.2, (pairState (x.1.1 i) (x.1.2 i), pastPair i x.1)))).p (k, (s, pp)) / M.p (s, pp)
  else
    if k = Classical.arbitrary κ then 1 else 0

lemma extKer_nonneg (E : FinDist ((Word n × Word n) × κ)) (i : Fin n)
    (pp : Word n × Word n) (s : Fin 4) (k : κ) : 0 ≤ extKer E i pp s k := by
  unfold extKer
  by_cases hM : 0 < (E.map (fun x => (pairState (x.1.1 i) (x.1.2 i), pastPair i x.1))).p (s, pp)
  · simp only [hM, ↓reduceIte]; exact div_nonneg ((FinDist.map _ _).nonneg _) hM.le
  · simp only [hM, ↓reduceIte]; split_ifs <;> norm_num

lemma extKer_sum_one (E : FinDist ((Word n × Word n) × κ)) (i : Fin n)
    (pp : Word n × Word n) (s : Fin 4) : ∑ k : κ, extKer E i pp s k = 1 := by
  unfold extKer
  by_cases hM : 0 < (E.map (fun x => (pairState (x.1.1 i) (x.1.2 i), pastPair i x.1))).p (s, pp)
  · simp only [hM, ↓reduceIte, ← Finset.sum_div]
    have hnum : (∑ k : κ, (E.map (fun x => (x.2, (pairState (x.1.1 i) (x.1.2 i), pastPair i x.1)))).p (k, (s, pp))) =
        (E.map (fun x => (pairState (x.1.1 i) (x.1.2 i), pastPair i x.1))).p (s, pp) := by
      simp only [FinDist.map]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      have h1 : ∀ k : κ, (if (x.2, (pairState (x.1.1 i) (x.1.2 i), pastPair i x.1)) = (k, (s, pp)) then E.p x else 0) =
          if k = x.2 then (if (pairState (x.1.1 i) (x.1.2 i), pastPair i x.1) = (s, pp) then E.p x else 0) else 0 := by
        intro k; by_cases hk : k = x.2
        · subst hk; simp
        · have hk' : x.2 ≠ k := fun h => hk h.symm
          simp [hk, hk']
      simp_rw [h1]; simp
    rw [hnum, div_self hM.ne']
  · simp [hM]

lemma extKer_mul_marg (E : FinDist ((Word n × Word n) × κ)) (i : Fin n)
    (pp : Word n × Word n) (s : Fin 4) (k : κ) :
    (E.map (fun x => (pairState (x.1.1 i) (x.1.2 i), pastPair i x.1))).p (s, pp) * extKer E i pp s k =
      (E.map (fun x => (x.2, (pairState (x.1.1 i) (x.1.2 i), pastPair i x.1)))).p (k, (s, pp)) := by
  unfold extKer
  by_cases hM : 0 < (E.map (fun x => (pairState (x.1.1 i) (x.1.2 i), pastPair i x.1))).p (s, pp)
  · simp only [hM, ↓reduceIte]; exact mul_div_cancel₀ _ hM.ne'
  · simp only [hM, ↓reduceIte]
    have hM0 : (E.map (fun x => (pairState (x.1.1 i) (x.1.2 i), pastPair i x.1))).p (s, pp) = 0 :=
      le_antisymm (le_of_not_gt hM) ((FinDist.map _ _).nonneg _)
    rw [hM0, zero_mul]; symm
    have hle : (E.map (fun x => (x.2, (pairState (x.1.1 i) (x.1.2 i), pastPair i x.1)))).p (k, (s, pp)) ≤
        (E.map (fun x => (pairState (x.1.1 i) (x.1.2 i), pastPair i x.1))).p (s, pp) := by
      simp only [FinDist.map]
      refine Finset.sum_le_sum fun x _ => ?_
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (Prod.mk.inj h1).2 h2
      · exact E.nonneg x
      · exact le_rfl
    linarith [(E.map (fun x => (x.2, (pairState (x.1.1 i) (x.1.2 i), pastPair i x.1)))).nonneg (k, (s, pp))]

/-- Stage-2 locally lifted distribution attaching an independent private copy of `K` to each return. -/
noncomputable def stage2Lift (R : FinDist (Word n × Word n))
    (E : FinDist ((Word n × Word n) × κ)) (i : Fin n) : FinDist (Quad n × κ × κ) where
  p x := (pairResamp R).p x.1 *
    extKer E i (pastRet1 i x.1) (quadWord x.1 i).1 x.2.1 *
    extKer E i (pastRet2 i x.1) (quadWord x.1 i).2 x.2.2
  nonneg x := mul_nonneg (mul_nonneg ((pairResamp R).nonneg x.1) (extKer_nonneg E i _ _ _))
    (extKer_nonneg E i _ _ _)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ ω : Quad n,
        ∑ k : κ × κ, (pairResamp R).p ω *
          extKer E i (pastRet1 i ω) (quadWord ω i).1 k.1 *
          extKer E i (pastRet2 i ω) (quadWord ω i).2 k.2 = (pairResamp R).p ω := by
      intro ω
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, extKer_sum_one, mul_one]
      rw [← Finset.mul_sum, extKer_sum_one, mul_one]
    simp_rw [hinner]
    exact (pairResamp R).sum_eq_one

lemma stage2Lift_map_quad (R : FinDist (Word n × Word n))
    (E : FinDist ((Word n × Word n) × κ)) (i : Fin n) :
    (stage2Lift R E i).map Prod.fst = pairResamp R := by
  ext ω
  change ∑ x : Quad n × κ × κ, (if x.1 = ω then (stage2Lift R E i).p x else 0) = _
  rw [Fintype.sum_prod_type]
  have h1 : ∀ ω' : Quad n,
      (∑ k : κ × κ, if ω' = ω then (stage2Lift R E i).p (ω', k) else 0) =
      if ω' = ω then (pairResamp R).p ω' else 0 := by
    intro ω'; simp only [stage2Lift, Fintype.sum_prod_type]
    split_ifs
    · simp_rw [← Finset.mul_sum, extKer_sum_one, mul_one]
      rw [← Finset.mul_sum, extKer_sum_one, mul_one]
    · simp
  simp_rw [h1]; simp

lemma stage2Lift_map_ret1 (R : FinDist (Word n × Word n))
    (E : FinDist ((Word n × Word n) × κ)) (i : Fin n) (hE : E.map Prod.fst = R) :
    (stage2Lift R E i).map (fun x => ((quadWord x.1 i).1, pastRet1 i x.1, x.2.1)) =
      E.map (fun x => (pairState (x.1.1 i) (x.1.2 i), pastPair i x.1, x.2)) := by
  ext ⟨s, pp, k⟩
  have hL : ((stage2Lift R E i).map (fun x => ((quadWord x.1 i).1, pastRet1 i x.1, x.2.1))).p (s, pp, k) =
      (R.map (fun p => (pairState (p.1 i) (p.2 i), pastPair i p))).p (s, pp) * extKer E i pp s k := by
    change ∑ x : Quad n × κ × κ,
        (if ((quadWord x.1 i).1, pastRet1 i x.1, x.2.1) = (s, pp, k) then (stage2Lift R E i).p x else 0) = _
    rw [Fintype.sum_prod_type]
    have hK : ∀ ω : Quad n,
        (∑ ks : κ × κ, if ((quadWord ω i).1, pastRet1 i ω, ks.1) = (s, pp, k) then (stage2Lift R E i).p (ω, ks) else 0) =
        if ((quadWord ω i).1, pastRet1 i ω) = (s, pp) then (pairResamp R).p ω * extKer E i pp s k else 0 := by
      intro ω; simp only [stage2Lift, Fintype.sum_prod_type]
      by_cases h1 : ((quadWord ω i).1, pastRet1 i ω) = (s, pp)
      · rcases Prod.mk.inj h1 with ⟨hs, hpp⟩
        simp only [hs, hpp, ↓reduceIte]
        have hstep : ∀ k₁ k₂ : κ,
            (if (s, pp, k₁) = (s, pp, k) then
              (pairResamp R).p ω * extKer E i pp s k₁ * extKer E i (pastRet2 i ω) (quadWord ω i).2 k₂
            else 0) =
            if k₁ = k then
              (pairResamp R).p ω * extKer E i pp s k * extKer E i (pastRet2 i ω) (quadWord ω i).2 k₂
            else 0 := fun k₁ k₂ => by
          by_cases hk : k₁ = k
          · subst hk; simp
          · simp [hk]
        simp_rw [hstep]
        have hcoll : ∀ k₁ : κ,
            (∑ k₂ : κ, if k₁ = k then
              (pairResamp R).p ω * extKer E i pp s k * extKer E i (pastRet2 i ω) (quadWord ω i).2 k₂ else 0) =
            if k₁ = k then (pairResamp R).p ω * extKer E i pp s k else 0 := by
          intro k₁; split_ifs
          · rw [← Finset.mul_sum, extKer_sum_one, mul_one]
          · simp
        simp_rw [hcoll]; simp
      · simp only [h1, ↓reduceIte]
        refine Finset.sum_eq_zero fun k₁ _ => Finset.sum_eq_zero fun k₂ _ => ?_
        split_ifs with heq
        · exfalso; apply h1; simp only [Prod.mk.injEq] at heq; exact Prod.ext heq.1 heq.2.1
        · rfl
    simp_rw [hK]
    have hfac : (∑ ω : Quad n, if ((quadWord ω i).1, pastRet1 i ω) = (s, pp) then
        (pairResamp R).p ω * extKer E i pp s k else 0) =
        (∑ ω : Quad n, if ((quadWord ω i).1, pastRet1 i ω) = (s, pp) then (pairResamp R).p ω else 0) *
          extKer E i pp s k := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
    rw [hfac]; congr 1
    have hm := congrArg (fun ν : FinDist (Word n × Word n) =>
      (ν.map (fun p => (pairState (p.1 i) (p.2 i), pastPair i p))).p (s, pp)) (pairResamp_map_ret1 R)
    rw [FinDist.map_comp] at hm
    exact hm
  rw [hL]
  have hMR : R.map (fun p => (pairState (p.1 i) (p.2 i), pastPair i p)) =
      E.map (fun x => (pairState (x.1.1 i) (x.1.2 i), pastPair i x.1)) := by
    rw [← hE, FinDist.map_comp]; rfl
  rw [hMR, extKer_mul_marg]
  simp only [FinDist.map]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hiff : (x.2, (pairState (x.1.1 i) (x.1.2 i), pastPair i x.1)) = (k, (s, pp)) ↔
      (pairState (x.1.1 i) (x.1.2 i), pastPair i x.1, x.2) = (s, pp, k) := by
    simp only [Prod.mk.injEq]; tauto
  exact if_congr hiff rfl rfl

lemma stage2Lift_map_ret2 (R : FinDist (Word n × Word n))
    (E : FinDist ((Word n × Word n) × κ)) (i : Fin n) (hE : E.map Prod.fst = R) :
    (stage2Lift R E i).map (fun x => ((quadWord x.1 i).2, pastRet2 i x.1, x.2.2)) =
      E.map (fun x => (pairState (x.1.1 i) (x.1.2 i), pastPair i x.1, x.2)) := by
  classical
  let e : (Quad n × κ × κ) ≃ (Quad n × κ × κ) :=
    { toFun := fun x => ((x.1.2.2.1, x.1.2.2.2, x.1.1, x.1.2.1), (x.2.2, x.2.1))
      invFun := fun x => ((x.1.2.2.1, x.1.2.2.2, x.1.1, x.1.2.1), (x.2.2, x.2.1))
      left_inv := fun ⟨⟨_, _, _, _⟩, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _, _, _⟩, ⟨_, _⟩⟩ => rfl }
  have hinv : (stage2Lift R E i).map e = stage2Lift R E i := by
    ext x; simp only [FinDist.map]
    refine (Equiv.sum_comp e.symm _).symm.trans ?_
    refine (Finset.sum_congr rfl fun y _ => by simp only [e.apply_symm_apply]; rfl).trans ?_
    refine (Finset.sum_eq_single x (fun y _ hne => by split_ifs with h; exact absurd h hne; rfl)
      (fun h => absurd (Finset.mem_univ x) h)).trans ?_
    simp only [↓reduceIte, stage2Lift, e, Equiv.coe_fn_symm_mk, pastRet1, pastRet2, quadWord]
    rw [pairResamp_swap_returns_p R x.1]; ring
  calc (stage2Lift R E i).map (fun x => ((quadWord x.1 i).2, pastRet2 i x.1, x.2.2))
      = ((stage2Lift R E i).map e).map (fun x => ((quadWord x.1 i).1, pastRet1 i x.1, x.2.1)) := by
          rw [FinDist.map_comp]; rfl
    _ = E.map (fun x => (pairState (x.1.1 i) (x.1.2 i), pastPair i x.1, x.2)) := by
          rw [hinv]; exact stage2Lift_map_ret1 R E i hE

/-- Exact conditional splitting of `(K₁, K₂)` given `(quadWord_i, pastQuad_i)`. -/
lemma stage2Lift_Hcond_K_given_quad (R : FinDist (Word n × Word n))
    (E : FinDist ((Word n × Word n) × κ)) (i : Fin n) (hE : E.map Prod.fst = R) :
    (stage2Lift R E i).Hcond (fun x => x.2) (fun x => (quadWord x.1 i, pastQuad i x.1)) =
      2 * E.Hcond Prod.snd (fun x => (pairState (x.1.1 i) (x.1.2 i), pastPair i x.1)) := by
  rw [FinDist.Hcond_eq_sum_condDist]
  have hmarg : ∀ p : Fin 4 × Fin 4, ∀ f : Fin n → Fin 4 × Fin 4,
      ((stage2Lift R E i).map (fun x => (quadWord x.1 i, pastQuad i x.1))).p (p, f) =
        ((pairResamp R).map (fun ω => (quadWord ω i, pastQuad i ω))).p (p, f) := by
    intro p f
    have := congrArg (fun ν : FinDist (Quad n) => (ν.map (fun ω => (quadWord ω i, pastQuad i ω))).p (p, f))
      (stage2Lift_map_quad R E i)
    rw [FinDist.map_comp] at this; exact this
  let hker : Word n × Word n → Fin 4 → FinDist κ := fun pp s =>
    { p := extKer E i pp s, nonneg := extKer_nonneg E i pp s, sum_eq_one := extKer_sum_one E i pp s }
  have hcond_prod : ∀ p f (h : 0 < ((stage2Lift R E i).map (fun x => (quadWord x.1 i, pastQuad i x.1))).p (p, f)),
      FinDist.condDist (stage2Lift R E i) (fun x => x.2) (fun x => (quadWord x.1 i, pastQuad i x.1)) (p, f) h =
      (hker ((extractPasts i f).1, (extractPasts i f).2.1) p.1).prod
        (hker ((extractPasts i f).2.2.1, (extractPasts i f).2.2.2) p.2) := by
    intro p f h; ext ⟨k₁, k₂⟩
    simp only [FinDist.condDist, FinDist.prod, hker]
    have hnum : ((stage2Lift R E i).map (fun x => (x.2, (quadWord x.1 i, pastQuad i x.1)))).p ((k₁, k₂), (p, f)) =
        ((stage2Lift R E i).map (fun x => (quadWord x.1 i, pastQuad i x.1))).p (p, f) *
          (extKer E i ((extractPasts i f).1, (extractPasts i f).2.1) p.1 k₁ *
           extKer E i ((extractPasts i f).2.2.1, (extractPasts i f).2.2.2) p.2 k₂) := by
      rw [hmarg p f]; simp only [FinDist.map, stage2Lift, Finset.sum_mul]; rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ω _ => ?_
      have hcoll : ∑ ks : κ × κ,
          (if (ks, (quadWord ω i, pastQuad i ω)) = ((k₁, k₂), (p, f)) then
            (pairResamp R).p ω * extKer E i (pastRet1 i ω) (quadWord ω i).1 ks.1 *
              extKer E i (pastRet2 i ω) (quadWord ω i).2 ks.2 else 0) =
          if (quadWord ω i, pastQuad i ω) = (p, f) then
            (pairResamp R).p ω * extKer E i (pastRet1 i ω) (quadWord ω i).1 k₁ *
              extKer E i (pastRet2 i ω) (quadWord ω i).2 k₂ else 0 := by
        have hstep : ∀ ks : κ × κ,
            (if (ks, (quadWord ω i, pastQuad i ω)) = ((k₁, k₂), (p, f)) then
              (pairResamp R).p ω * extKer E i (pastRet1 i ω) (quadWord ω i).1 ks.1 *
                extKer E i (pastRet2 i ω) (quadWord ω i).2 ks.2 else 0) =
            if ks = (k₁, k₂) then
              if (quadWord ω i, pastQuad i ω) = (p, f) then
                (pairResamp R).p ω * extKer E i (pastRet1 i ω) (quadWord ω i).1 k₁ *
                  extKer E i (pastRet2 i ω) (quadWord ω i).2 k₂ else 0 else 0 := by
          intro ks; by_cases hk : ks = (k₁, k₂)
          · subst hk; simp
          · simp [hk]
        simp_rw [hstep]; simp
      rw [hcoll]
      by_cases hpf : (quadWord ω i, pastQuad i ω) = (p, f)
      · simp only [hpf, ↓reduceIte]
        have hp_eq : quadWord ω i = p := (Prod.mk.inj hpf).1
        have hf_eq : pastQuad i ω = f := (Prod.mk.inj hpf).2
        have hr1 : pastRet1 i ω = ((extractPasts i f).1, (extractPasts i f).2.1) := by
          rw [← hf_eq]; exact pastRet1_from_pastQuad i ω
        have hr2 : pastRet2 i ω = ((extractPasts i f).2.2.1, (extractPasts i f).2.2.2) := by
          rw [← hf_eq]; exact pastRet2_from_pastQuad i ω
        rw [hp_eq, hr1, hr2]; ring
      · simp [hpf]
    rw [hnum, mul_div_cancel_left₀ _ h.ne']
  have hsum_ent : ∑ pf : (Fin 4 × Fin 4) × (Fin n → Fin 4 × Fin 4),
      (if h : 0 < ((stage2Lift R E i).map (fun x => (quadWord x.1 i, pastQuad i x.1))).p pf then
        ((stage2Lift R E i).map (fun x => (quadWord x.1 i, pastQuad i x.1))).p pf *
          (FinDist.condDist (stage2Lift R E i) (fun x => x.2)
            (fun x => (quadWord x.1 i, pastQuad i x.1)) pf h).ent
      else 0) =
      ∑ ω : Quad n, (pairResamp R).p ω *
        ((hker (pastRet1 i ω) (quadWord ω i).1).ent + (hker (pastRet2 i ω) (quadWord ω i).2).ent) := by
    have hstep : ∀ pf : (Fin 4 × Fin 4) × (Fin n → Fin 4 × Fin 4),
        (if h : 0 < ((stage2Lift R E i).map (fun x => (quadWord x.1 i, pastQuad i x.1))).p pf then
          ((stage2Lift R E i).map (fun x => (quadWord x.1 i, pastQuad i x.1))).p pf *
            (FinDist.condDist (stage2Lift R E i) (fun x => x.2)
              (fun x => (quadWord x.1 i, pastQuad i x.1)) pf h).ent
        else 0) =
        ((pairResamp R).map (fun ω => (quadWord ω i, pastQuad i ω))).p pf *
          ((hker ((extractPasts i pf.2).1, (extractPasts i pf.2).2.1) pf.1.1).ent +
           (hker ((extractPasts i pf.2).2.2.1, (extractPasts i pf.2).2.2.2) pf.1.2).ent) := by
      intro ⟨p, f⟩
      by_cases h : 0 < ((stage2Lift R E i).map (fun x => (quadWord x.1 i, pastQuad i x.1))).p (p, f)
      · simp only [h, ↓reduceDIte]; rw [hcond_prod p f h, hmarg p f, FinDist.ent_prod]
      · simp only [h, ↓reduceDIte]
        have h0 : ((pairResamp R).map (fun ω => (quadWord ω i, pastQuad i ω))).p (p, f) = 0 := by
          rw [← hmarg p f]; exact le_antisymm (le_of_not_gt h) ((FinDist.map _ _).nonneg _)
        rw [h0, zero_mul]
    simp_rw [hstep]; rw [FinDist.sum_map_mul]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← pastRet1_from_pastQuad i ω, ← pastRet2_from_pastQuad i ω]
  rw [hsum_ent]
  have hsingle : ∀ (ret : Quad n → Word n × Word n), (pairResamp R).map ret = R →
      ∑ ω : Quad n, (pairResamp R).p ω * (hker (pastPair i (ret ω)) (pairState ((ret ω).1 i) ((ret ω).2 i))).ent =
        E.Hcond Prod.snd (fun x => (pairState (x.1.1 i) (x.1.2 i), pastPair i x.1)) := by
    intro ret hret
    have h1 : ∑ ω : Quad n, (pairResamp R).p ω *
          (hker (pastPair i (ret ω)) (pairState ((ret ω).1 i) ((ret ω).2 i))).ent =
        ∑ p : Word n × Word n, R.p p * (hker (pastPair i p) (pairState (p.1 i) (p.2 i))).ent := by
      have hm := (FinDist.sum_map_mul (pairResamp R) ret
        (fun p => (hker (pastPair i p) (pairState (p.1 i) (p.2 i))).ent)).symm
      rwa [hret] at hm
    have h2 : ∑ p : Word n × Word n, R.p p * (hker (pastPair i p) (pairState (p.1 i) (p.2 i))).ent =
        ∑ sp : Fin 4 × (Word n × Word n),
          (E.map (fun x => (pairState (x.1.1 i) (x.1.2 i), pastPair i x.1))).p sp * (hker sp.2 sp.1).ent := by
      rw [← hE, FinDist.sum_map_mul]
      exact (FinDist.sum_map_mul E (fun x => (pairState (x.1.1 i) (x.1.2 i), pastPair i x.1))
        (fun sp => (hker sp.2 sp.1).ent)).symm
    rw [h1, h2, FinDist.Hcond_eq_sum_condDist]
    refine Finset.sum_congr rfl fun ⟨s, pp⟩ _ => ?_
    by_cases hM : 0 < (E.map (fun x => (pairState (x.1.1 i) (x.1.2 i), pastPair i x.1))).p (s, pp)
    · simp only [hM, ↓reduceDIte]; congr 1
      have hcd : FinDist.condDist E Prod.snd (fun x => (pairState (x.1.1 i) (x.1.2 i), pastPair i x.1)) (s, pp) hM =
          hker pp s := by
        ext k; simp only [FinDist.condDist, hker, extKer, hM, ↓reduceIte]
      rw [hcd]
    · simp only [hM, ↓reduceDIte]
      have h0 : (E.map (fun x => (pairState (x.1.1 i) (x.1.2 i), pastPair i x.1))).p (s, pp) = 0 :=
        le_antisymm (le_of_not_gt hM) ((FinDist.map _ _).nonneg _)
      rw [h0, zero_mul]
  simp_rw [mul_add, Finset.sum_add_distrib]
  have hr1 := hsingle (fun ω => (ω.1, ω.2.1)) (pairResamp_map_ret1 R)
  have hr2 := hsingle (fun ω => (ω.2.2.1, ω.2.2.2)) (pairResamp_map_ret2 R)
  change (∑ ω, (pairResamp R).p ω * (hker (pastRet1 i ω) (quadWord ω i).1).ent) +
         (∑ ω, (pairResamp R).p ω * (hker (pastRet2 i ω) (quadWord ω i).2).ent) = _
  change (∑ ω, (pairResamp R).p ω * (hker (pastRet1 i ω) (quadWord ω i).1).ent) = _ at hr1
  change (∑ ω, (pairResamp R).p ω * (hker (pastRet2 i ω) (quadWord ω i).2).ent) = _ at hr2
  linarith

/-- **Equation (7): Parametric Stage-2 History-Transfer Bound**.
For ANY extension `E` of `R` where `K` determines `pastPair i P` and ANY collection of
nonnegative vectors `u k` satisfying `TableBound_support (u k₁) (u k₂)`,
`2 * (H_E(P_i | K) + E_E[log(u K P_i)]) ≤ L2_site R i`. -/
theorem stage2_history_transfer_bound (R : FinDist (Word n × Word n))
    (E : FinDist ((Word n × Word n) × κ)) (i : Fin n)
    (hE_marg : E.map Prod.fst = R)
    (detPast : κ → Word n × Word n)
    (hE_det : ∀ x, 0 < E.p x → detPast x.2 = pastPair i x.1)
    (u : κ → Fin 4 → ℝ)
    (hu_tbl : ∀ k₁ k₂ : κ, TableBound_support (u k₁) (u k₂))
    (hu_supp : ∀ x, 0 < E.p x → 0 < u x.2 (pairState (x.1.1 i) (x.1.2 i))) :
    2 * (E.Hcond (fun x => pairState (x.1.1 i) (x.1.2 i)) Prod.snd +
      ∑ x : (Word n × Word n) × κ,
        if E.p x = 0 then 0 else E.p x * Real.log (u x.2 (pairState (x.1.1 i) (x.1.2 i)))) ≤
    L2_site R i := by
  set D2 := stage2Lift R E i
  let cond : Quad n × κ × κ → (Fin n → Fin 4 × Fin 4) × κ × κ := fun x => (pastQuad i x.1, x.2)
  let w2' : ℝ := (1 / 4 : ℝ) * ∑ m : Fin 4,
    D2.Hcond (fun x => crossBit m (quadWord x.1 i).1 (quadWord x.1 i).2) cond
  let j2' : ℝ := D2.Hcond (fun x => quadWord x.1 i) cond
  -- Step 1: `w2' ≤ wR_site R i` (conditioning reduces entropy).
  have hw_ge : w2' ≤ wR_site R i := by
    unfold w2' wR_site
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => ?_) (by norm_num)
    have hpush : (pairResamp R).Hcond (fun ω => crossBit m (quadWord ω i).1 (quadWord ω i).2) (pastQuad i) =
        D2.Hcond (fun x => crossBit m (quadWord x.1 i).1 (quadWord x.1 i).2) (fun x => pastQuad i x.1) := by
      rw [← stage2Lift_map_quad R E i, FinDist.Hcond_map]; rfl
    rw [hpush]
    exact FinDist.Hcond_le_Hcond_comp D2 (fun x => crossBit m (quadWord x.1 i).1 (quadWord x.1 i).2) cond Prod.fst
  -- Step 2: `jR_site R i - j2' ≤ 2 * (hR_site R i - E.Hcond (pairState_i) Prod.snd)`.
  have hj_gap : jR_site R i - j2' ≤
      2 * (hR_site R i - E.Hcond (fun x => pairState (x.1.1 i) (x.1.2 i)) Prod.snd) := by
    have hj_lift : jR_site R i = D2.Hcond (fun x => quadWord x.1 i) (fun x => pastQuad i x.1) := by
      unfold jR_site; rw [← stage2Lift_map_quad R E i, FinDist.Hcond_map]; rfl
    have hmi : D2.Hcond (fun x => quadWord x.1 i) (fun x => pastQuad i x.1) - j2' =
        D2.Hcond (fun x => x.2) (fun x => pastQuad i x.1) -
        D2.Hcond (fun x => x.2) (fun x => (quadWord x.1 i, pastQuad i x.1)) := by
      unfold j2' cond FinDist.Hcond
      have heq1 : D2.H (fun x => (quadWord x.1 i, (pastQuad i x.1, x.2))) =
          D2.H (fun x => (x.2, (quadWord x.1 i, pastQuad i x.1))) := by
        let e : ((Fin 4 × Fin 4) × ((Fin n → Fin 4 × Fin 4) × κ × κ)) ≃
                ((κ × κ) × ((Fin 4 × Fin 4) × (Fin n → Fin 4 × Fin 4))) :=
          { toFun := fun p => (p.2.2, (p.1, p.2.1)), invFun := fun q => (q.2.1, (q.2.2, q.1))
            left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl, right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
        exact (FinDist.H_eq_of_equiv D2 _ e).symm
      have heq2 : D2.H (fun x => (pastQuad i x.1, x.2)) = D2.H (fun x => (x.2, pastQuad i x.1)) :=
        FinDist.H_swap D2 _ _
      rw [heq1, heq2]; ring
    have hsub : D2.Hcond (fun x => x.2) (fun x => pastQuad i x.1) ≤
        D2.Hcond (fun x => x.2.1) (fun x => pastQuad i x.1) +
        D2.Hcond (fun x => x.2.2) (fun x => pastQuad i x.1) :=
      FinDist.Hcond_pair_le D2 (fun x => x.2.1) (fun x => x.2.2) (fun x => pastQuad i x.1)
    have hd1 : D2.Hcond (fun x => x.2.1) (fun x => pastQuad i x.1) ≤
        E.Hcond Prod.snd (fun x => pastPair i x.1) := by
      have hdrop := FinDist.Hcond_le_Hcond_comp D2 (fun x => x.2.1) (fun x => pastQuad i x.1)
        (fun f => ((extractPasts i f).1, (extractPasts i f).2.1))
      have hcomp : (fun x : Quad n × κ × κ => ((extractPasts i (pastQuad i x.1)).1, (extractPasts i (pastQuad i x.1)).2.1)) =
          fun x => pastRet1 i x.1 := funext fun x => (pastRet1_from_pastQuad i x.1).symm
      rw [hcomp] at hdrop
      have hpush : D2.Hcond (fun x => x.2.1) (fun x => pastRet1 i x.1) =
          E.Hcond Prod.snd (fun x => pastPair i x.1) := by
        have hm1 := congrArg (fun ν : FinDist (Fin 4 × (Word n × Word n) × κ) =>
          ν.Hcond (fun q => q.2.2) (fun q => q.2.1)) (stage2Lift_map_ret1 R E i hE_marg)
        rw [FinDist.Hcond_map, FinDist.Hcond_map] at hm1
        exact hm1
      linarith
    have hd2 : D2.Hcond (fun x => x.2.2) (fun x => pastQuad i x.1) ≤
        E.Hcond Prod.snd (fun x => pastPair i x.1) := by
      have hdrop := FinDist.Hcond_le_Hcond_comp D2 (fun x => x.2.2) (fun x => pastQuad i x.1)
        (fun f => ((extractPasts i f).2.2.1, (extractPasts i f).2.2.2))
      have hcomp : (fun x : Quad n × κ × κ => ((extractPasts i (pastQuad i x.1)).2.2.1, (extractPasts i (pastQuad i x.1)).2.2.2)) =
          fun x => pastRet2 i x.1 := funext fun x => (pastRet2_from_pastQuad i x.1).symm
      rw [hcomp] at hdrop
      have hpush : D2.Hcond (fun x => x.2.2) (fun x => pastRet2 i x.1) =
          E.Hcond Prod.snd (fun x => pastPair i x.1) := by
        have hm2 := congrArg (fun ν : FinDist (Fin 4 × (Word n × Word n) × κ) =>
          ν.Hcond (fun q => q.2.2) (fun q => q.2.1)) (stage2Lift_map_ret2 R E i hE_marg)
        rw [FinDist.Hcond_map, FinDist.Hcond_map] at hm2
        exact hm2
      linarith
    have hE_mi : E.Hcond Prod.snd (fun x => pastPair i x.1) -
        E.Hcond Prod.snd (fun x => (pairState (x.1.1 i) (x.1.2 i), pastPair i x.1)) =
        hR_site R i - E.Hcond (fun x => pairState (x.1.1 i) (x.1.2 i)) Prod.snd := by
      have hhR : E.Hcond (fun x => pairState (x.1.1 i) (x.1.2 i)) (fun x => pastPair i x.1) = hR_site R i := by
        unfold hR_site; rw [← hE_marg, FinDist.Hcond_map]; rfl
      have hdet_ent : E.Hcond (fun x => pairState (x.1.1 i) (x.1.2 i)) (fun x => (pastPair i x.1, x.2)) =
          E.Hcond (fun x => pairState (x.1.1 i) (x.1.2 i)) Prod.snd := by
        have hmap_eq : ∀ {α : Type} [Fintype α] [DecidableEq α] (g₁ g₂ : (Word n × Word n) × κ → α),
            (∀ x, 0 < E.p x → g₁ x = g₂ x) → E.map g₁ = E.map g₂ := by
          intro α _ _ g₁ g₂ h; ext a; simp only [FinDist.map]
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hp : E.p x = 0
          · simp [hp]
          · rw [h x (lt_of_le_of_ne (E.nonneg x) (Ne.symm hp))]
        have hm1 : E.map (fun x => (pairState (x.1.1 i) (x.1.2 i), (pastPair i x.1, x.2))) =
            E.map (fun x => (pairState (x.1.1 i) (x.1.2 i), (detPast x.2, x.2))) :=
          hmap_eq _ _ (fun x hx => by simp [hE_det x hx])
        have hm2 : E.map (fun x => (pastPair i x.1, x.2)) = E.map (fun x => (detPast x.2, x.2)) :=
          hmap_eq _ _ (fun x hx => by simp [hE_det x hx])
        have hinj1 : Function.Injective (fun p : Fin 4 × κ => (p.1, (detPast p.2, p.2))) := by
          intro ⟨s1, k1⟩ ⟨s2, k2⟩ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.2
        have hinj2 : Function.Injective (fun k : κ => (detPast k, k)) := by
          intro k1 k2 h; exact (Prod.mk.inj h).2
        unfold FinDist.Hcond FinDist.H
        dsimp only
        rw [hm1, hm2]
        have he1 : (E.map (fun x => (pairState (x.1.1 i) (x.1.2 i), (detPast x.2, x.2)))).ent =
            (E.map (fun x => (pairState (x.1.1 i) (x.1.2 i), x.2))).ent := by
          have hcomp : E.map (fun x => (pairState (x.1.1 i) (x.1.2 i), (detPast x.2, x.2))) =
              (E.map (fun x => (pairState (x.1.1 i) (x.1.2 i), x.2))).map (fun p => (p.1, (detPast p.2, p.2))) := by
            rw [FinDist.map_comp]; rfl
          rw [hcomp]; exact FinDist.ent_map_of_injective _ hinj1
        have he2 : (E.map (fun x => (detPast x.2, x.2))).ent = (E.map Prod.snd).ent := by
          have hcomp : E.map (fun x => (detPast x.2, x.2)) = (E.map Prod.snd).map (fun k => (detPast k, k)) := by
            rw [FinDist.map_comp]; rfl
          rw [hcomp]; exact FinDist.ent_map_of_injective _ hinj2
        rw [he1, he2]
      rw [← hhR, ← hdet_ent]
      unfold FinDist.Hcond
      have h1 : E.H (fun x => (x.2, pastPair i x.1)) = E.H (fun x => (pastPair i x.1, x.2)) :=
        FinDist.H_swap E _ _
      have h2 : E.H (fun x => (x.2, (pairState (x.1.1 i) (x.1.2 i), pastPair i x.1))) =
          E.H (fun x => (pairState (x.1.1 i) (x.1.2 i), (pastPair i x.1, x.2))) := by
        let e : (κ × (Fin 4 × (Word n × Word n))) ≃ (Fin 4 × ((Word n × Word n) × κ)) :=
          { toFun := fun p => (p.2.1, (p.2.2, p.1)), invFun := fun q => (q.2.2, (q.1, q.2.1))
            left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl, right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
        exact (FinDist.H_eq_of_equiv E _ e).symm
      rw [h1, h2]; ring
    rw [hj_lift, hmi, stage2Lift_Hcond_K_given_quad R E i hE_marg]
    linarith
  -- Step 3: Fiberwise application of `hu_tbl` gives `2 * E_E[log(u K s)] ≤ w2' - j2'`.
  have hwj_ge :
      ∑ x : Quad n × κ × κ,
        (if D2.p x = 0 then 0 else D2.p x * Real.log (u x.2.1 (quadWord x.1 i).1 * u x.2.2 (quadWord x.1 i).2)) ≤
      w2' - j2' := by
    have hw2'_fib : w2' = ∑ fk, if hfk : 0 < (D2.map cond).p fk then
        (D2.map cond).p fk * W_table (FinDist.condDist D2 (fun x => quadWord x.1 i) cond fk hfk)
      else 0 := by
      unfold w2' W_table
      have hm_eq : ∀ m : Fin 4,
          D2.Hcond (fun x => crossBit m (quadWord x.1 i).1 (quadWord x.1 i).2) cond =
          ∑ fk, if hfk : 0 < (D2.map cond).p fk then
            (D2.map cond).p fk *
              (FinDist.condDist D2 (fun x => quadWord x.1 i) cond fk hfk).H (fun p => crossBit m p.1 p.2)
          else 0 := by
        intro m
        rw [FinDist.Hcond_eq_sum_condDist]
        refine Finset.sum_congr rfl fun fk _ => ?_
        split_ifs with hfk
        · congr 1; unfold FinDist.H; congr 1
          exact (condDist_map_eq D2 (fun x => quadWord x.1 i) cond (fun p => crossBit m p.1 p.2) fk hfk).symm
        · rfl
      simp_rw [hm_eq]; rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun fk _ => ?_
      split_ifs with hfk
      · rw [← Finset.mul_sum]; ring
      · simp
    have hj2'_fib : j2' = ∑ fk, if hfk : 0 < (D2.map cond).p fk then
        (D2.map cond).p fk * (FinDist.condDist D2 (fun x => quadWord x.1 i) cond fk hfk).ent
      else 0 := FinDist.Hcond_eq_sum_condDist _ _ _
    have hL_fib : ∑ x : Quad n × κ × κ,
        (if D2.p x = 0 then 0 else D2.p x * Real.log (u x.2.1 (quadWord x.1 i).1 * u x.2.2 (quadWord x.1 i).2)) =
        ∑ fk, if hfk : 0 < (D2.map cond).p fk then
          (D2.map cond).p fk *
            ∑ p : Fin 4 × Fin 4,
              if (FinDist.condDist D2 (fun x => quadWord x.1 i) cond fk hfk).p p = 0 then 0
              else (FinDist.condDist D2 (fun x => quadWord x.1 i) cond fk hfk).p p *
                Real.log (u fk.2.1 p.1 * u fk.2.2 p.2)
        else 0 := by
      have hterm : ∀ fk,
          (if hfk : 0 < (D2.map cond).p fk then
            (D2.map cond).p fk *
              ∑ p : Fin 4 × Fin 4,
                if (FinDist.condDist D2 (fun x => quadWord x.1 i) cond fk hfk).p p = 0 then 0
                else (FinDist.condDist D2 (fun x => quadWord x.1 i) cond fk hfk).p p *
                  Real.log (u fk.2.1 p.1 * u fk.2.2 p.2)
          else 0) =
          ∑ p : Fin 4 × Fin 4,
            if (D2.map (fun x => (quadWord x.1 i, cond x))).p (p, fk) = 0 then 0
            else (D2.map (fun x => (quadWord x.1 i, cond x))).p (p, fk) * Real.log (u fk.2.1 p.1 * u fk.2.2 p.2) := by
        intro fk
        by_cases hfk : 0 < (D2.map cond).p fk
        · simp only [hfk, ↓reduceDIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          simp only [FinDist.condDist]
          by_cases hnum : (D2.map (fun x => (quadWord x.1 i, cond x))).p (p, fk) = 0
          · simp [hnum]
          · have hdiv : (D2.map (fun x => (quadWord x.1 i, cond x))).p (p, fk) / (D2.map cond).p fk ≠ 0 :=
              div_ne_zero hnum hfk.ne'
            simp only [hnum, hdiv, ↓reduceIte]
            rw [← mul_assoc, mul_div_cancel₀ _ hfk.ne']
        · simp only [hfk, ↓reduceDIte]
          have h0 : (D2.map cond).p fk = 0 := le_antisymm (le_of_not_gt hfk) ((D2.map cond).nonneg fk)
          symm; refine Finset.sum_eq_zero fun p _ => ?_
          have hp0 : (D2.map (fun x => (quadWord x.1 i, cond x))).p (p, fk) = 0 := by
            have hle : (D2.map (fun x => (quadWord x.1 i, cond x))).p (p, fk) ≤ (D2.map cond).p fk := by
              simp only [FinDist.map]; refine Finset.sum_le_sum fun x _ => ?_
              split_ifs with h1 h2
              · exact le_rfl
              · exact absurd (Prod.mk.inj h1).2 h2
              · exact D2.nonneg x
              · exact le_rfl
            linarith [(D2.map (fun x => (quadWord x.1 i, cond x))).nonneg (p, fk)]
          simp [hp0]
      simp_rw [hterm]
      rw [Finset.sum_comm, ← Fintype.sum_prod_type']
      have hite_drop : ∀ q : (Fin 4 × Fin 4) × ((Fin n → Fin 4 × Fin 4) × κ × κ),
          (if (D2.map (fun x => (quadWord x.1 i, cond x))).p q = 0 then 0
           else (D2.map (fun x => (quadWord x.1 i, cond x))).p q * Real.log (u q.2.2.1 q.1.1 * u q.2.2.2 q.1.2)) =
          (D2.map (fun x => (quadWord x.1 i, cond x))).p q * Real.log (u q.2.2.1 q.1.1 * u q.2.2.2 q.1.2) := by
        intro q; by_cases h : (D2.map (fun x => (quadWord x.1 i, cond x))).p q = 0 <;> simp [h]
      simp_rw [hite_drop, FinDist.sum_map_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h : D2.p x = 0 <;> simp [h, cond]
    rw [hw2'_fib, hj2'_fib, hL_fib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun fk _ => ?_
    split_ifs with hfk
    · rw [← mul_sub]
      refine mul_le_mul_of_nonneg_left (hu_tbl fk.2.1 fk.2.2 _ ?_ ?_) hfk.le
      · intro p hnc; simp only [FinDist.condDist]
        have hnum0 : (D2.map (fun x => (quadWord x.1 i, cond x))).p (p, fk) = 0 := by
          simp only [FinDist.map]; refine Finset.sum_eq_zero fun x _ => ?_
          split_ifs with heq
          · by_contra hne
            have hpos : 0 < D2.p x := lt_of_le_of_ne (D2.nonneg x) (Ne.symm hne)
            have hr_pos : 0 < (pairResamp R).p x.1 := by
              by_contra hle
              have hr0 : (pairResamp R).p x.1 = 0 := le_antisymm (le_of_not_gt hle) ((pairResamp R).nonneg x.1)
              simp only [D2, stage2Lift, hr0, zero_mul] at hpos; exact lt_irrefl 0 hpos
            have hc := (isCompat_pairState (x.1.1 i) (x.1.2.1 i) (x.1.2.2.1 i) (x.1.2.2.2 i)).mpr
              (congrFun (pairResamp_support_compat R hr_pos) i)
            change isCompat (quadWord x.1 i).1 (quadWord x.1 i).2 = true at hc
            rw [(Prod.mk.inj heq).1, hnc] at hc; exact Bool.false_ne_true hc
          · rfl
        rw [hnum0, zero_div]
      · intro p hJp
        have hnum_pos : 0 < (D2.map (fun x => (quadWord x.1 i, cond x))).p (p, fk) := by
          simp only [FinDist.condDist] at hJp
          exact (div_pos_iff_of_pos_right hfk).mp hJp
        have hex : ∃ x : Quad n × κ × κ, (quadWord x.1 i, cond x) = (p, fk) ∧ 0 < D2.p x := by
          by_contra hnone; push Not at hnone
          have h0 : (D2.map (fun x => (quadWord x.1 i, cond x))).p (p, fk) = 0 := by
            simp only [FinDist.map]; refine Finset.sum_eq_zero fun x _ => ?_
            split_ifs with heq
            · exact le_antisymm (hnone x heq) (D2.nonneg x)
            · rfl
          linarith
        rcases hex with ⟨x, hxeq, hxpos⟩
        have hpx : quadWord x.1 i = p := (Prod.mk.inj hxeq).1
        have hkx : x.2 = fk.2 := (Prod.mk.inj (Prod.mk.inj hxeq).2).2
        constructor
        · -- Return 1 support positivity via `stage2Lift_map_ret1`!
          have hm1_pos : 0 < (D2.map (fun y => ((quadWord y.1 i).1, pastRet1 i y.1, y.2.1))).p
              (p.1, pastRet1 i x.1, fk.2.1) := by
            have hle : D2.p x ≤ (D2.map (fun y => ((quadWord y.1 i).1, pastRet1 i y.1, y.2.1))).p
                (p.1, pastRet1 i x.1, fk.2.1) := by
              simp only [FinDist.map]
              calc D2.p x = (if ((quadWord x.1 i).1, pastRet1 i x.1, x.2.1) = (p.1, pastRet1 i x.1, fk.2.1) then D2.p x else 0) := by
                    simp [hpx, hkx]
                _ ≤ _ := Finset.single_le_sum
                    (f := fun y => if ((quadWord y.1 i).1, pastRet1 i y.1, y.2.1) = (p.1, pastRet1 i x.1, fk.2.1) then D2.p y else 0)
                    (fun y _ => by split_ifs; exact D2.nonneg y; exact le_rfl) (Finset.mem_univ x)
            linarith
          rw [stage2Lift_map_ret1 R E i hE_marg] at hm1_pos
          have hexE : ∃ y : (Word n × Word n) × κ,
              (pairState (y.1.1 i) (y.1.2 i), pastPair i y.1, y.2) = (p.1, pastRet1 i x.1, fk.2.1) ∧ 0 < E.p y := by
            by_contra hnone; push Not at hnone
            have h0 : (E.map (fun y => (pairState (y.1.1 i) (y.1.2 i), pastPair i y.1, y.2))).p
                (p.1, pastRet1 i x.1, fk.2.1) = 0 := by
              simp only [FinDist.map]; refine Finset.sum_eq_zero fun y _ => ?_
              split_ifs with heq
              · exact le_antisymm (hnone y heq) (E.nonneg y)
              · rfl
            linarith
          rcases hexE with ⟨y, hyeq, hypos⟩
          have hy1 : pairState (y.1.1 i) (y.1.2 i) = p.1 := (Prod.mk.inj hyeq).1
          have hy2 : y.2 = fk.2.1 := (Prod.mk.inj (Prod.mk.inj hyeq).2).2
          simpa [hy1, hy2] using hu_supp y hypos
        · -- Return 2 support positivity via `stage2Lift_map_ret2`!
          have hm2_pos : 0 < (D2.map (fun y => ((quadWord y.1 i).2, pastRet2 i y.1, y.2.2))).p
              (p.2, pastRet2 i x.1, fk.2.2) := by
            have hle : D2.p x ≤ (D2.map (fun y => ((quadWord y.1 i).2, pastRet2 i y.1, y.2.2))).p
                (p.2, pastRet2 i x.1, fk.2.2) := by
              simp only [FinDist.map]
              calc D2.p x = (if ((quadWord x.1 i).2, pastRet2 i x.1, x.2.2) = (p.2, pastRet2 i x.1, fk.2.2) then D2.p x else 0) := by
                    simp [hpx, hkx]
                _ ≤ _ := Finset.single_le_sum
                    (f := fun y => if ((quadWord y.1 i).2, pastRet2 i y.1, y.2.2) = (p.2, pastRet2 i x.1, fk.2.2) then D2.p y else 0)
                    (fun y _ => by split_ifs; exact D2.nonneg y; exact le_rfl) (Finset.mem_univ x)
            linarith
          rw [stage2Lift_map_ret2 R E i hE_marg] at hm2_pos
          have hexE : ∃ y : (Word n × Word n) × κ,
              (pairState (y.1.1 i) (y.1.2 i), pastPair i y.1, y.2) = (p.2, pastRet2 i x.1, fk.2.2) ∧ 0 < E.p y := by
            by_contra hnone; push Not at hnone
            have h0 : (E.map (fun y => (pairState (y.1.1 i) (y.1.2 i), pastPair i y.1, y.2))).p
                (p.2, pastRet2 i x.1, fk.2.2) = 0 := by
              simp only [FinDist.map]; refine Finset.sum_eq_zero fun y _ => ?_
              split_ifs with heq
              · exact le_antisymm (hnone y heq) (E.nonneg y)
              · rfl
            linarith
          rcases hexE with ⟨y, hyeq, hypos⟩
          have hy1 : pairState (y.1.1 i) (y.1.2 i) = p.2 := (Prod.mk.inj hyeq).1
          have hy2 : y.2 = fk.2.2 := (Prod.mk.inj (Prod.mk.inj hyeq).2).2
          simpa [hy1, hy2] using hu_supp y hypos
    · simp
  -- Step 4: Evaluate the LHS log expectation as `2 * E_E[log(u K s)]`.
  have hlog_eval :
      ∑ x : Quad n × κ × κ,
        (if D2.p x = 0 then 0 else D2.p x * Real.log (u x.2.1 (quadWord x.1 i).1 * u x.2.2 (quadWord x.1 i).2)) =
      2 * ∑ x : (Word n × Word n) × κ,
        if E.p x = 0 then 0 else E.p x * Real.log (u x.2 (pairState (x.1.1 i) (x.1.2 i))) := by
    have hsplit : ∀ x : Quad n × κ × κ,
        (if D2.p x = 0 then 0 else D2.p x * Real.log (u x.2.1 (quadWord x.1 i).1 * u x.2.2 (quadWord x.1 i).2)) =
        D2.p x * Real.log (u x.2.1 (quadWord x.1 i).1) + D2.p x * Real.log (u x.2.2 (quadWord x.1 i).2) := by
      intro x
      by_cases hx : D2.p x = 0
      · simp [hx]
      · have hxpos : 0 < D2.p x := lt_of_le_of_ne (D2.nonneg x) (Ne.symm hx)
        have hpos1 : 0 < u x.2.1 (quadWord x.1 i).1 := by
          have hm1 : 0 < (D2.map (fun y => ((quadWord y.1 i).1, pastRet1 i y.1, y.2.1))).p
              ((quadWord x.1 i).1, pastRet1 i x.1, x.2.1) := by
            have hle : D2.p x ≤ (D2.map (fun y => ((quadWord y.1 i).1, pastRet1 i y.1, y.2.1))).p
                ((quadWord x.1 i).1, pastRet1 i x.1, x.2.1) := by
              simp only [FinDist.map]
              calc D2.p x = (if ((quadWord x.1 i).1, pastRet1 i x.1, x.2.1) = ((quadWord x.1 i).1, pastRet1 i x.1, x.2.1) then D2.p x else 0) := by simp
                _ ≤ _ := Finset.single_le_sum
                  (f := fun y => if ((quadWord y.1 i).1, pastRet1 i y.1, y.2.1) = ((quadWord x.1 i).1, pastRet1 i x.1, x.2.1) then D2.p y else 0)
                  (fun y _ => by split_ifs; exact D2.nonneg y; exact le_rfl) (Finset.mem_univ x)
            linarith
          rw [stage2Lift_map_ret1 R E i hE_marg] at hm1
          have hex : ∃ y, (pairState (y.1.1 i) (y.1.2 i), pastPair i y.1, y.2) = ((quadWord x.1 i).1, pastRet1 i x.1, x.2.1) ∧ 0 < E.p y := by
            by_contra hn; push Not at hn
            have h0 : (E.map (fun y => (pairState (y.1.1 i) (y.1.2 i), pastPair i y.1, y.2))).p
                ((quadWord x.1 i).1, pastRet1 i x.1, x.2.1) = 0 := by
              simp only [FinDist.map]; refine Finset.sum_eq_zero fun y _ => ?_
              split_ifs with h; exact le_antisymm (hn y h) (E.nonneg y); rfl
            linarith
          rcases hex with ⟨y, hy, hyp⟩
          have hs := (Prod.mk.inj hy).1; have hk := (Prod.mk.inj (Prod.mk.inj hy).2).2
          simpa [hs, hk] using hu_supp y hyp
        have hpos2 : 0 < u x.2.2 (quadWord x.1 i).2 := by
          have hm2 : 0 < (D2.map (fun y => ((quadWord y.1 i).2, pastRet2 i y.1, y.2.2))).p
              ((quadWord x.1 i).2, pastRet2 i x.1, x.2.2) := by
            have hle : D2.p x ≤ (D2.map (fun y => ((quadWord y.1 i).2, pastRet2 i y.1, y.2.2))).p
                ((quadWord x.1 i).2, pastRet2 i x.1, x.2.2) := by
              simp only [FinDist.map]
              calc D2.p x = (if ((quadWord x.1 i).2, pastRet2 i x.1, x.2.2) = ((quadWord x.1 i).2, pastRet2 i x.1, x.2.2) then D2.p x else 0) := by simp
                _ ≤ _ := Finset.single_le_sum
                  (f := fun y => if ((quadWord y.1 i).2, pastRet2 i y.1, y.2.2) = ((quadWord x.1 i).2, pastRet2 i x.1, x.2.2) then D2.p y else 0)
                  (fun y _ => by split_ifs; exact D2.nonneg y; exact le_rfl) (Finset.mem_univ x)
            linarith
          rw [stage2Lift_map_ret2 R E i hE_marg] at hm2
          have hex : ∃ y, (pairState (y.1.1 i) (y.1.2 i), pastPair i y.1, y.2) = ((quadWord x.1 i).2, pastRet2 i x.1, x.2.2) ∧ 0 < E.p y := by
            by_contra hn; push Not at hn
            have h0 : (E.map (fun y => (pairState (y.1.1 i) (y.1.2 i), pastPair i y.1, y.2))).p
                ((quadWord x.1 i).2, pastRet2 i x.1, x.2.2) = 0 := by
              simp only [FinDist.map]; refine Finset.sum_eq_zero fun y _ => ?_
              split_ifs with h; exact le_antisymm (hn y h) (E.nonneg y); rfl
            linarith
          rcases hex with ⟨y, hy, hyp⟩
          have hs := (Prod.mk.inj hy).1; have hk := (Prod.mk.inj (Prod.mk.inj hy).2).2
          simpa [hs, hk] using hu_supp y hyp
        simp only [hx, ↓reduceIte, Real.log_mul hpos1.ne' hpos2.ne', mul_add]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have h1 : ∑ x : Quad n × κ × κ, D2.p x * Real.log (u x.2.1 (quadWord x.1 i).1) =
        ∑ x : (Word n × Word n) × κ, E.p x * Real.log (u x.2 (pairState (x.1.1 i) (x.1.2 i))) := by
      have hm := (FinDist.sum_map_mul D2 (fun x => ((quadWord x.1 i).1, pastRet1 i x.1, x.2.1))
        (fun q => Real.log (u q.2.2 q.1))).symm
      rw [stage2Lift_map_ret1 R E i hE_marg, FinDist.sum_map_mul] at hm
      exact hm
    have h2 : ∑ x : Quad n × κ × κ, D2.p x * Real.log (u x.2.2 (quadWord x.1 i).2) =
        ∑ x : (Word n × Word n) × κ, E.p x * Real.log (u x.2 (pairState (x.1.1 i) (x.1.2 i))) := by
      have hm := (FinDist.sum_map_mul D2 (fun x => ((quadWord x.1 i).2, pastRet2 i x.1, x.2.2))
        (fun q => Real.log (u q.2.2 q.1))).symm
      rw [stage2Lift_map_ret2 R E i hE_marg, FinDist.sum_map_mul] at hm
      exact hm
    have hEdrop : ∑ x : (Word n × Word n) × κ,
        (if E.p x = 0 then 0 else E.p x * Real.log (u x.2 (pairState (x.1.1 i) (x.1.2 i)))) =
        ∑ x : (Word n × Word n) × κ, E.p x * Real.log (u x.2 (pairState (x.1.1 i) (x.1.2 i))) :=
      Finset.sum_congr rfl fun x _ => by by_cases h : E.p x = 0 <;> simp [h]
    rw [h1, h2, hEdrop]; ring
  unfold L2_site
  linarith

end HistoryTransfer

/-! ### 2. Stage-1 History Extension & Equation (9) (`stage2_L2_ge_G`) -/

section Stage2Transfer

variable {n K : ℕ} (G : GridSpec K) (μ : FinDist (Word n)) (i : Fin n)

/-- Uniform distribution on `Fin 4` for the independent cross-pair selection index. -/
noncomputable def uniformFin4 : FinDist (Fin 4) where
  p _ := 1 / 4
  nonneg _ := by norm_num
  sum_eq_one := by simp

/-- History `K = (s, F')` transferred from Stage 1 into Stage 2. -/
abbrev Stage1Hist (n K : ℕ) :=
  Fin 4 × (Fin n → Fin 4 × Fin 4) × (Fin K × Fin K × Fin K × Fin K)

section Stage2L2
open Classical

/-- Extended Stage-1 distribution of `(P, K)` where `P = crossPair s ω` and `K = (s, pastQuad_i ω, labels)`. -/
noncomputable def extStage1Dist : FinDist ((Word n × Word n) × Stage1Hist n K) :=
  (uniformFin4.prod (liftedDist G μ i)).map
    (fun y => (crossPair y.1 y.2.1, (y.1, pastQuad i y.2.1, y.2.2)))

lemma extStage1Dist_map_fst : (extStage1Dist G μ i).map Prod.fst = selectedPair μ := by
  unfold extStage1Dist
  rw [FinDist.map_comp]
  ext p
  change ∑ y : Fin 4 × Quad n × (Fin K × Fin K × Fin K × Fin K),
      (if crossPair y.1 y.2.1 = p then (uniformFin4.prod (liftedDist G μ i)).p y else 0) = _
  rw [Fintype.sum_prod_type]
  have hs : ∀ s : Fin 4,
      (∑ x : Quad n × (Fin K × Fin K × Fin K × Fin K),
        if crossPair s x.1 = p then (1 / 4 : ℝ) * (liftedDist G μ i).p x else 0) =
      (1 / 4 : ℝ) * (selectedPair μ).p p := by
    intro s
    have hmul : ∀ x : Quad n × (Fin K × Fin K × Fin K × Fin K),
        (if crossPair s x.1 = p then (1 / 4 : ℝ) * (liftedDist G μ i).p x else 0) =
        (1 / 4 : ℝ) * (if crossPair s x.1 = p then (liftedDist G μ i).p x else 0) := fun x => by
      split_ifs <;> ring
    simp_rw [hmul, ← Finset.mul_sum]
    congr 1
    have hm : ((liftedDist G μ i).map (fun x => crossPair s x.1)).p p = (selectedPair μ).p p := by
      have h1 : (liftedDist G μ i).map (fun x => crossPair s x.1) = ((liftedDist G μ i).map Prod.fst).map (crossPair s) := by
        rw [FinDist.map_comp]; rfl
      rw [h1, liftedDist_map_quad, stage1Dist, pairResamp_map_crossPair (μ.prod μ) (prod_exch μ) s]
      rfl
    exact hm
  simp only [FinDist.prod, uniformFin4]
  simp_rw [hs]
  simp only [Fin.sum_univ_four]; ring

private lemma map_decEq_irrel {α β : Type*} [Fintype α] [Fintype β]
    (d₁ d₂ : DecidableEq β) (μ : FinDist α) (f : α → β) :
    @FinDist.map α β _ _ d₁ μ f = @FinDist.map α β _ _ d₂ μ f := by
  ext y; simp only [FinDist.map]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : f x = y <;> simp [h]

/-- **Equation (9)**: `2 w' + E[G(J)] ≤ L2_site (selectedPair μ) i`. -/
theorem stage2_L2_ge_G (sec : SecParams) (flag : Fin K → Fin K → Bool) :
    let cond := fun x : Quad n × (Fin K × Fin K × Fin K × Fin K) => (pastQuad i x.1, x.2)
    let w' : ℝ := (1 / 4 : ℝ) * ∑ m : Fin 4,
      (liftedDist G μ i).Hcond (fun x => crossBit m (quadWord x.1 i).1 (quadWord x.1 i).2) cond
    2 * w' + ∑ fk, (if hfk : 0 < ((liftedDist G μ i).map cond).p fk then
      ((liftedDist G μ i).map cond).p fk *
        G_table sec (flag fk.2.1 fk.2.2.1 && flag fk.2.2.2.1 fk.2.2.2.2)
          (FinDist.condDist (liftedDist G μ i) (fun x => quadWord x.1 i) cond fk hfk)
      else 0) ≤
    L2_site (selectedPair μ) i := by
  intro cond w'
  have : Nonempty (Fin K) := ⟨⟨0, by have := G.hK; omega⟩⟩
  set E := extStage1Dist G μ i
  set L := liftedDist G μ i
  let detPast : Stage1Hist n K → Word n × Word n := fun k => crossPair k.1 (extractPasts i k.2.1)
  have hE_det : ∀ x, 0 < E.p x → detPast x.2 = pastPair i x.1 := by
    intro x hx
    have hex : ∃ y : Fin 4 × Quad n × (Fin K × Fin K × Fin K × Fin K),
        (crossPair y.1 y.2.1, (y.1, pastQuad i y.2.1, y.2.2)) = x := by
      by_contra hn; push Not at hn
      have h0 : E.p x = 0 := by
        simp only [E, extStage1Dist, FinDist.map]
        refine Finset.sum_eq_zero fun y _ => by simp [hn y]
      linarith
    rcases hex with ⟨⟨s, ω, ks⟩, hy⟩
    subst hy
    exact (pastCrossPair_from_pastQuad s i ω).symm
  -- Marginal of `K = (s, f, ks)` under `E` is `(1/4) * (L.map cond).p (f, ks)`.
  have hE_marg_K : ∀ s : Fin 4, ∀ fk : (Fin n → Fin 4 × Fin 4) × (Fin K × Fin K × Fin K × Fin K),
      (E.map Prod.snd).p (s, fk) = (1 / 4 : ℝ) * (L.map cond).p fk := by
    intro s fk
    have hcomp : E.map Prod.snd = (uniformFin4.prod L).map (fun y => (y.1, cond y.2)) := by
      unfold E extStage1Dist; rw [FinDist.map_comp]; rfl
    rw [hcomp]
    simp only [FinDist.map, FinDist.prod, uniformFin4]
    rw [Fintype.sum_prod_type]
    dsimp only
    have h1 : ∀ s' : Fin 4,
        (∑ x : Quad n × (Fin K × Fin K × Fin K × Fin K),
          if (s', cond x) = (s, fk) then (1 / 4 : ℝ) * L.p x else 0) =
        if s' = s then (1 / 4 : ℝ) * ∑ x, if cond x = fk then L.p x else 0 else 0 := by
      intro s'; by_cases hs : s' = s
      · subst hs; simp only [↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by
          simp only [Prod.mk.injEq, true_and]; split_ifs <;> ring
      · simp only [hs, ↓reduceIte]; refine Finset.sum_eq_zero fun x _ => by simp [hs]
    rw [Finset.sum_congr rfl fun s' _ => h1 s']
    rw [Finset.sum_eq_single s (fun s' _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ s) h)]
    simp only [↓reduceIte]
  -- Joint marginal of `(pairState (P_i), K)` under `E` equals `(1/4) * ((L.map (selState s ∘ quadWord, cond)).p)`.
  have hE_joint : ∀ a : Fin 4, ∀ s : Fin 4, ∀ fk : (Fin n → Fin 4 × Fin 4) × (Fin K × Fin K × Fin K × Fin K),
      (E.map (fun x => (pairState (x.1.1 i) (x.1.2 i), x.2))).p (a, (s, fk)) =
      (1 / 4 : ℝ) * (L.map (fun x => (selState s (quadWord x.1 i), cond x))).p (a, fk) := by
    intro a s fk
    have hcomp : E.map (fun x => (pairState (x.1.1 i) (x.1.2 i), x.2)) =
        (uniformFin4.prod L).map (fun y => (selState y.1 (quadWord y.2.1 i), (y.1, cond y.2))) := by
      unfold E extStage1Dist; rw [FinDist.map_comp]
      congr 1; funext ⟨s', ω, ks⟩
      refine Prod.ext ?_ rfl
      fin_cases s' <;> simp [crossPair, quadWord, selState, statePair_pairState]
    rw [hcomp]
    simp only [FinDist.map, FinDist.prod, uniformFin4]
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [Finset.sum_eq_single s]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h1 : selState s (quadWord x.1 i) = a <;> by_cases h2 : cond x = fk <;> simp [h1, h2]
    · intro s' _ hne
      refine Finset.sum_eq_zero fun x _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ s) h
  -- Conditional law `P^k` of `pairState(P_i)` given `K = (s, fk)` equals `(J_{fk}).map (selState s)`!
  have hcond_eq : ∀ s : Fin 4, ∀ fk,
      (hk : 0 < (E.map Prod.snd).p (s, fk)) → (hfk : 0 < (L.map cond).p fk) →
      FinDist.condDist E (fun x => pairState (x.1.1 i) (x.1.2 i)) Prod.snd (s, fk) hk =
        (FinDist.condDist L (fun x => quadWord x.1 i) cond fk hfk).map (selState s) := by
    intro s fk hk hfk
    rw [condDist_map_eq L (fun x => quadWord x.1 i) cond (selState s) fk hfk]
    ext a
    simp only [FinDist.condDist]
    rw [map_decEq_irrel instDecidableEqProd inferInstance E (fun x => (pairState (x.1.1 i) (x.1.2 i), x.2)),
        map_decEq_irrel instDecidableEqProd inferInstance L (fun x => (selState s (quadWord x.1 i), cond x))]
    rw [hE_joint a s fk, hE_marg_K s fk]
    have h4 : (1 / 4 : ℝ) ≠ 0 := by norm_num
    field_simp [h4, hfk.ne']
  -- Define the fiberwise secondary vector `u : Stage1Hist n K → Fin 4 → ℝ`!
  let tailOfK : Stage1Hist n K → Fin 3 → ℝ := fun k =>
    if hfk : 0 < (L.map cond).p k.2 then
      tail3Of ((FinDist.condDist L (fun x => quadWord x.1 i) cond k.2 hfk).map (selState k.1))
    else ![1, 0, 0]
  have htail_spec : ∀ k : Stage1Hist n K, (∀ j, 0 ≤ tailOfK k j) ∧ ∑ j, tailOfK k j = 1 := by
    intro k; dsimp only [tailOfK]; split_ifs with hfk
    · exact tail3Of_spec _
    · exact ⟨fun j => by fin_cases j <;> norm_num, by simp [Fin.sum_univ_three]⟩
  let flagOfK : Stage1Hist n K → Bool := fun k =>
    flag k.2.2.1 k.2.2.2.1 && flag k.2.2.2.2.1 k.2.2.2.2.2
  let u : Stage1Hist n K → Fin 4 → ℝ := fun k => sec.secVec (flagOfK k) (tailOfK k)
  have hu_tbl : ∀ k₁ k₂ : Stage1Hist n K, TableBound_support (u k₁) (u k₂) := fun k₁ k₂ =>
    sec.secondary_all_pairs (flagOfK k₁) (flagOfK k₂) (htail_spec k₁) (htail_spec k₂)
  have hu_supp : ∀ x, 0 < E.p x → 0 < u x.2 (pairState (x.1.1 i) (x.1.2 i)) := by
    intro x hx
    have hk_pos : 0 < (E.map Prod.snd).p x.2 := by
      have hle : E.p x ≤ (E.map Prod.snd).p x.2 := by
        simp only [FinDist.map]
        calc E.p x = (if x.2 = x.2 then E.p x else 0) := by simp
          _ ≤ _ := Finset.single_le_sum (f := fun y => if y.2 = x.2 then E.p y else 0)
            (fun y _ => by split_ifs; exact E.nonneg y; exact le_rfl) (Finset.mem_univ x)
      linarith
    have hfk_pos : 0 < (L.map cond).p x.2.2 := by
      have hm := hE_marg_K x.2.1 x.2.2
      change (E.map Prod.snd).p x.2 = _ at hm; linarith
    have hcond_pos : 0 < ((FinDist.condDist L (fun y => quadWord y.1 i) cond x.2.2 hfk_pos).map (selState x.2.1)).p
        (pairState (x.1.1 i) (x.1.2 i)) := by
      rw [← hcond_eq x.2.1 x.2.2 hk_pos hfk_pos]
      simp only [FinDist.condDist]
      refine div_pos ?_ hk_pos
      rw [map_decEq_irrel instDecidableEqProd inferInstance E (fun y => (pairState (y.1.1 i) (y.1.2 i), y.2))]
      have hle : E.p x ≤ (E.map (fun y => (pairState (y.1.1 i) (y.1.2 i), y.2))).p
          (pairState (x.1.1 i) (x.1.2 i), x.2) := by
        simp only [FinDist.map]
        refine le_trans ?_ (Finset.single_le_sum (fun y _ => by split_ifs; exact E.nonneg y; exact le_rfl) (Finset.mem_univ x))
        simp
      exact lt_of_lt_of_le hx hle
    dsimp only [u, tailOfK]
    simp only [hfk_pos, ↓reduceDIte]
    exact secVec_tail3Of_pos sec (flagOfK x.2) _ _ hcond_pos
  have htr := stage2_history_transfer_bound (selectedPair μ) E i (extStage1Dist_map_fst G μ i)
    detPast hE_det u hu_tbl hu_supp
  -- Rewrite the LHS of `htr` by fibers `k = (s, fk)` and apply `avg_secVec_ent_log_ge`!
  have hLHS_fib :
      2 * (E.Hcond (fun x => pairState (x.1.1 i) (x.1.2 i)) Prod.snd +
        ∑ x : (Word n × Word n) × Stage1Hist n K,
          if E.p x = 0 then 0 else E.p x * Real.log (u x.2 (pairState (x.1.1 i) (x.1.2 i)))) =
      ∑ fk, if hfk : 0 < (L.map cond).p fk then
        (L.map cond).p fk *
          (2 * ((1 / 4 : ℝ) * ∑ s : Fin 4,
            (((FinDist.condDist L (fun x => quadWord x.1 i) cond fk hfk).map (selState s)).ent +
              ∑ a : Fin 4,
                if ((FinDist.condDist L (fun x => quadWord x.1 i) cond fk hfk).map (selState s)).p a = 0 then 0
                else ((FinDist.condDist L (fun x => quadWord x.1 i) cond fk hfk).map (selState s)).p a *
                  Real.log (sec.secVec (flag fk.2.1 fk.2.2.1 && flag fk.2.2.2.1 fk.2.2.2.2)
                    (tail3Of ((FinDist.condDist L (fun x => quadWord x.1 i) cond fk hfk).map (selState s))) a))))
      else 0 := by
    have hlog_fib : ∑ x : (Word n × Word n) × Stage1Hist n K,
        (if E.p x = 0 then 0 else E.p x * Real.log (u x.2 (pairState (x.1.1 i) (x.1.2 i)))) =
        ∑ k : Stage1Hist n K, if hk : 0 < (E.map Prod.snd).p k then
          (E.map Prod.snd).p k *
            ∑ a : Fin 4,
              if (FinDist.condDist E (fun x => pairState (x.1.1 i) (x.1.2 i)) Prod.snd k hk).p a = 0 then 0
              else (FinDist.condDist E (fun x => pairState (x.1.1 i) (x.1.2 i)) Prod.snd k hk).p a * Real.log (u k a)
        else 0 := by
      have ht : ∀ k : Stage1Hist n K,
          (if hk : 0 < (E.map Prod.snd).p k then
            (E.map Prod.snd).p k *
              ∑ a : Fin 4,
                if (FinDist.condDist E (fun x => pairState (x.1.1 i) (x.1.2 i)) Prod.snd k hk).p a = 0 then 0
                else (FinDist.condDist E (fun x => pairState (x.1.1 i) (x.1.2 i)) Prod.snd k hk).p a * Real.log (u k a)
          else 0) =
          ∑ a : Fin 4, (E.map (fun x => (pairState (x.1.1 i) (x.1.2 i), x.2))).p (a, k) * Real.log (u k a) := by
        intro k; by_cases hk : 0 < (E.map Prod.snd).p k
        · simp only [hk, ↓reduceDIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases ha : (FinDist.condDist E (fun x => pairState (x.1.1 i) (x.1.2 i)) Prod.snd k hk).p a = 0
          · simp only [ha, ↓reduceIte, mul_zero]
            simp only [FinDist.condDist, div_eq_zero_iff] at ha
            rw [map_decEq_irrel instDecidableEqProd inferInstance E (fun x => (pairState (x.1.1 i) (x.1.2 i), x.2))] at ha
            have hnum0 : (E.map (fun x => (pairState (x.1.1 i) (x.1.2 i), x.2))).p (a, k) = 0 :=
              ha.resolve_right hk.ne'
            rw [hnum0, zero_mul]
          · simp only [ha, ↓reduceIte]
            simp only [FinDist.condDist]
            rw [map_decEq_irrel instDecidableEqProd inferInstance E (fun x => (pairState (x.1.1 i) (x.1.2 i), x.2))]
            rw [← mul_assoc, mul_div_cancel₀ _ hk.ne']
        · simp only [hk, ↓reduceDIte]; symm
          have hk0 : (E.map Prod.snd).p k = 0 := le_antisymm (le_of_not_gt hk) ((E.map Prod.snd).nonneg k)
          refine Finset.sum_eq_zero fun a _ => ?_
          have ha0 : (E.map (fun x => (pairState (x.1.1 i) (x.1.2 i), x.2))).p (a, k) = 0 := by
            have hle : (E.map (fun x => (pairState (x.1.1 i) (x.1.2 i), x.2))).p (a, k) ≤ (E.map Prod.snd).p k := by
              simp only [FinDist.map]; refine Finset.sum_le_sum fun x _ => ?_
              split_ifs with h1 h2
              · exact le_rfl
              · exact absurd (Prod.mk.inj h1).2 h2
              · exact E.nonneg x
              · exact le_rfl
            linarith [(E.map (fun x => (pairState (x.1.1 i) (x.1.2 i), x.2))).nonneg (a, k)]
          rw [ha0, zero_mul]
      simp_rw [ht]; rw [Finset.sum_comm, ← Fintype.sum_prod_type', FinDist.sum_map_mul]
      refine Finset.sum_congr rfl fun x _ => by by_cases h : E.p x = 0 <;> simp [h]
    rw [FinDist.Hcond_eq_sum_condDist, hlog_fib, ← Finset.sum_add_distrib, Finset.mul_sum,
        Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun fk _ => ?_
    by_cases hfk : 0 < (L.map cond).p fk
    · simp only [hfk, ↓reduceDIte]
      have hterm_s : ∀ s : Fin 4,
          2 * ((if hk : 0 < (E.map Prod.snd).p (s, fk) then
              (E.map Prod.snd).p (s, fk) *
                (FinDist.condDist E (fun x => pairState (x.1.1 i) (x.1.2 i)) Prod.snd (s, fk) hk).ent else 0) +
            (if hk : 0 < (E.map Prod.snd).p (s, fk) then
              (E.map Prod.snd).p (s, fk) *
                ∑ a : Fin 4,
                  if (FinDist.condDist E (fun x => pairState (x.1.1 i) (x.1.2 i)) Prod.snd (s, fk) hk).p a = 0 then 0
                  else (FinDist.condDist E (fun x => pairState (x.1.1 i) (x.1.2 i)) Prod.snd (s, fk) hk).p a * Real.log (u (s, fk) a)
            else 0)) =
          (L.map cond).p fk * (2 * ((1 / 4 : ℝ) *
            (((FinDist.condDist L (fun x => quadWord x.1 i) cond fk hfk).map (selState s)).ent +
              ∑ a : Fin 4,
                if ((FinDist.condDist L (fun x => quadWord x.1 i) cond fk hfk).map (selState s)).p a = 0 then 0
                else ((FinDist.condDist L (fun x => quadWord x.1 i) cond fk hfk).map (selState s)).p a *
                  Real.log (sec.secVec (flag fk.2.1 fk.2.2.1 && flag fk.2.2.2.1 fk.2.2.2.2)
                    (tail3Of ((FinDist.condDist L (fun x => quadWord x.1 i) cond fk hfk).map (selState s))) a)))) := by
        intro s
        have hk : 0 < (E.map Prod.snd).p (s, fk) := by rw [hE_marg_K s fk]; positivity
        simp only [hk, ↓reduceDIte]
        rw [hcond_eq s fk hk hfk, hE_marg_K s fk]
        dsimp only [u, tailOfK, flagOfK]
        simp only [hfk, ↓reduceDIte]
        ring
      simp_rw [hterm_s, ← Finset.mul_sum]
    · simp only [hfk, ↓reduceDIte]
      refine Finset.sum_eq_zero fun s _ => ?_
      have hk0 : ¬ 0 < (E.map Prod.snd).p (s, fk) := by rw [hE_marg_K s fk]; linarith
      simp [hk0]
  -- Also write `2 * w'` by fibers `fk`!
  have hw'_fib : 2 * w' = ∑ fk, if hfk : 0 < (L.map cond).p fk then
      (L.map cond).p fk * (2 * W_table (FinDist.condDist L (fun x => quadWord x.1 i) cond fk hfk))
    else 0 := by
    dsimp only [w']
    unfold W_table
    have hL_eq : liftedDist G μ i = L := rfl
    rw [hL_eq]
    have hm_eq : ∀ m : Fin 4,
        L.Hcond (fun x => crossBit m (quadWord x.1 i).1 (quadWord x.1 i).2) cond =
        ∑ fk, if hfk : 0 < (L.map cond).p fk then
          (L.map cond).p fk *
            (FinDist.condDist L (fun x => quadWord x.1 i) cond fk hfk).H (fun p => crossBit m p.1 p.2)
        else 0 := by
      intro m; rw [FinDist.Hcond_eq_sum_condDist]
      refine Finset.sum_congr rfl fun fk _ => ?_
      split_ifs with hfk
      · congr 1; unfold FinDist.H; congr 1
        exact (condDist_map_eq L (fun x => quadWord x.1 i) cond (fun p => crossBit m p.1 p.2) fk hfk).symm
      · rfl
    simp_rw [hm_eq]; rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun fk _ => ?_
    split_ifs with hfk
    · rw [← Finset.mul_sum]; ring
    · simp
  rw [hLHS_fib] at htr
  rw [hw'_fib, ← Finset.sum_add_distrib]
  refine le_trans (Finset.sum_le_sum fun fk _ => ?_) htr
  split_ifs with hfk
  · rw [← mul_add]
    refine mul_le_mul_of_nonneg_left (avg_secVec_ent_log_ge sec _ _ ?_) hfk.le
    intro p hnc; simp only [FinDist.condDist]
    have hnum0 : (L.map (fun x => (quadWord x.1 i, cond x))).p (p, fk) = 0 := by
      simp only [FinDist.map]; refine Finset.sum_eq_zero fun x _ => ?_
      split_ifs with heq
      · by_contra hne
        have hpos : 0 < L.p x := lt_of_le_of_ne (L.nonneg x) (Ne.symm hne)
        have hr_pos : 0 < (stage1Dist μ).p x.1 := by
          by_contra hle
          have hr0 : (stage1Dist μ).p x.1 = 0 := le_antisymm (le_of_not_gt hle) ((stage1Dist μ).nonneg x.1)
          simp only [L, liftedDist, hr0, zero_mul] at hpos; exact lt_irrefl 0 hpos
        have hc := (isCompat_pairState (x.1.1 i) (x.1.2.1 i) (x.1.2.2.1 i) (x.1.2.2.2 i)).mpr
          (congrFun (pairResamp_support_compat (μ.prod μ) hr_pos) i)
        change isCompat (quadWord x.1 i).1 (quadWord x.1 i).2 = true at hc
        rw [(Prod.mk.inj heq).1, hnc] at hc; exact Bool.false_ne_true hc
      · rfl
    rw [hnum0, zero_div]
  · simp

end Stage2L2

end Stage2Transfer

/-! ### 3. Master Band Reduction Theorems (Section 6, Equations (10), (11), (12)) -/

/-- State feature `ψ = (0, 1/4, 1/4, -3/4)` for H-mode flagged conditional squares. -/
noncomputable def psiState (s : Fin 4) : ℝ :=
  match s.val with
  | 0 => 0
  | 1 => 1 / 4
  | 2 => 1 / 4
  | _ => -3 / 4

/-- Band mode scaling constants (`c, B, d_*`). -/
noncomputable def cMode (isH : Bool) : ℝ := if isH then 1 else cL_v4
noncomputable def BMode (isH : Bool) : ℝ := b_v4 / cMode isH
noncomputable def dStarMode (isH : Bool) : ℝ := (3 * b_v4 - 1) / cMode isH

lemma cMode_pos (isH : Bool) : 0 < cMode isH := by
  cases isH <;> norm_num [cMode, cL_v4, alpha_v4]

lemma BMode_pos (isH : Bool) : 0 < BMode isH :=
  div_pos (by norm_num [b_v4]) (cMode_pos isH)

/-- Shared master band combination lemma reducing `delta_v4 * e_site μ i ≤ S_site_v4 μ i`
to pointwise Equation (11) and node-pair price Equation (12). -/
private theorem v4_band_site_combine {n K : ℕ} (G : GridSpec K) (μ : FinDist (Word n)) (i : Fin n)
    (lo hi : ℝ) (isH : Bool) (κ : ℝ)
    (hκ : 0 ≤ κ)
    (hm : s_v4 ≤ (μ.map (fun x => x i)).p false)
    (hlo : lo ≤ e_site μ i) (hhi : e_site μ i ≤ hi)
    (xVec : Fin K → Fin K → Fin 4 → ℝ) (hx_pos : ∀ k₁ k₂ s, 0 < xVec k₁ k₂ s)
    (tag : Fin K → Fin K → Fin 4 → ℝ)
    (flag : Fin K → Fin K → Bool)
    (aP fP gP : Fin K → ℝ)
    (haP : ∀ k, 0 ≤ aP k) (hfP : ∀ k, 0 ≤ fP k) (hgP : ∀ k, 0 ≤ gP k)
    (G_bonus : Fin K → Fin K → Fin K → Fin K → FinDist (Fin 4 × Fin 4) → ℝ)
    (hstage2 :
      let cond := fun x : Quad n × (Fin K × Fin K × Fin K × Fin K) => (pastQuad i x.1, x.2)
      let w' : ℝ := (1 / 4 : ℝ) * ∑ m : Fin 4,
        (liftedDist G μ i).Hcond (fun x => crossBit m (quadWord x.1 i).1 (quadWord x.1 i).2) cond
      cMode isH * w' +
        cMode isH * ∑ fk, (if hfk : 0 < ((liftedDist G μ i).map cond).p fk then
          ((liftedDist G μ i).map cond).p fk *
            G_bonus fk.2.1 fk.2.2.1 fk.2.2.2.1 fk.2.2.2.2
              (FinDist.condDist (liftedDist G μ i) (fun x => quadWord x.1 i) cond fk hfk)
        else 0) ≤ (1 - 2 * alpha_v4) * wR_site (μ.prod μ) i + alpha_v4 * L2_site (selectedPair μ) i)
    (htable : ∀ k₁ k₂ k₃ k₄ : Fin K, ∀ J : FinDist (Fin 4 × Fin 4),
      (∀ p : Fin 4 × Fin 4, isCompat p.1 p.2 = false → J.p p = 0) →
      ∑ p : Fin 4 × Fin 4, J.p p *
        (BMode isH * Real.log (xVec k₁ k₂ p.1 * xVec k₃ k₄ p.2) +
         BMode isH * (tag k₁ k₂ p.1 * tag k₃ k₄ p.2) +
         κ * ((if flag k₁ k₂ then (1 : ℝ) else 0) * (if flag k₃ k₄ then (1 : ℝ) else 0)) *
           (psiState p.1 * psiState p.2)) ≤
      W_table J - BMode isH * J.ent + G_bonus k₁ k₂ k₃ k₄ J)
    (hprice : ∀ k₁ k₂ : Fin K,
      let C := fun x y : Fin K =>
        aP x * (G.nodes y - s_v4) + fP x * (binEnt (G.nodes y) + G.err y - lo) + gP x * (hi - binEnt (G.nodes y))
      delta_v4 * hi / cMode isH + C k₁ k₂ + C k₂ k₁ ≤
        2 * BMode isH * (∑ s : Fin 4, stateProb (G.nodes k₁) (G.nodes k₂) s * Real.log (xVec k₁ k₂ s)) +
        (1 / 2 : ℝ) * dStarMode isH * (binEnt (G.nodes k₁) + binEnt (G.nodes k₂)) -
        (1 / 2 : ℝ) * (4 * BMode isH - dStarMode isH) * (G.err k₁ + G.err k₂)) :
    delta_v4 * e_site μ i ≤ S_site_v4 μ i := by
  set L := liftedDist G μ i
  let cond := fun x : Quad n × (Fin K × Fin K × Fin K × Fin K) => (pastQuad i x.1, x.2)
  let w' : ℝ := (1 / 4 : ℝ) * ∑ m : Fin 4,
    L.Hcond (fun x => crossBit m (quadWord x.1 i).1 (quadWord x.1 i).2) cond
  let j' : ℝ := L.Hcond (fun x => quadWord x.1 i) cond
  set e' := ∑ k : Fin K, (labelPrior G μ i).p k * binEnt (G.nodes k)
  set errSum := ∑ k : Fin K, (labelPrior G μ i).p k * G.err k
  set c := cMode isH
  have hc_pos : 0 < c := cMode_pos isH
  -- Step 1: Equation (10) via `hstage2`, `liftedDist_j_gap`, and `labelPrior_ent_gap`.
  have hj_gap := liftedDist_j_gap G μ i
  have hent_gap := labelPrior_ent_gap G μ i
  have h10 : (w' - BMode isH * j' +
      ∑ fk, if hfk : 0 < (L.map cond).p fk then
        (L.map cond).p fk * G_bonus fk.2.1 fk.2.2.1 fk.2.2.2.1 fk.2.2.2.2
          (FinDist.condDist L (fun x => quadWord x.1 i) cond fk hfk) else 0) +
      dStarMode isH * e' - (4 * BMode isH - dStarMode isH) * errSum ≤ S_site_v4 μ i / c := by
    have hb_nonneg : (0 : ℝ) ≤ b_v4 := by norm_num [b_v4]
    have h4b : (4 * b_v4 - (3 * b_v4 - 1)) * (e_site μ i - e') ≤ (4 * b_v4 - (3 * b_v4 - 1)) * errSum :=
      mul_le_mul_of_nonneg_left hent_gap.2 (by norm_num [b_v4])
    have hj_scaled := mul_le_mul_of_nonneg_left hj_gap hb_nonneg
    have hraw : c * w' + c * (∑ fk, if hfk : 0 < (L.map cond).p fk then
          (L.map cond).p fk * G_bonus fk.2.1 fk.2.2.1 fk.2.2.2.1 fk.2.2.2.2
            (FinDist.condDist L (fun x => quadWord x.1 i) cond fk hfk) else 0) -
        b_v4 * j' + (3 * b_v4 - 1) * e' - (4 * b_v4 - (3 * b_v4 - 1)) * errSum ≤ S_site_v4 μ i := by
      unfold S_site_v4
      dsimp only [cond, w', j', e', errSum, c] at hstage2 hj_scaled h4b ⊢
      linarith
    have hdiv := div_le_div_of_nonneg_right hraw hc_pos.le
    have hrew : (c * w' + c * (∑ fk, if hfk : 0 < (L.map cond).p fk then
          (L.map cond).p fk * G_bonus fk.2.1 fk.2.2.1 fk.2.2.2.1 fk.2.2.2.2
            (FinDist.condDist L (fun x => quadWord x.1 i) cond fk hfk) else 0) -
        b_v4 * j' + (3 * b_v4 - 1) * e' - (4 * b_v4 - (3 * b_v4 - 1)) * errSum) / c =
        (w' - BMode isH * j' +
          ∑ fk, if hfk : 0 < (L.map cond).p fk then
            (L.map cond).p fk * G_bonus fk.2.1 fk.2.2.1 fk.2.2.2.1 fk.2.2.2.2
              (FinDist.condDist L (fun x => quadWord x.1 i) cond fk hfk) else 0) +
          dStarMode isH * e' - (4 * BMode isH - dStarMode isH) * errSum := by
      unfold BMode dStarMode
      dsimp only [c]
      have hc_ne : cMode isH ≠ 0 := hc_pos.ne'
      field_simp [hc_ne]; ring
    rwa [hrew] at hdiv
  -- Step 2: Integrate pointwise Equation (11) over fibers `fk` and drop the two PSD squares!
  have h11_int :
      2 * BMode isH * ∑ k₁ : Fin K, ∑ k₂ : Fin K, (labelPrior G μ i).p k₁ * (labelPrior G μ i).p k₂ *
        ∑ s : Fin 4, stateProb (G.nodes k₁) (G.nodes k₂) s * Real.log (xVec k₁ k₂ s) ≤
      w' - BMode isH * j' +
        ∑ fk, if hfk : 0 < (L.map cond).p fk then
          (L.map cond).p fk * G_bonus fk.2.1 fk.2.2.1 fk.2.2.2.1 fk.2.2.2.2
            (FinDist.condDist L (fun x => quadWord x.1 i) cond fk hfk) else 0 := by
    let phi : Quad n × (Fin K × Fin K × Fin K × Fin K) → ℝ := fun x =>
      BMode isH * Real.log (xVec x.2.1 x.2.2.1 (quadWord x.1 i).1 * xVec x.2.2.2.1 x.2.2.2.2 (quadWord x.1 i).2) +
      BMode isH * (tag x.2.1 x.2.2.1 (quadWord x.1 i).1 * tag x.2.2.2.1 x.2.2.2.2 (quadWord x.1 i).2) +
      κ * ((if flag x.2.1 x.2.2.1 then (1 : ℝ) else 0) * (if flag x.2.2.2.1 x.2.2.2.2 then (1 : ℝ) else 0)) *
        (psiState (quadWord x.1 i).1 * psiState (quadWord x.1 i).2)
    have hw'_fib : w' = ∑ fk, if hfk : 0 < (L.map cond).p fk then
        (L.map cond).p fk * W_table (FinDist.condDist L (fun x => quadWord x.1 i) cond fk hfk)
      else 0 := by
      unfold w' W_table
      have hm_eq : ∀ m : Fin 4,
          L.Hcond (fun x => crossBit m (quadWord x.1 i).1 (quadWord x.1 i).2) cond =
          ∑ fk, if hfk : 0 < (L.map cond).p fk then
            (L.map cond).p fk *
              (FinDist.condDist L (fun x => quadWord x.1 i) cond fk hfk).H (fun p => crossBit m p.1 p.2)
          else 0 := by
        intro m; rw [FinDist.Hcond_eq_sum_condDist]
        refine Finset.sum_congr rfl fun fk _ => ?_
        split_ifs with hfk
        · congr 1; unfold FinDist.H; congr 1
          exact (condDist_map_eq L (fun x => quadWord x.1 i) cond (fun p => crossBit m p.1 p.2) fk hfk).symm
        · rfl
      simp_rw [hm_eq]; rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun fk _ => ?_
      split_ifs with hfk
      · rw [← Finset.mul_sum]; ring
      · simp
    have hj'_fib : j' = ∑ fk, if hfk : 0 < (L.map cond).p fk then
        (L.map cond).p fk * (FinDist.condDist L (fun x => quadWord x.1 i) cond fk hfk).ent
      else 0 := FinDist.Hcond_eq_sum_condDist _ _ _
    have hphi_fib : ∑ x, L.p x * phi x =
        ∑ fk, if hfk : 0 < (L.map cond).p fk then
          (L.map cond).p fk * ∑ p : Fin 4 × Fin 4,
            (FinDist.condDist L (fun x => quadWord x.1 i) cond fk hfk).p p *
              (BMode isH * Real.log (xVec fk.2.1 fk.2.2.1 p.1 * xVec fk.2.2.2.1 fk.2.2.2.2 p.2) +
               BMode isH * (tag fk.2.1 fk.2.2.1 p.1 * tag fk.2.2.2.1 fk.2.2.2.2 p.2) +
               κ * ((if flag fk.2.1 fk.2.2.1 then (1 : ℝ) else 0) * (if flag fk.2.2.2.1 fk.2.2.2.2 then (1 : ℝ) else 0)) *
                 (psiState p.1 * psiState p.2))
        else 0 := by
      have ht : ∀ fk,
          (if hfk : 0 < (L.map cond).p fk then
            (L.map cond).p fk * ∑ p : Fin 4 × Fin 4,
              (FinDist.condDist L (fun x => quadWord x.1 i) cond fk hfk).p p *
                (BMode isH * Real.log (xVec fk.2.1 fk.2.2.1 p.1 * xVec fk.2.2.2.1 fk.2.2.2.2 p.2) +
                 BMode isH * (tag fk.2.1 fk.2.2.1 p.1 * tag fk.2.2.2.1 fk.2.2.2.2 p.2) +
                 κ * ((if flag fk.2.1 fk.2.2.1 then (1 : ℝ) else 0) * (if flag fk.2.2.2.1 fk.2.2.2.2 then (1 : ℝ) else 0)) *
                   (psiState p.1 * psiState p.2))
          else 0) =
          ∑ p : Fin 4 × Fin 4, (L.map (fun x => (quadWord x.1 i, cond x))).p (p, fk) *
            (BMode isH * Real.log (xVec fk.2.1 fk.2.2.1 p.1 * xVec fk.2.2.2.1 fk.2.2.2.2 p.2) +
             BMode isH * (tag fk.2.1 fk.2.2.1 p.1 * tag fk.2.2.2.1 fk.2.2.2.2 p.2) +
             κ * ((if flag fk.2.1 fk.2.2.1 then (1 : ℝ) else 0) * (if flag fk.2.2.2.1 fk.2.2.2.2 then (1 : ℝ) else 0)) *
               (psiState p.1 * psiState p.2)) := by
        intro fk; by_cases hfk : 0 < (L.map cond).p fk
        · simp only [hfk, ↓reduceDIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          simp only [FinDist.condDist]; rw [← mul_assoc, mul_div_cancel₀ _ hfk.ne']
        · simp only [hfk, ↓reduceDIte]; symm
          have h0 : (L.map cond).p fk = 0 := le_antisymm (le_of_not_gt hfk) ((L.map cond).nonneg fk)
          refine Finset.sum_eq_zero fun p _ => ?_
          have hp0 : (L.map (fun x => (quadWord x.1 i, cond x))).p (p, fk) = 0 := by
            have hle : (L.map (fun x => (quadWord x.1 i, cond x))).p (p, fk) ≤ (L.map cond).p fk := by
              simp only [FinDist.map]; refine Finset.sum_le_sum fun x _ => ?_
              split_ifs with h1 h2
              · exact le_rfl
              · exact absurd (Prod.mk.inj h1).2 h2
              · exact L.nonneg x
              · exact le_rfl
            linarith [(L.map (fun x => (quadWord x.1 i, cond x))).nonneg (p, fk)]
          rw [hp0, zero_mul]
      simp_rw [ht]; rw [Finset.sum_comm, ← Fintype.sum_prod_type', FinDist.sum_map_mul]
    have hphi_le : ∑ x, L.p x * phi x ≤ w' - BMode isH * j' +
        ∑ fk, if hfk : 0 < (L.map cond).p fk then
          (L.map cond).p fk * G_bonus fk.2.1 fk.2.2.1 fk.2.2.2.1 fk.2.2.2.2
            (FinDist.condDist L (fun x => quadWord x.1 i) cond fk hfk) else 0 := by
      rw [hphi_fib, hw'_fib, hj'_fib, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun fk _ => ?_
      by_cases hfk : 0 < (L.map cond).p fk
      · simp only [hfk, ↓reduceDIte]
        have hpt := htable fk.2.1 fk.2.2.1 fk.2.2.2.1 fk.2.2.2.2
          (FinDist.condDist L (fun x => quadWord x.1 i) cond fk hfk) (by
          intro p hnc; simp only [FinDist.condDist]
          have hnum0 : (L.map (fun x => (quadWord x.1 i, cond x))).p (p, fk) = 0 := by
            simp only [FinDist.map]; refine Finset.sum_eq_zero fun x _ => ?_
            split_ifs with heq
            · by_contra hne
              have hpos : 0 < L.p x := lt_of_le_of_ne (L.nonneg x) (Ne.symm hne)
              have hr_pos : 0 < (stage1Dist μ).p x.1 := by
                by_contra hle
                have hr0 : (stage1Dist μ).p x.1 = 0 := le_antisymm (le_of_not_gt hle) ((stage1Dist μ).nonneg x.1)
                simp only [L, liftedDist, hr0, zero_mul] at hpos; exact lt_irrefl 0 hpos
              have hc := (isCompat_pairState (x.1.1 i) (x.1.2.1 i) (x.1.2.2.1 i) (x.1.2.2.2 i)).mpr
                (congrFun (pairResamp_support_compat (μ.prod μ) hr_pos) i)
              change isCompat (quadWord x.1 i).1 (quadWord x.1 i).2 = true at hc
              rw [(Prod.mk.inj heq).1, hnc] at hc; exact Bool.false_ne_true hc
            · rfl
          rw [hnum0, zero_div])
        calc (L.map cond).p fk * ∑ p : Fin 4 × Fin 4,
              (FinDist.condDist L (fun x => quadWord x.1 i) cond fk hfk).p p *
                (BMode isH * Real.log (xVec fk.2.1 fk.2.2.1 p.1 * xVec fk.2.2.2.1 fk.2.2.2.2 p.2) +
                 BMode isH * (tag fk.2.1 fk.2.2.1 p.1 * tag fk.2.2.2.1 fk.2.2.2.2 p.2) +
                 κ * ((if flag fk.2.1 fk.2.2.1 then (1 : ℝ) else 0) * (if flag fk.2.2.2.1 fk.2.2.2.2 then (1 : ℝ) else 0)) *
                   (psiState p.1 * psiState p.2))
            ≤ (L.map cond).p fk *
                (W_table (FinDist.condDist L (fun x => quadWord x.1 i) cond fk hfk) -
                 BMode isH * (FinDist.condDist L (fun x => quadWord x.1 i) cond fk hfk).ent +
                 G_bonus fk.2.1 fk.2.2.1 fk.2.2.2.1 fk.2.2.2.2
                   (FinDist.condDist L (fun x => quadWord x.1 i) cond fk hfk)) :=
              mul_le_mul_of_nonneg_left hpt hfk.le
          _ = (L.map cond).p fk * W_table (FinDist.condDist L (fun x => quadWord x.1 i) cond fk hfk) -
                BMode isH * ((L.map cond).p fk * (FinDist.condDist L (fun x => quadWord x.1 i) cond fk hfk).ent) +
                (L.map cond).p fk * G_bonus fk.2.1 fk.2.2.1 fk.2.2.2.1 fk.2.2.2.2
                  (FinDist.condDist L (fun x => quadWord x.1 i) cond fk hfk) := by ring
      · simp only [hfk, ↓reduceDIte]; norm_num
    -- Split `∑ x, L.p x * phi x` into log term + two nonnegative conditional squares!
    have hsq1 : 0 ≤ ∑ x, L.p x * (tag x.2.1 x.2.2.1 (quadWord x.1 i).1 * tag x.2.2.2.1 x.2.2.2.2 (quadWord x.1 i).2) :=
      liftedDist_cond_square_nonneg G μ i tag
    have hsq2 : 0 ≤ ∑ x, L.p x *
        (((if flag x.2.1 x.2.2.1 then (1 : ℝ) else 0) * psiState (quadWord x.1 i).1) *
         ((if flag x.2.2.2.1 x.2.2.2.2 then (1 : ℝ) else 0) * psiState (quadWord x.1 i).2)) :=
      liftedDist_cond_square_nonneg G μ i (fun k₁ k₂ s => (if flag k₁ k₂ then (1 : ℝ) else 0) * psiState s)
    have hlog_eval : ∑ x, L.p x * Real.log (xVec x.2.1 x.2.2.1 (quadWord x.1 i).1 * xVec x.2.2.2.1 x.2.2.2.2 (quadWord x.1 i).2) =
        2 * ∑ k₁ : Fin K, ∑ k₂ : Fin K, (labelPrior G μ i).p k₁ * (labelPrior G μ i).p k₂ *
          ∑ s : Fin 4, stateProb (G.nodes k₁) (G.nodes k₂) s * Real.log (xVec k₁ k₂ s) := by
      have hsp : ∀ x, L.p x * Real.log (xVec x.2.1 x.2.2.1 (quadWord x.1 i).1 * xVec x.2.2.2.1 x.2.2.2.2 (quadWord x.1 i).2) =
          L.p x * (Real.log (xVec x.2.1 x.2.2.1 (quadWord x.1 i).1) + Real.log (xVec x.2.2.2.1 x.2.2.2.2 (quadWord x.1 i).2)) :=
        fun x => by rw [Real.log_mul (hx_pos _ _ _).ne' (hx_pos _ _ _).ne']
      simp_rw [hsp]
      exact liftedDist_eval_return_sum G μ i (fun k₁ k₂ s => Real.log (xVec k₁ k₂ s))
    have hphi_split : ∑ x, L.p x * phi x =
        BMode isH * (∑ x, L.p x * Real.log (xVec x.2.1 x.2.2.1 (quadWord x.1 i).1 * xVec x.2.2.2.1 x.2.2.2.2 (quadWord x.1 i).2)) +
        BMode isH * (∑ x, L.p x * (tag x.2.1 x.2.2.1 (quadWord x.1 i).1 * tag x.2.2.2.1 x.2.2.2.2 (quadWord x.1 i).2)) +
        κ * (∑ x, L.p x * (((if flag x.2.1 x.2.2.1 then (1 : ℝ) else 0) * psiState (quadWord x.1 i).1) *
          ((if flag x.2.2.2.1 x.2.2.2.2 then (1 : ℝ) else 0) * psiState (quadWord x.1 i).2))) := by
      have h1 : ∀ x, L.p x * phi x =
          BMode isH * (L.p x * Real.log (xVec x.2.1 x.2.2.1 (quadWord x.1 i).1 * xVec x.2.2.2.1 x.2.2.2.2 (quadWord x.1 i).2)) +
          BMode isH * (L.p x * (tag x.2.1 x.2.2.1 (quadWord x.1 i).1 * tag x.2.2.2.1 x.2.2.2.2 (quadWord x.1 i).2)) +
          κ * (L.p x * (((if flag x.2.1 x.2.2.1 then (1 : ℝ) else 0) * psiState (quadWord x.1 i).1) *
            ((if flag x.2.2.2.1 x.2.2.2.2 then (1 : ℝ) else 0) * psiState (quadWord x.1 i).2))) := fun x => by
        dsimp only [phi]; ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hB_pos := BMode_pos isH
    nlinarith
  -- Step 3: Average Equation (12) over independent `(k₁, k₂) ~ labelPrior × labelPrior`.
  set lam := labelPrior G μ i
  let C : Fin K → Fin K → ℝ := fun x y =>
    aP x * (G.nodes y - s_v4) + fP x * (binEnt (G.nodes y) + G.err y - lo) + gP x * (hi - binEnt (G.nodes y))
  have hC_nonneg : 0 ≤ ∑ k₁ : Fin K, ∑ k₂ : Fin K, lam.p k₁ * lam.p k₂ * C k₁ k₂ := by
    have hmean_ge : 0 ≤ ∑ k₂ : Fin K, lam.p k₂ * (G.nodes k₂ - s_v4) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, lam.sum_eq_one, one_mul]
      rw [show lam = labelPrior G μ i from rfl, labelPrior_mean]
      linarith
    have hlo_ge : 0 ≤ ∑ k₂ : Fin K, lam.p k₂ * (binEnt (G.nodes k₂) + G.err k₂ - lo) := by
      simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, lam.sum_eq_one, one_mul]
      dsimp only [e', errSum] at hent_gap; linarith
    have hhi_ge : 0 ≤ ∑ k₂ : Fin K, lam.p k₂ * (hi - binEnt (G.nodes k₂)) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, lam.sum_eq_one, one_mul]
      dsimp only [e'] at hent_gap; linarith
    refine Finset.sum_nonneg fun k₁ _ => ?_
    have hinner : ∑ k₂ : Fin K, lam.p k₁ * lam.p k₂ * C k₁ k₂ =
        lam.p k₁ * (aP k₁ * (∑ k₂, lam.p k₂ * (G.nodes k₂ - s_v4)) +
                  fP k₁ * (∑ k₂, lam.p k₂ * (binEnt (G.nodes k₂) + G.err k₂ - lo)) +
                  gP k₁ * (∑ k₂, lam.p k₂ * (hi - binEnt (G.nodes k₂)))) := by
      have h1 : ∀ k₂, lam.p k₁ * lam.p k₂ * C k₁ k₂ =
          lam.p k₁ * (aP k₁ * (lam.p k₂ * (G.nodes k₂ - s_v4)) +
                    fP k₁ * (lam.p k₂ * (binEnt (G.nodes k₂) + G.err k₂ - lo)) +
                    gP k₁ * (lam.p k₂ * (hi - binEnt (G.nodes k₂)))) := fun k₂ => by dsimp only [C]; ring
      simp_rw [h1, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hinner]
    exact mul_nonneg (lam.nonneg k₁) (by
      exact add_nonneg (add_nonneg (mul_nonneg (haP k₁) hmean_ge) (mul_nonneg (hfP k₁) hlo_ge))
        (mul_nonneg (hgP k₁) hhi_ge))
  have hC_symm : ∑ k₁ : Fin K, ∑ k₂ : Fin K, lam.p k₁ * lam.p k₂ * C k₂ k₁ =
      ∑ k₁ : Fin K, ∑ k₂ : Fin K, lam.p k₁ * lam.p k₂ * C k₁ k₂ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => by ring
  have hsym_avg : ∀ f : Fin K → ℝ,
      ∑ k₁ : Fin K, ∑ k₂ : Fin K, lam.p k₁ * lam.p k₂ * ((1 / 2 : ℝ) * (f k₁ + f k₂)) =
      ∑ k : Fin K, lam.p k * f k := by
    intro f
    have hsplit : ∀ k₁ k₂ : Fin K,
        lam.p k₁ * lam.p k₂ * ((1 / 2 : ℝ) * (f k₁ + f k₂)) =
        (1 / 2 : ℝ) * (lam.p k₁ * f k₁ * lam.p k₂) + (1 / 2 : ℝ) * (lam.p k₁ * (lam.p k₂ * f k₂)) := fun _ _ => by ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : ∑ k₁ : Fin K, lam.p k₁ * f k₁ * ∑ k₂ : Fin K, lam.p k₂ = ∑ k : Fin K, lam.p k * f k := by
      simp_rw [lam.sum_eq_one, mul_one]
    have h2 : ∑ k₁ : Fin K, lam.p k₁ * ∑ k₂ : Fin K, lam.p k₂ * f k₂ = ∑ k : Fin K, lam.p k * f k := by
      rw [← Finset.sum_mul, lam.sum_eq_one, one_mul]
    rw [h1, h2]; ring
  have h12_avg : delta_v4 * hi / c ≤
      2 * BMode isH * (∑ k₁ : Fin K, ∑ k₂ : Fin K, lam.p k₁ * lam.p k₂ *
        ∑ s : Fin 4, stateProb (G.nodes k₁) (G.nodes k₂) s * Real.log (xVec k₁ k₂ s)) +
      dStarMode isH * e' - (4 * BMode isH - dStarMode isH) * errSum := by
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun k₁ _ =>
      Finset.sum_le_sum (s := Finset.univ) fun k₂ _ =>
        mul_le_mul_of_nonneg_left (hprice k₁ k₂) (mul_nonneg (lam.nonneg k₁) (lam.nonneg k₂))
    have hL_eq : ∑ k₁ : Fin K, ∑ k₂ : Fin K, lam.p k₁ * lam.p k₂ * (delta_v4 * hi / c + C k₁ k₂ + C k₂ k₁) =
        delta_v4 * hi / c + 2 * ∑ k₁ : Fin K, ∑ k₂ : Fin K, lam.p k₁ * lam.p k₂ * C k₁ k₂ := by
      have h1 : ∀ k₁ k₂, lam.p k₁ * lam.p k₂ * (delta_v4 * hi / c + C k₁ k₂ + C k₂ k₁) =
          (lam.p k₁ * lam.p k₂) * (delta_v4 * hi / c) + lam.p k₁ * lam.p k₂ * C k₁ k₂ + lam.p k₁ * lam.p k₂ * C k₂ k₁ :=
        fun _ _ => by ring
      simp_rw [h1, Finset.sum_add_distrib]
      have hconst : ∑ k₁ : Fin K, ∑ k₂ : Fin K, lam.p k₁ * lam.p k₂ * (delta_v4 * hi / c) = delta_v4 * hi / c := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum, lam.sum_eq_one, mul_one]
        rw [lam.sum_eq_one, one_mul]
      rw [hconst, hC_symm]; ring
    have hR_eq : ∑ k₁ : Fin K, ∑ k₂ : Fin K, lam.p k₁ * lam.p k₂ *
        (2 * BMode isH * (∑ s : Fin 4, stateProb (G.nodes k₁) (G.nodes k₂) s * Real.log (xVec k₁ k₂ s)) +
         (1 / 2 : ℝ) * dStarMode isH * (binEnt (G.nodes k₁) + binEnt (G.nodes k₂)) -
         (1 / 2 : ℝ) * (4 * BMode isH - dStarMode isH) * (G.err k₁ + G.err k₂)) =
        2 * BMode isH * (∑ k₁ : Fin K, ∑ k₂ : Fin K, lam.p k₁ * lam.p k₂ *
          ∑ s : Fin 4, stateProb (G.nodes k₁) (G.nodes k₂) s * Real.log (xVec k₁ k₂ s)) +
        dStarMode isH * e' - (4 * BMode isH - dStarMode isH) * errSum := by
      have h1 : ∀ k₁ k₂, lam.p k₁ * lam.p k₂ *
          (2 * BMode isH * (∑ s : Fin 4, stateProb (G.nodes k₁) (G.nodes k₂) s * Real.log (xVec k₁ k₂ s)) +
           (1 / 2 : ℝ) * dStarMode isH * (binEnt (G.nodes k₁) + binEnt (G.nodes k₂)) -
           (1 / 2 : ℝ) * (4 * BMode isH - dStarMode isH) * (G.err k₁ + G.err k₂)) =
          (2 * BMode isH) * (lam.p k₁ * lam.p k₂ * ∑ s : Fin 4, stateProb (G.nodes k₁) (G.nodes k₂) s * Real.log (xVec k₁ k₂ s)) +
          dStarMode isH * (lam.p k₁ * lam.p k₂ * ((1 / 2 : ℝ) * (binEnt (G.nodes k₁) + binEnt (G.nodes k₂)))) -
          (4 * BMode isH - dStarMode isH) * (lam.p k₁ * lam.p k₂ * ((1 / 2 : ℝ) * (G.err k₁ + G.err k₂))) :=
        fun _ _ => by ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hsym_avg (fun k => binEnt (G.nodes k)), hsym_avg G.err]
    dsimp only [C] at hL_eq
    rw [hL_eq, hR_eq] at hsum
    linarith
  have hS_div : delta_v4 * hi / c ≤ S_site_v4 μ i / c := by linarith
  have hS_hi : delta_v4 * hi ≤ S_site_v4 μ i := by
    have hmul := mul_le_mul_of_nonneg_right hS_div hc_pos.le
    rw [div_mul_cancel₀ _ hc_pos.ne', div_mul_cancel₀ _ hc_pos.ne'] at hmul
    exact hmul
  have hdelta_e : delta_v4 * e_site μ i ≤ delta_v4 * hi :=
    mul_le_mul_of_nonneg_left hhi (by norm_num [delta_v4])
  linarith

/-- **Master Mode-L Band Soundness** (Equations (5), (10), (11), (12)). -/
theorem v4_band_site_bound_L {n K : ℕ} (G : GridSpec K) (μ : FinDist (Word n)) (i : Fin n)
    (lo hi : ℝ)
    (hm : s_v4 ≤ (μ.map (fun x => x i)).p false)
    (hlo : lo ≤ e_site μ i) (hhi : e_site μ i ≤ hi)
    (xVec : Fin K → Fin K → Fin 4 → ℝ) (hx_pos : ∀ k₁ k₂ s, 0 < xVec k₁ k₂ s)
    (tag : Fin K → Fin K → Fin 4 → ℝ)
    (aP fP gP : Fin K → ℝ)
    (haP : ∀ k, 0 ≤ aP k) (hfP : ∀ k, 0 ≤ fP k) (hgP : ∀ k, 0 ≤ gP k)
    (htable : ∀ k₁ k₂ k₃ k₄ : Fin K, ∀ J : FinDist (Fin 4 × Fin 4),
      (∀ p : Fin 4 × Fin 4, isCompat p.1 p.2 = false → J.p p = 0) →
      ∑ p : Fin 4 × Fin 4, J.p p *
        (BMode false * Real.log (xVec k₁ k₂ p.1 * xVec k₃ k₄ p.2) +
         BMode false * (tag k₁ k₂ p.1 * tag k₃ k₄ p.2)) ≤
      W_table J - BMode false * J.ent)
    (hprice : ∀ k₁ k₂ : Fin K,
      let C := fun x y : Fin K =>
        aP x * (G.nodes y - s_v4) + fP x * (binEnt (G.nodes y) + G.err y - lo) + gP x * (hi - binEnt (G.nodes y))
      delta_v4 * hi / cMode false + C k₁ k₂ + C k₂ k₁ ≤
        2 * BMode false * (∑ s : Fin 4, stateProb (G.nodes k₁) (G.nodes k₂) s * Real.log (xVec k₁ k₂ s)) +
        (1 / 2 : ℝ) * dStarMode false * (binEnt (G.nodes k₁) + binEnt (G.nodes k₂)) -
        (1 / 2 : ℝ) * (4 * BMode false - dStarMode false) * (G.err k₁ + G.err k₂)) :
    delta_v4 * e_site μ i ≤ S_site_v4 μ i := by
  refine v4_band_site_combine G μ i lo hi false 0 le_rfl hm hlo hhi xVec hx_pos tag
    (fun _ _ => false) aP fP gP haP hfP hgP (fun _ _ _ _ _ => 0) ?_ ?_ hprice
  · dsimp only
    have h0 : (∑ fk : (Fin n → Fin 4 × Fin 4) × (Fin K × Fin K × Fin K × Fin K),
        if hfk : 0 < ((liftedDist G μ i).map (fun x => (pastQuad i x.1, x.2))).p fk then
          ((liftedDist G μ i).map (fun x => (pastQuad i x.1, x.2))).p fk * (0 : ℝ) else 0) = 0 := by
      simp
    rw [h0, mul_zero, add_zero]
    have hw_le : (1 / 4 : ℝ) * ∑ m : Fin 4,
        (liftedDist G μ i).Hcond (fun x => crossBit m (quadWord x.1 i).1 (quadWord x.1 i).2)
          (fun x => (pastQuad i x.1, x.2)) ≤ wR_site (μ.prod μ) i := by
      unfold wR_site
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => ?_) (by norm_num)
      have hpush : (pairResamp (μ.prod μ)).Hcond (fun ω => crossBit m (quadWord ω i).1 (quadWord ω i).2) (pastQuad i) =
          (liftedDist G μ i).Hcond (fun x => crossBit m (quadWord x.1 i).1 (quadWord x.1 i).2)
            (fun x => pastQuad i x.1) := by
        change (stage1Dist μ).Hcond _ _ = _
        rw [← liftedDist_map_quad G μ i, FinDist.Hcond_map]; rfl
      rw [hpush]
      exact FinDist.Hcond_le_Hcond_comp (liftedDist G μ i)
        (fun x => crossBit m (quadWord x.1 i).1 (quadWord x.1 i).2) (fun x => (pastQuad i x.1, x.2)) Prod.fst
    have hL2 := L2_site_ge_seven_quarters_w1 μ i
    have hcL : cMode false = 1 - alpha_v4 / 4 := rfl
    have hcL_pos : (0 : ℝ) ≤ cMode false := (cMode_pos false).le
    have ha_pos : (0 : ℝ) ≤ alpha_v4 := by norm_num [alpha_v4]
    rw [hcL] at hcL_pos ⊢
    nlinarith
  · intro k₁ k₂ k₃ k₄ J hcompat
    simpa using htable k₁ k₂ k₃ k₄ J hcompat

/-- **Master Mode-H Band Soundness** (Equations (9), (10), (11), (12)). -/
theorem v4_band_site_bound_H {n K : ℕ} (G : GridSpec K) (μ : FinDist (Word n)) (i : Fin n)
    (lo hi : ℝ) (sec : SecParams) (κ : ℝ) (hκ : 0 ≤ κ)
    (hm : s_v4 ≤ (μ.map (fun x => x i)).p false)
    (hlo : lo ≤ e_site μ i) (hhi : e_site μ i ≤ hi)
    (xVec : Fin K → Fin K → Fin 4 → ℝ) (hx_pos : ∀ k₁ k₂ s, 0 < xVec k₁ k₂ s)
    (tag : Fin K → Fin K → Fin 4 → ℝ)
    (flag : Fin K → Fin K → Bool)
    (aP fP gP : Fin K → ℝ)
    (haP : ∀ k, 0 ≤ aP k) (hfP : ∀ k, 0 ≤ fP k) (hgP : ∀ k, 0 ≤ gP k)
    (htable : ∀ k₁ k₂ k₃ k₄ : Fin K, ∀ J : FinDist (Fin 4 × Fin 4),
      (∀ p : Fin 4 × Fin 4, isCompat p.1 p.2 = false → J.p p = 0) →
      ∑ p : Fin 4 × Fin 4, J.p p *
        (BMode true * Real.log (xVec k₁ k₂ p.1 * xVec k₃ k₄ p.2) +
         BMode true * (tag k₁ k₂ p.1 * tag k₃ k₄ p.2) +
         κ * ((if flag k₁ k₂ then (1 : ℝ) else 0) * (if flag k₃ k₄ then (1 : ℝ) else 0)) *
           (psiState p.1 * psiState p.2)) ≤
      W_table J - BMode true * J.ent + alpha_v4 * G_table sec (flag k₁ k₂ && flag k₃ k₄) J)
    (hprice : ∀ k₁ k₂ : Fin K,
      let C := fun x y : Fin K =>
        aP x * (G.nodes y - s_v4) + fP x * (binEnt (G.nodes y) + G.err y - lo) + gP x * (hi - binEnt (G.nodes y))
      delta_v4 * hi / cMode true + C k₁ k₂ + C k₂ k₁ ≤
        2 * BMode true * (∑ s : Fin 4, stateProb (G.nodes k₁) (G.nodes k₂) s * Real.log (xVec k₁ k₂ s)) +
        (1 / 2 : ℝ) * dStarMode true * (binEnt (G.nodes k₁) + binEnt (G.nodes k₂)) -
        (1 / 2 : ℝ) * (4 * BMode true - dStarMode true) * (G.err k₁ + G.err k₂)) :
    delta_v4 * e_site μ i ≤ S_site_v4 μ i := by
  refine v4_band_site_combine G μ i lo hi true κ hκ hm hlo hhi xVec hx_pos tag flag
    aP fP gP haP hfP hgP (fun k₁ k₂ k₃ k₄ J => alpha_v4 * G_table sec (flag k₁ k₂ && flag k₃ k₄) J)
    ?_ htable hprice
  · dsimp only
    have hw_le : (1 / 4 : ℝ) * ∑ m : Fin 4,
        (liftedDist G μ i).Hcond (fun x => crossBit m (quadWord x.1 i).1 (quadWord x.1 i).2)
          (fun x => (pastQuad i x.1, x.2)) ≤ wR_site (μ.prod μ) i := by
      unfold wR_site
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => ?_) (by norm_num)
      have hpush : (pairResamp (μ.prod μ)).Hcond (fun ω => crossBit m (quadWord ω i).1 (quadWord ω i).2) (pastQuad i) =
          (liftedDist G μ i).Hcond (fun x => crossBit m (quadWord x.1 i).1 (quadWord x.1 i).2)
            (fun x => pastQuad i x.1) := by
        change (stage1Dist μ).Hcond _ _ = _
        rw [← liftedDist_map_quad G μ i, FinDist.Hcond_map]; rfl
      rw [hpush]
      exact FinDist.Hcond_le_Hcond_comp (liftedDist G μ i)
        (fun x => crossBit m (quadWord x.1 i).1 (quadWord x.1 i).2) (fun x => (pastQuad i x.1, x.2)) Prod.fst
    have hL2 := stage2_L2_ge_G G μ i sec flag
    dsimp only at hL2
    have hpull : ∑ fk : (Fin n → Fin 4 × Fin 4) × (Fin K × Fin K × Fin K × Fin K),
        (if hfk : 0 < ((liftedDist G μ i).map (fun x => (pastQuad i x.1, x.2))).p fk then
          ((liftedDist G μ i).map (fun x => (pastQuad i x.1, x.2))).p fk *
            (alpha_v4 * G_table sec (flag fk.2.1 fk.2.2.1 && flag fk.2.2.2.1 fk.2.2.2.2)
              (FinDist.condDist (liftedDist G μ i) (fun x => quadWord x.1 i) (fun x => (pastQuad i x.1, x.2)) fk hfk))
        else 0) =
        alpha_v4 * ∑ fk : (Fin n → Fin 4 × Fin 4) × (Fin K × Fin K × Fin K × Fin K),
          if hfk : 0 < ((liftedDist G μ i).map (fun x => (pastQuad i x.1, x.2))).p fk then
            ((liftedDist G μ i).map (fun x => (pastQuad i x.1, x.2))).p fk *
              G_table sec (flag fk.2.1 fk.2.2.1 && flag fk.2.2.2.1 fk.2.2.2.2)
                (FinDist.condDist (liftedDist G μ i) (fun x => quadWord x.1 i) (fun x => (pastQuad i x.1, x.2)) fk hfk)
          else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun fk _ => ?_
      split_ifs <;> ring
    rw [hpull]
    have hc1 : cMode true = 1 := rfl
    have ha_pos : (0 : ℝ) ≤ alpha_v4 := by norm_num [alpha_v4]
    have h1m2a : (0 : ℝ) ≤ 1 - 2 * alpha_v4 := by norm_num [alpha_v4]
    rw [hc1]
    nlinarith

end C6V4
