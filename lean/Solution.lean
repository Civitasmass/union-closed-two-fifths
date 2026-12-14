/-
Copyright (c) 2026 Jing Qian. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import C6V4

/-!
# Proved Solution

Provides the complete Lean 4 proof of `union_closed_two_fifths_exact` and
`union_closed_two_fifths` matching `Challenge.lean` identically.
-/

@[expose] public section

/-- **Theorem 1.1 (Exact Union-Closed Sets Lower Bound).**
For every finite union-closed family `F` of finite sets containing at least one nonempty set,
some element `x` belongs to at least `3556098190011 / 8890000000000 > 0.4000110449` of the sets in `F`. -/
theorem union_closed_two_fifths_exact
    {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (hclosed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hne : ∃ A ∈ F, A.Nonempty) :
    ∃ x : α, (3556098190011 : ℝ) / 8890000000000 * (F.card : ℝ) ≤
      ((F.filter (fun A => x ∈ A)).card : ℝ) :=
  C6V4.union_closed_two_fifths_exact F hclosed hne

/-- **Corollary (`C_6 ≥ 2/5`).**
Every finite union-closed family containing a nonempty set has an element of frequency at least `2/5`. -/
theorem union_closed_two_fifths
    {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (hclosed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hne : ∃ A ∈ F, A.Nonempty) :
    ∃ x : α, (2 : ℝ) / 5 * (F.card : ℝ) ≤ ((F.filter (fun A => x ∈ A)).card : ℝ) :=
  C6V4.union_closed_two_fifths F hclosed hne
