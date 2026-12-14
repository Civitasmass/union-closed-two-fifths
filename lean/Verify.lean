module

public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic
public import Solution

/-!
Independent top-level check stated using only Mathlib types (`Finset`, `ℝ`, `Finset.card`,
`Finset.filter`), with no custom definitions from `C6V4`.
-/

@[expose] public section

theorem verified_union_closed_two_fifths_exact :
    ∀ {α : Type*} [DecidableEq α] (F : Finset (Finset α)),
      (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
      (∃ A ∈ F, A.Nonempty) →
      ∃ x : α, (3556098190011 : ℝ) / 8890000000000 * (F.card : ℝ) ≤
        ((F.filter (fun A => x ∈ A)).card : ℝ) :=
  @union_closed_two_fifths_exact

theorem verified_union_closed_two_fifths :
    ∀ {α : Type*} [DecidableEq α] (F : Finset (Finset α)),
      (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
      (∃ A ∈ F, A.Nonempty) →
      ∃ x : α, (2 : ℝ) / 5 * (F.card : ℝ) ≤ ((F.filter (fun A => x ∈ A)).card : ℝ) :=
  @union_closed_two_fifths

#check @verified_union_closed_two_fifths_exact
#print axioms verified_union_closed_two_fifths_exact
#check @verified_union_closed_two_fifths
#print axioms verified_union_closed_two_fifths
