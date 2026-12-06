import OMAStatements.S_mo_283449

-- Reduction mo-283449.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_283449_R1

open OMA.S_mo_283449

def H1 : Prop := (∃ (S : Type) (_ : CommSemigroup S) (I : S → Bool), idealMonoid I ∧ ¬ idealGroup I)

def H2 : Prop := (∃ (S : Type) (_ : Semigroup S) (I : S → Bool),
      (∃ x y : S, x * y ≠ y * x) ∧ idealMonoid I ∧ ¬ idealGroup I)

def H3 : Prop := (∃ (S : Type) (_ : Semigroup S) (I : S → Bool),
      leftIdeal I ∧ ¬ rightIdeal I ∧ ∃ e, identityOn I e)

def H4 : Prop := (∃ (S : Type) (_ : Semigroup S) (I : S → Bool),
      rightIdeal I ∧ ¬ leftIdeal I ∧ ∃ e, identityOn I e) ∧ (∃ (S : Type) (_ : Semigroup S) (I : S → Bool),
      idealMonoid I ∧ ¬ idealGroup I ∧ ∀ J, idealMonoid J → J = I)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_283449.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_283449_R1
