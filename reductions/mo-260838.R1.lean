import OMAStatements.S_mo_260838

-- Reduction mo-260838.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_260838_R1

open OMA.S_mo_260838

def H1 : Prop := ∀ C : MS M → Prop, (∀ X : MS M, ∃ (Y : MS M) (f : X ⟶ Y), Hull C Y ∧ Eqv C f) →
 (∀ T, C T → Hull C T)

def H2 : Prop := ∀ C : MS M → Prop, Repl (Hull C)

def H3 : Prop := ∀ C : MS M → Prop, Reflects (Hull C)

def H4 : Prop := ∀ C : MS M → Prop, (∀ D : MS M → Prop, Repl D → Reflects D → (∀ T, C T → D T) → ∀ T, Hull C T → D T) ∧ ((∃ (X Y : MS M) (f : X ⟶ Y), Eqv C f ∧ ¬ IsIso f) → ∃ T, ¬ Hull C T)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_260838.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_260838_R1
