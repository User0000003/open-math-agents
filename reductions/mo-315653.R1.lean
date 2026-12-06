import OMAStatements.S_mo_315653

-- Reduction mo-315653.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_315653_R1

open OMA.S_mo_315653

def H1 : Prop := (∃ (R : Type) (_ : CommRing R),
      WellFoundedLT (RadicalIdeals R) ∧ ¬ WellFoundedGT (RadicalIdeals R))

def H2 : Prop := (∃ (R : Type) (_ : CommRing R), IsLocalRing R ∧ IsDomain R ∧
      WellFoundedLT (RadicalIdeals R) ∧ ¬ WellFoundedGT (RadicalIdeals R))

def H3 : Prop := (∀ (R : Type u) [CommRing R], (∃ n, Ring.KrullDimLE n R) →
      WellFoundedLT (RadicalIdeals R) → WellFoundedGT (RadicalIdeals R))

def H4 : Prop := (∀ (R : Type u) [CommRing R] [IsLocalRing R] [IsDomain R], (∃ n, Ring.KrullDimLE n R) →
      WellFoundedLT (RadicalIdeals R) → WellFoundedGT (RadicalIdeals R))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_315653.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_315653_R1
