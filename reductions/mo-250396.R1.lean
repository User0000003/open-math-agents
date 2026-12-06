import OMAStatements.S_mo_250396

-- Reduction mo-250396.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_250396_R1

open OMA.S_mo_250396

def H1 : Prop := IsLocalRing A

def H2 : Prop := FiniteDimensional ℚ A

def H3 : Prop := Module.Injective A A

def H4 : Prop := ¬ IsSemisimpleRing A ∧ Module.Finite A ℚ ∧ ¬ Module.Projective A ℚ ∧ (∃ d : Derivation ℚ A A, d ≠ 0) ∧ ∀ (d : Derivation ℚ A A) (a : A), (d a).fst = 0

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_250396.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_250396_R1
