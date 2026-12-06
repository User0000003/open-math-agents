import OMAStatements.S_mo_237860

-- Reduction mo-237860.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_237860_R1

open OMA.S_mo_237860

def H1 : Prop := ∀ a : ℚ, a ≠ 0 →
    skew a * skew (-a⁻¹) = 1

def H2 : Prop := ∀ a : ℚ, skew (-a⁻¹) * skew a = 1

theorem main : H1 → H2 → type_of% @OMA.S_mo_237860.main := by
  intro h1 h2
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2⟩

end OMA.R_mo_237860_R1
