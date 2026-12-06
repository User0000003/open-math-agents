import OMAStatements.S_mo_260279

-- Reduction mo-260279.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_260279_R1

open OMA.S_mo_260279

def H1 : Prop := d⁄dX ℚ (d⁄dX ℚ z) = -(X ^ 2 * z)

def H2 : Prop := d⁄dX ℚ (-(d⁄dX ℚ z) * z⁻¹) = (-(d⁄dX ℚ z) * z⁻¹) ^ 2 + X ^ 2

def H3 : Prop := coeff 4 z = -1 / 12

def H4 : Prop := coeff 8 z = 1 / 672 ∧ coeff 12 z = -1 / 88704

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_260279.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_260279_R1
