import OMAStatements.S_mo_306651

-- Reduction mo-306651.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_306651_R1

open OMA.S_mo_306651

def H1 : Prop := ((exponent : ℝ≥0∞) ≤ worst ∧ worst ≤ radialExp)

def H2 : Prop := (∀ z ∈ Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1, (exponent : ℝ≥0∞) ≤ smallest z)

def H3 : Prop := (∀ᵐ z : Point, smallest z ≤ vertExp)

def H4 : Prop := vertExp < radialExp

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_306651.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_306651_R1
