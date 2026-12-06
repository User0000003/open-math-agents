import OMAStatements.S_mo_348654

-- Reduction mo-348654.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_348654_R1

open OMA.S_mo_348654

def H1 : Prop := ∀ α β : ℝ, Continuous (fun t : ℝ => axisRotation (t * α))

def H2 : Prop := ∀ α β : ℝ, Continuous (fun t : ℝ => axisRotation (t * β))

def H3 : Prop := ∀ α β : ℝ, axisRotation 0 = 1

def H4 : Prop := ∀ α β : ℝ, (∀ t, (axisRotation (t * α))ᵀ * axisRotation (t * α) = 1 ∧
      (axisRotation (t * α)).det = 1 ∧
      (axisRotation (t * β))ᵀ * axisRotation (t * β) = 1 ∧
      (axisRotation (t * β)).det = 1 ∧
      axisRotation (t * α) * axisRotation (t * β) = axisRotation (t * β) * axisRotation (t * α))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_348654.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_348654_R1
