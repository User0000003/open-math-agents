import OMAStatements.S_mo_272730

-- Reduction mo-272730.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_272730_R1

open OMA.S_mo_272730

def H1 : Prop := Continuous cusp

def H2 : Prop := ¬ DifferentiableAt ℝ cusp 0

def H3 : Prop := ∀ x, x 0 ≠ 0 → DifferentiableAt ℝ cusp x

def H4 : Prop := (LinearMap.toMatrix (Pi.basisFun ℝ (Fin 4)) (Pi.basisFun ℝ (Fin 4))
        (fderiv ℝ cusp x).toLinearMap).det = 0

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_272730.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_272730_R1
