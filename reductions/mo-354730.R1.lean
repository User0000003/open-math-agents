import OMAStatements.S_mo_354730

-- Reduction mo-354730.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_354730_R1

open OMA.S_mo_354730

def H1 : Prop := Real.exp (-(0:ℝ)) = 1

def H2 : Prop := (∀ s t : ℝ, Real.exp (-(s+t)) = Real.exp (-s)*Real.exp (-t))

def H3 : Prop := (∀ t : ℝ, HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-t)) t)

def H4 : Prop := (∀ t : ℝ, 0 < t → 0 < Real.exp (-t) ∧ Real.exp (-t) < 1)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_354730.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_354730_R1
