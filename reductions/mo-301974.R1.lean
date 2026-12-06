import OMAStatements.S_mo_301974

-- Reduction mo-301974.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_301974_R1

open OMA.S_mo_301974

def H1 : Prop := (∀ x : ℝ, 0 < Real.exp (2*Real.sin x))

def H2 : Prop := (∀ x : ℝ, Real.exp (2*Real.sin (x+2*Real.pi)) = Real.exp (2*Real.sin x))

def H3 : Prop := HasDerivAt (fun x : ℝ => Real.exp (-Real.sin x)) (-1) 0

def H4 : Prop := (∀ x : ℝ, HasDerivAt (fun _ : ℝ => (1:ℝ)) 0 x)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_301974.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_301974_R1
