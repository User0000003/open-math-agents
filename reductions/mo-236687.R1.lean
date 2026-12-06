import OMAStatements.S_mo_236687

-- Reduction mo-236687.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_236687_R1

open OMA.S_mo_236687

def H1 : Prop := (∀ x y : ℝ, (x^2+y^2)/2 = 0 ↔ x = 0 ∧ y = 0)

def H2 : Prop := (∀ g z : ℂ, z ≠ 0 → g*z = z → g = 1)

def H3 : Prop := (∃ g : ℂ, ‖g‖ = 1 ∧ g ≠ 1 ∧ g*0 = 0)

def H4 : Prop := (∀ x y v w : ℝ, HasDerivAt (fun t : ℝ => ((x+t*v)^2+(y+t*w)^2)/2)
      (x*v+y*w) 0)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_236687.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_236687_R1
