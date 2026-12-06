import OMAStatements.S_mo_230748

-- Reduction mo-230748.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_230748_R1

open OMA.S_mo_230748

def H1 : Prop := ∀ a b c d e f : ℝ, (∀ x y : ℝ, a+b*x+c*y+d*x^2+e*x*y+f*y^2 = 2*d*y^2+2*f*x^2) →
    a=0

def H2 : Prop := ∀ a b c d e f : ℝ, b=0

def H3 : Prop := ∀ a b c d e f : ℝ, c=0

def H4 : Prop := ∀ a b c d e f : ℝ, d=0 ∧ e=0 ∧ f=0

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_230748.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_230748_R1
