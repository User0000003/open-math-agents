import OMAStatements.S_mo_345156

-- Reduction mo-345156.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_345156_R1

open OMA.S_mo_345156

def H1 : Prop := ContDiff ℝ ⊤ f

def H2 : Prop := (∀ x y : ℝ, HasDerivAt (fun t => f (t,y)) (4*x*(x^2+y^2)) x ∧
    HasDerivAt (fun t => f (x,t)) (4*y*(x^2+y^2)) y)

def H3 : Prop := (∀ x y : ℝ, 0 ≤ f (x,y) ∧ (f (x,y)=0 ↔ x=0 ∧ y=0) ∧
    (x^2+y^2 ≤ 1 → f (x,y) ≤ 1) ∧ (x^2+y^2=1 → f (x,y)=1))

def H4 : Prop := (∀ x y : ℝ, (4*x*(x^2+y^2)=0 ∧ 4*y*(x^2+y^2)=0) ↔ x=0 ∧ y=0) ∧ (deriv (fun x => deriv (fun t => f (t,0)) x) 0 = 0) ∧ (deriv (fun y => deriv (fun t => f (0,t)) y) 0 = 0)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_345156.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_345156_R1
