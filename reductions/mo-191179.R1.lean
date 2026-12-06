import OMAStatements.S_mo_191179

-- Reduction mo-191179.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_191179_R1

open OMA.S_mo_191179

def H1 : Prop := ∀ A B C : ℝ, A ≠ 0 →
  Continuous (fun z : ℝ × ℝ => u A C z.1 z.2)

def H2 : Prop := ∀ A B C : ℝ, (∀ x y, HasDerivAt (fun t => u A C t y) (2*C*x) x ∧
           HasDerivAt (fun t => u A C x t) (-2*A*y) y)

def H3 : Prop := ∀ A B C : ℝ, (∀ x y, HasDerivAt (fun t : ℝ => 2*C*t) (2*C) x ∧
           HasDerivAt (fun _ : ℝ => (2*C*x)) 0 y ∧
           HasDerivAt (fun t : ℝ => -2*A*t) (-2*A) y)

def H4 : Prop := ∀ A B C : ℝ, A*(2*C)+2*B*0+C*(-2*A)=0 ∧ u A C 0 0 + u A C 0 2 ≠ 2*u A C 0 1

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_191179.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_191179_R1
