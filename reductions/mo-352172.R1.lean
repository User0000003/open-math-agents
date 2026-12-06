import OMAStatements.S_mo_352172

-- Reduction mo-352172.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_352172_R1

open OMA.S_mo_352172

def H1 : Prop := ∀ t x : ℝ, HasDerivAt (fun z : ℝ => x^3-3*z*x) (-3*x) t

def H2 : Prop := ∀ t x : ℝ, HasDerivAt (fun z : ℝ => z^3-3*t*z) (3*x^2-3*t) x

def H3 : Prop := ∀ t x : ℝ, HasDerivAt (fun z : ℝ => 3*z^2-3*t) (6*x) x

def H4 : Prop := ∀ t x : ℝ, -3*x+(1/2)*(6*x)=0

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_352172.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_352172_R1
