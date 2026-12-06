import OMAStatements.S_mo_280634

-- Reduction mo-280634.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_280634_R1

open OMA.S_mo_280634

def H1 : Prop := ∀ t : ℚ, (f t).eval 1 = 0

def H2 : Prop := ∀ t : ℚ, (f t).derivative.eval 1 = 0

def H3 : Prop := ∀ t : ℚ, (f t).derivative.derivative.eval 1 = 12*(t-1)

def H4 : Prop := ∀ t : ℚ, (f 1).derivative.derivative.derivative.eval 1 = -36

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_280634.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_280634_R1
