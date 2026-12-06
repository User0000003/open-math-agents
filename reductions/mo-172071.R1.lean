import OMAStatements.S_mo_172071

-- Reduction mo-172071.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_172071_R1

open OMA.S_mo_172071

def H1 : Prop := P.eval 0 = 0

def H2 : Prop := P.eval 1 = 0

def H3 : Prop := Q.Monic

def H4 : Prop := Q.eval ((0 - 1 : ℚ) ^ 2) = 0 ∧ Q.coeff 0 = -1 ∧ P.discr = 1

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_172071.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_172071_R1
