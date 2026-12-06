import OMAStatements.S_mo_199158

-- Reduction mo-199158.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_199158_R1

open OMA.S_mo_199158

def H1 : Prop := Q1

def H2 : Prop := Q2

theorem main : H1 → H2 → type_of% @OMA.S_mo_199158.main := by
  intro h1 h2
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2⟩

end OMA.R_mo_199158_R1
