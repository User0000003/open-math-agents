import OMAStatements.S_mo_370424

-- Reduction mo-370424.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_370424_R1

open OMA.S_mo_370424

def H1 : Prop := IsPeriod (Cox (leA 1)) 3

def H2 : Prop := IsPeriod (Cox (leA 2)) 8

def H3 : Prop := IsPeriod (Cox leB2) 10

def H4 : Prop := IsPeriod (Cox leG2) 14

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_370424.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_370424_R1
