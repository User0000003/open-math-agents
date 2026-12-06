import OMAStatements.S_mo_372973

-- Reduction mo-372973.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_372973_R1

open OMA.S_mo_372973

def H1 : Prop := maxN 1 = 1

def H2 : Prop := maxN 2 = 3

def H3 : Prop := maxN 3 = 20

def H4 : Prop := maxN 4 = 168 ∧ maxN 5 = 660 ∧ maxN 6 = 3960

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_372973.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_372973_R1
