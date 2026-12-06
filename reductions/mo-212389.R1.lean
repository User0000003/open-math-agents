import OMAStatements.S_mo_212389

-- Reduction mo-212389.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_212389_R1

open OMA.S_mo_212389

def H1 : Prop := count 2 = 3

def H2 : Prop := count 3 = 8

def H3 : Prop := count 4 = 11

def H4 : Prop := count 5 = 22 ∧ count 6 = 31 ∧ count 7 = 58 ∧ count 8 = 83

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_212389.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_212389_R1
