import OMAStatements.S_mo_258258

-- Reduction mo-258258.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_258258_R1

open OMA.S_mo_258258

def H1 : Prop := count 1 1 = 2

def H2 : Prop := count 2 2 = 10

def H3 : Prop := count 2 3 = 24

def H4 : Prop := count 3 3 = 264 ∧ count 3 4 = 1608

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_258258.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_258258_R1
