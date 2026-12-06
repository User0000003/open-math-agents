import OMAStatements.S_mo_310870

-- Reduction mo-310870.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_310870_R1

open OMA.S_mo_310870

def H1 : Prop := count 2 3 2 = 24

def H2 : Prop := count 3 4 2 = 384

def H3 : Prop := count 3 4 3 = 0

def H4 : Prop := count 2 5 3 = 320 ∧ count 2 6 4 = 960

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_310870.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_310870_R1
