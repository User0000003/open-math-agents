import OMAStatements.S_mo_336756

-- Reduction mo-336756.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_336756_R1

open OMA.S_mo_336756

def H1 : Prop := M 1 = 1

def H2 : Prop := M 2 = 2

def H3 : Prop := M 3 = 6

def H4 : Prop := M 4 = 30 ∧ M 5 = 212 ∧ M 6 = 1924

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_336756.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_336756_R1
