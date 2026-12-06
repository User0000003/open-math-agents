import OMAStatements.S_mo_359899

-- Reduction mo-359899.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_359899_R1

open OMA.S_mo_359899

def H1 : Prop := (board 1).card = 2

def H2 : Prop := (board 2).card = 15

def H3 : Prop := (board 3).card = 417

def H4 : Prop := (torus 3).card = 334

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_359899.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_359899_R1
