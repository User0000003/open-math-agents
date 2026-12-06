import OMAStatements.S_mo_268901

-- Reduction mo-268901.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_268901_R1

open OMA.S_mo_268901

def H1 : Prop := remainderProperty 79 859 [0, 65, 385, 490, 491, 621, 624, 764, 846]

def H2 : Prop := remainderProperty 139 461 [0, 322]

def H3 : Prop := remainderProperty 229 95419 [0, 30369, 40016, 46892, 57264]

def H4 : Prop := remainderProperty 263 967 [0, 474, 493]

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_268901.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_268901_R1
