import OMAStatements.S_mo_288056

-- Reduction mo-288056.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_288056_R1

open OMA.S_mo_288056

def H1 : Prop := walkProb 0 [] = 1

def H2 : Prop := walkProb 1 [1] = 1

def H3 : Prop := walkProb 2 [2] = 1 / 2

def H4 : Prop := walkProb 2 [1, 1] = 1 / 2 ∧ walkProb 3 [3] = 1 / 4 ∧ walkProb 3 [2, 1] = 1 / 2 ∧ walkProb 3 [1, 1, 1] = 1 / 4 ∧ walkProb 4 [4] = 3 / 24 ∧ walkProb 4 [3, 1] = 7 / 24 ∧ walkProb 4 [2, 2] = 4 / 24 ∧ walkProb 4 [2, 1, 1] = 7 / 24 ∧ walkProb 4 [1, 1, 1, 1] = 3 / 24

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_288056.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_288056_R1
