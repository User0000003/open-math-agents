import OMAStatements.S_mo_187801

-- Reduction mo-187801.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_187801_R1

open OMA.S_mo_187801

def H1 : Prop := points.card = 5

def H2 : Prop := (points.image Prod.fst).card = 5

def H3 : Prop := ∀ p ∈ points, 0 < p.1

def H4 : Prop := 0 < p.2 ∧ onCurve p

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_187801.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_187801_R1
