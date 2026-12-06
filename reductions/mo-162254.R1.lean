import OMAStatements.S_mo_162254

-- Reduction mo-162254.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_162254_R1

open OMA.S_mo_162254

def H1 : Prop := (∑ i, jumpX i) = 0

def H2 : Prop := (∀ i, 0 ≤ jumpK₁ i ∧ 0 ≤ jumpK₂ i ∧
      0 < terminalV₁ i ∧ 0 < terminalV₂ i)

def H3 : Prop := (∑ i, terminalV₁ i) ≤ 6

def H4 : Prop := (∑ i, terminalV₂ i) ≤ 6 ∧ (∀ i, (terminalV₂ i - 3) * jumpX i -
      (terminalV₁ i - 3) * jumpX i = 1)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_162254.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_162254_R1
