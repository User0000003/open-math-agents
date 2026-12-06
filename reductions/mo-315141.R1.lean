import OMAStatements.S_mo_315141

-- Reduction mo-315141.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_315141_R1

open OMA.S_mo_315141

def H1 : Prop := MemLInfL1 e

def H2 : Prop := MemLInfL1Swap e

def H3 : Prop := (∀ p q : ℝ, 1 ≤ p → 1 ≤ q → ¬ MemLpLqFinite e p q)

def H4 : Prop := (∀ p : ℝ, 1 ≤ p → ¬ MemLpLInf e p)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_315141.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_315141_R1
