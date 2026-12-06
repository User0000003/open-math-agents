import OMAStatements.S_mo_279520

-- Reduction mo-279520.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_279520_R1

open OMA.S_mo_279520

def H1 : Prop := derivative P₂ = 2 * 1 * P₁ - 2 * derivative P₁

def H2 : Prop := derivative P₃ = 3 * 2 * P₂ - 3 * derivative P₂

def H3 : Prop := derivative P₄ = 4 * 3 * P₃ - 4 * derivative P₃

def H4 : Prop := derivative P₂ ≠ 2 * 1 * P₁ + 2 * derivative P₁

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_279520.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_279520_R1
