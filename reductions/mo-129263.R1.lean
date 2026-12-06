import OMAStatements.S_mo_129263

-- Reduction mo-129263.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_129263_R1

open OMA.S_mo_129263

def H1 : Prop := ∀ i ∈ U, ∀ j ∈ U, i ≠ j →
      prob (fun A => i ∈ A) = 1 / 3

def H2 : Prop := ∀ i ∈ U, ∀ j ∈ U, prob (fun A => i ∈ A ∧ j ∈ A) = 1 / 3 * (1 / 3)

theorem main : H1 → H2 → type_of% @OMA.S_mo_129263.main := by
  intro h1 h2
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2⟩

end OMA.R_mo_129263_R1
