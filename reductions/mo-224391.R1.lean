import OMAStatements.S_mo_224391

-- Reduction mo-224391.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_224391_R1

open OMA.S_mo_224391

def H1 : Prop := ∀ n : ℕ, 1 ≤ n →
    (∃ S, Admissible n S ∧ S.card = 6 * n ^ 2 - 2)

def H2 : Prop := ∀ n : ℕ, ∀ S, Admissible n S → 6 * n ^ 2 - 2 ≤ S.card

theorem main : H1 → H2 → type_of% @OMA.S_mo_224391.main := by
  intro h1 h2
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2⟩

end OMA.R_mo_224391_R1
