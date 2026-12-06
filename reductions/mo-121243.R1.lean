import OMAStatements.S_mo_121243

-- Reduction mo-121243.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_121243_R1

open OMA.S_mo_121243

def H1 : Prop := ∀ n : ℕ, 0 < n →
    (Odd n → (adjacency n).det = 0)

def H2 : Prop := ∀ n : ℕ, (Even n → (adjacency n).det = 1 ∨ (adjacency n).det = -1 ∨ (adjacency n).det = 0)

theorem main : H1 → H2 → type_of% @OMA.S_mo_121243.main := by
  intro h1 h2
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2⟩

end OMA.R_mo_121243_R1
