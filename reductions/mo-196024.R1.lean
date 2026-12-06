import OMAStatements.S_mo_196024

-- Reduction mo-196024.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_196024_R1

open OMA.S_mo_196024

def H1 : Prop := ∀ k : ℕ, 0 < k →
    Threshold k ((k + 1) ^ 2)

def H2 : Prop := ∀ k : ℕ, ∀ n : ℕ, Threshold k n → 2 * k + 1 ≤ n

theorem main : H1 → H2 → type_of% @OMA.S_mo_196024.main := by
  intro h1 h2
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2⟩

end OMA.R_mo_196024_R1
