import OMAStatements.S_mo_146285

-- Reduction mo-146285.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_146285_R1

open OMA.S_mo_146285

def H1 : Prop := ∀ n : ℕ, 1 ≤ n →
    (∑ k ∈ Finset.range n, (1 : ℚ) / (((n - k : ℕ) : ℚ) * (n.choose k : ℚ))
      = 1 / n * ∑ k ∈ Finset.range n, (1 : ℚ) / ((n - 1).choose k))

def H2 : Prop := ∀ n : ℕ, (∑ k ∈ Finset.range n, (1 : ℚ) / (((n - k : ℕ) : ℚ) * (n.choose k : ℚ))
      = 1 / 2 ^ n * ∑ k ∈ Finset.Icc 1 n, (2 : ℚ) ^ k / k)

theorem main : H1 → H2 → type_of% @OMA.S_mo_146285.main := by
  intro h1 h2
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2⟩

end OMA.R_mo_146285_R1
