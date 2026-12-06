import OMAStatements.S_mo_187396

-- Reduction mo-187396.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_187396_R1

open OMA.S_mo_187396

def H1 : Prop := ∀ n : ℕ, 1 ≤ n →
    ((1 - (1 / 2 : ℝ)) * ∑ i ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ i =
        (1 / 2 : ℝ) * ∑ i ∈ Finset.range (n + 1), (1 - 1 / 2 : ℝ) ^ i)

def H2 : Prop := ∀ n : ℕ, ((1 - ((n : ℝ) + 1) / ((n : ℝ) + 2)) * ∑ i ∈ Finset.range (n + 1), (1 : ℝ) ^ i =
        (((n : ℝ) + 1) / ((n : ℝ) + 2)) * ∑ i ∈ Finset.range (n + 1), (1 - 1 : ℝ) ^ i)

def H3 : Prop := ∀ n : ℕ, (∀ p : ℝ, (1 - p) * ∑ i ∈ Finset.range (1 + 1), (3 * p - 1) ^ i =
        p * ∑ i ∈ Finset.range (1 + 1), (1 - (3 * p - 1)) ^ i)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_187396.main := by
  intro h1 h2 h3
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3⟩

end OMA.R_mo_187396_R1
