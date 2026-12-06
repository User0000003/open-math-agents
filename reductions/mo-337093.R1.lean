import OMAStatements.S_mo_337093

-- Reduction mo-337093.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_337093_R1

open OMA.S_mo_337093

def H1 : Prop := (∀ x : ℝ, x ^ 3 + σ = x ↔ x = xstar ∨ x = -2 * xstar)

def H2 : Prop := (∃! x : ℝ, x ∈ Set.Icc (-1 : ℝ) 1 ∧ x ^ 3 + σ = x)

def H3 : Prop := ∀ ε : ℝ, 0 < ε →
      (∃ c : ℝ, 0 < c ∧ ∃ k : ℕ, ∀ n ≥ k,
        ENNReal.ofReal (c * 2 ^ n) ≤ Q n ε ∧ Q n ε ≤ ENNReal.ofReal (2 ^ (n + 1)))

def H4 : Prop := ¬ (∃ i₀ : ℕ, ∀ i > i₀, Q (i + 1) ε ≤ Q i ε)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_337093.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_337093_R1
