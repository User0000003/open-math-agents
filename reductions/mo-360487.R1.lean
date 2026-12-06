import OMAStatements.S_mo_360487

-- Reduction mo-360487.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_360487_R1

open OMA.S_mo_360487

def H1 : Prop := ∀ d : ℕ, 2 ≤ d →
      (∀ z : Fin d → ℤ, (∀ i : Fin d, |z i| ≤ ((2 ^ (d - 2) + 1 : ℕ) : ℤ)) →
        z ∈ subsetSums d)

def H2 : Prop := ∀ d : ℕ, (∀ x : Fin d → ℝ, norm2 x = 1 →
        ∃ u ∈ Vsum d, norm2 (x - u) ≤ Real.sqrt (d : ℝ) / ((2 ^ (d - 2) + 1 : ℕ) : ℝ))

def H3 : Prop := ∀ d : ℕ, (∀ u ∈ Vsum d,
        ∃ u' ∈ Vsum d, u' ≠ u ∧
          norm2 (u - u') ≤ 3 * Real.sqrt (d : ℝ) / ((2 ^ (d - 2) + 1 : ℕ) : ℝ))

def H4 : Prop := ∀ d : ℕ, (∀ z ∈ subsetSums d, ∀ i : Fin d, |z i| ≤ ((3 ^ (d - 1) : ℕ) : ℤ)) ∧ (∃ z ∈ subsetSums d, ∃ i : Fin d, z i = ((3 ^ (d - 1) : ℕ) : ℤ))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_360487.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_360487_R1
