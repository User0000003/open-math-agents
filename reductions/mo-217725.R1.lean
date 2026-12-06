import OMAStatements.S_mo_217725

-- Reduction mo-217725.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_217725_R1

open OMA.S_mo_217725

def H1 : Prop := ∀ (n : ℕ) (x : ℂ) (ζ : Fin (n + 1) → ℂ), (∀ j, ζ j ≠ 0) →
    (1 - X) ^ (2 * n + 2) - C (x ^ 2) * X * eulerian (2 * n + 1) =
      (∏ j, (1 - C (ζ j) * X) * (1 - C (ζ j)⁻¹ * X)) →
    x ^ 2 = ∑ j, (ζ j + (ζ j)⁻¹ - 2)

def H2 : Prop := ∀ (n : ℕ) (x : ℂ) (ζ : Fin (n + 1) → ℂ), x ^ 2 = (-1 : ℂ) ^ n * (∏ j, (ζ j + (ζ j)⁻¹ - 2)) / ((2 * n + 1).factorial : ℂ)

def H3 : Prop := ∀ (n : ℕ) (x : ℂ) (ζ : Fin (n + 1) → ℂ), ∀ j, ζ j * (eulerian (2 * n + 1)).eval (ζ j) ≠ 0

def H4 : Prop := ∀ (n : ℕ) (x : ℂ) (ζ : Fin (n + 1) → ℂ), x ^ 2 = (1 - ζ j) ^ (2 * n + 2) / (ζ j * (eulerian (2 * n + 1)).eval (ζ j))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_217725.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_217725_R1
