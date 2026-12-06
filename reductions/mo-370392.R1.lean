import OMAStatements.S_mo_370392

-- Reduction mo-370392.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_370392_R1

open OMA.S_mo_370392

def H1 : Prop := ∀ L : ℝ, 0 < L →
  (∀ n : ℕ, moment L n = (1 - (-1 : ℝ)^(n+1)) * L^n / (2*((n:ℝ)+1)))

def H2 : Prop := ∀ L : ℝ, moment L 1 = 0

def H3 : Prop := ∀ L : ℝ, moment L 4 - 3 * (moment L 2)^2 = -(2/15)*L^4

def H4 : Prop := ∀ L : ℝ, moment L 4 ≠ 3 * (moment L 2)^2

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_370392.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_370392_R1
