import OMAStatements.S_mo_372134

-- Reduction mo-372134.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_372134_R1

open OMA.S_mo_372134

def H1 : Prop := ∀ n : ℕ, 0 < n → ArithmeticFunction.sigma 1 n = 2 * n →
    (E n).Δ ≠ 0

def H2 : Prop := ∀ n : ℕ, (E n).c₄ ^ 3 / (E n).Δ =
      16 ^ 2 * ((n : ℚ) ^ 2 + 2 * n + 4) ^ 3 / ((2 * n) ^ 2 * (n + 2) ^ 2)

def H3 : Prop := ∀ n : ℕ, (E n).toAffine.Equation (n : ℚ) 0

def H4 : Prop := ∀ n : ℕ, (E n).toAffine.Equation (-2 : ℚ) 0

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_372134.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_372134_R1
