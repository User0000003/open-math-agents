import OMAStatements.S_mo_182819

-- Reduction mo-182819.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_182819_R1

open OMA.S_mo_182819

def H1 : Prop := ∀ n : ℕ, 0 < n →
    (family ℤ n).natDegree = 2*n

def H2 : Prop := ∀ n : ℕ, (family ℤ n).coeff n = 3

def H3 : Prop := ∀ n : ℕ, (∀ j ≤ 2*n, (family ℤ n).coeff j = (family ℤ n).coeff (2*n-j))

def H4 : Prop := ∀ n : ℕ, (∀ j, |(family ℤ n).coeff j| ≤ 3) ∧ Irreducible (family ℚ n) ∧ ∀ z : ℂ, ‖z‖ = 1 → (family ℂ n).eval z ≠ 0

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_182819.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_182819_R1
