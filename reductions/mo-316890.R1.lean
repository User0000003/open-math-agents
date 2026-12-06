import OMAStatements.S_mo_316890

-- Reduction mo-316890.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_316890_R1

open OMA.S_mo_316890

def H1 : Prop := (∀ (n : ℕ), 1≤n → ∀ (A : Mat n), binary A → A.det≠0 → ∀ i : Fin n,
      ((i.val:ℝ)+1)*(sv A i.val)^2 ≤ mass A ∧
      (((n-1 : ℕ):ℝ))^(n-1) ≤ (sv A i.val)^2*(mass A)^(n-1))

def H2 : Prop := (∀ (n : ℕ) (A : Mat n), unitUpper A → ∀ i j, |A⁻¹ i j| ≤ fibEnvelope n i j)

def H3 : Prop := (∀ (n : ℕ), unitUpper (extreme n) ∧ ‖(extreme n)⁻¹‖=‖fibEnvelope n‖ ∧
      ∀ (A : Mat n), unitUpper A → ‖A⁻¹‖ ≤ ‖(extreme n)⁻¹‖)

def H4 : Prop := (∀ (n : ℕ), 0<n → ∀ A : Mat n, unitUpper A →
      sv (extreme n) (n-1) ≤ sv A (n-1))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_316890.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_316890_R1
