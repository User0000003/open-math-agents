import OMAStatements.S_mo_323880

-- Reduction mo-323880.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_323880_R1

open OMA.S_mo_323880

def H1 : Prop := ∀ (u : ℝ → ℝ → ℝ) (p q f : ℝ → ℝ) (rho E : ℝ), (∀ t, u t 0 = 0 ∧ u t 1 = 0) →
    (∀ x, u 0 x = p x) →
    (∀ x, deriv (fun t => u t x) 0 = q x) →
    (∀ x, rho * deriv (deriv (fun t => u t x)) 0 -
      E * deriv (deriv (u 0)) x = f x) →
    q 0 = 0

def H2 : Prop := ∀ (u : ℝ → ℝ → ℝ) (p q f : ℝ → ℝ) (rho E : ℝ), q 1 = 0

def H3 : Prop := ∀ (u : ℝ → ℝ → ℝ) (p q f : ℝ → ℝ) (rho E : ℝ), f 0 = -E * deriv (deriv p) 0

def H4 : Prop := ∀ (u : ℝ → ℝ → ℝ) (p q f : ℝ → ℝ) (rho E : ℝ), f 1 = -E * deriv (deriv p) 1

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_323880.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_323880_R1
