import OMAStatements.S_mo_230963

-- Reduction mo-230963.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_230963_R1

open OMA.S_mo_230963

def H1 : Prop := ∀ {lam L α : ℝ}, 0 < lam → 0 < L → 0 < α →
      (∀ x : ℝ, -(deriv (deriv (u lam L α)) x) + lam * u lam L α x = 0)

def H2 : Prop := ∀ {lam L α : ℝ}, (-(deriv (u lam L α) 0) = α)

def H3 : Prop := ∀ {lam L α : ℝ}, (deriv (u lam L α) L = α)

def H4 : Prop := ∀ {lam L α : ℝ}, (∀ x ∈ Set.Icc (0 : ℝ) L, u lam L α x ≤ u lam L α 0) ∧ (u lam L α 0 = α / Real.sqrt lam *
        (Real.cosh (Real.sqrt lam * L / 2) / Real.sinh (Real.sqrt lam * L / 2))) ∧ (u 1 1 1 0 > 1) ∧ (∀ {lam' α' : ℝ}, 0 < lam' → 0 < α' → ∀ M : ℝ, ∃ L' : ℝ, 0 < L' ∧
        M < α' / Real.sqrt lam' *
          (Real.cosh (Real.sqrt lam' * L' / 2) / Real.sinh (Real.sqrt lam' * L' / 2)))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_230963.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_230963_R1
