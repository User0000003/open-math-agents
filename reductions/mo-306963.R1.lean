import OMAStatements.S_mo_306963

-- Reduction mo-306963.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_306963_R1

open OMA.S_mo_306963

def H1 : Prop := ∀ (n : ℕ), 2 ≤ n → ∀ (p : V n), ‖p‖ = 1 →
    {q : V n | ‖q‖ = 1 ∧ pd p q = π/2} = {q | ‖q‖ = 1 ∧ inner ℝ p q = 0}

def H2 : Prop := ∀ (n : ℕ), ∀ q : V n, ‖q‖ = 1 → pd p q = π/2 →
      arc p q 0 = p

def H3 : Prop := ∀ (n : ℕ), arc p q (π/2) = q

def H4 : Prop := ∀ (n : ℕ), (∀ t, ‖arc p q t‖ = 1) ∧ (∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ π/2 → pd (arc p q s) (arc p q t) = t-s) ∧ ∀ t : ℝ, π/2 < t → pd p (arc p q t) < t

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_306963.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_306963_R1
