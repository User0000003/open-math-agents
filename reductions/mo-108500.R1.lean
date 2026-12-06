import OMAStatements.S_mo_108500

-- Reduction mo-108500.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_108500_R1

open OMA.S_mo_108500

def H1 : Prop := (∀ n : ℕ, convexHull ℝ (balanced n) = quarticHull n)

def H2 : Prop := (∀ n : ℕ, convexHull ℝ (balanced n) ⊆ relaxed n)

def H3 : Prop := examplePair ∈ (relaxed 3).extremePoints ℝ

def H4 : Prop := examplePair ∉ convexHull ℝ (balanced 3)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_108500.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_108500_R1
