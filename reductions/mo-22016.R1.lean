import OMAStatements.S_mo_22016

-- Reduction mo-22016.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_22016_R1

open OMA.S_mo_22016

def H1 : Prop := ∀ L : ℝ, 0 ≤ L →
    answer L ∈ Icc (0:ℝ) 1

def H2 : Prop := ∀ L : ℝ, IsLeast {r | 0 ≤ r ∧ feasible L r} (answer L)

def H3 : Prop := ∀ L : ℝ, (∀ n : ℕ, 0<n → answer L ≤ meshRadius L n ∧ meshRadius L n ≤ answer L+L/(2*n))

def H4 : Prop := ∀ L : ℝ, (L ≤ 2*π/3 → answer L = (1-L/(2*π))/2)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_22016.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_22016_R1
