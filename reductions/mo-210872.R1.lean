import OMAStatements.S_mo_210872

-- Reduction mo-210872.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_210872_R1

open OMA.S_mo_210872

def H1 : Prop := ∀ n L : ℕ, (∀ m, (mass n L m : ℤ)=(law n L).coeff m)

def H2 : Prop := ∀ n L : ℕ, (∑ x : Box n L,(hits x).card) = meanCount n L

def H3 : Prop := ∀ n L : ℕ, 2*tail n L ≤ (labels n).card*((labels n).card-1)*(2*L+1)^(n-2)

def H4 : Prop := ∀ n L : ℕ, mass n L 1 ≤ meanCount n L ∧ meanCount n L ≤ mass n L 1 + (labels n).card*((labels n).card-1)*(2*L+1)^(n-2)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_210872.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_210872_R1
