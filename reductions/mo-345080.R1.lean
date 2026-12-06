import OMAStatements.S_mo_345080

-- Reduction mo-345080.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_345080_R1

open OMA.S_mo_345080

def H1 : Prop := ∀ (k d : ℕ), Finite (Quotient (treeWalkSetoid k d))

def H2 : Prop := ∀ (k d : ℕ), Nat.card (Quotient (treeWalkSetoid k d)) ≤ Nat.choose (2 * k) k * d ^ k

def H3 : Prop := ∀ (k d : ℕ), Nat.card (Quotient (treeWalkSetoid k d)) ≤ (4 * d) ^ k

def H4 : Prop := ∀ (k d : ℕ), (Nat.card (Quotient (treeWalkSetoid k d)) : ℝ) ≤
        (4 * max (d : ℝ) (Real.log k)) ^ k

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_345080.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_345080_R1
