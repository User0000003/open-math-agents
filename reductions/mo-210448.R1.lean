import OMAStatements.S_mo_210448

-- Reduction mo-210448.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_210448_R1

open OMA.S_mo_210448

def H1 : Prop := (∀ m n : ℕ, m ≠ n → ip (o m) (o n) = 0)

def H2 : Prop := (∀ n : ℕ, o n n = 1 ∧ ∀ k : ℕ, n < k → o n k = 0)

def H3 : Prop := LinearIndependent K o

def H4 : Prop := Submodule.span K (Set.range o) = ⊤

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_210448.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_210448_R1
