import OMAStatements.S_mo_179522

-- Reduction mo-179522.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_179522_R1

open OMA.S_mo_179522

def H1 : Prop := ∀ m : ℕ, 1 ≤ m →
      IsGδ (UmUltra m)

def H2 : Prop := ∀ m : ℕ, Dense (UmUltra m)

def H3 : Prop := ∀ m : ℕ, Uncountable (UmUltra m)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_179522.main := by
  intro h1 h2 h3
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3⟩

end OMA.R_mo_179522_R1
