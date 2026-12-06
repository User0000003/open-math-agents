import OMAStatements.S_mo_273868

-- Reduction mo-273868.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_273868_R1

open OMA.S_mo_273868

def H1 : Prop := ∀ n : ℕ, 0 < n →
    (∀ (R : Type) [Ring R] [Finite R], Nat.card R = n → Nat.card Rˣ ≤ maxUnits n)

def H2 : Prop := ∀ n : ℕ, (∃ (R : Type) (_ : Ring R), Finite R ∧ Nat.card R = n ∧ Nat.card Rˣ = maxUnits n)

def H3 : Prop := ∀ n : ℕ, (∀ (R S : Type) [Ring R] [Ring S] [Finite R] [Finite S], Nat.card R = n → Nat.card S = n →
      Nat.card Rˣ = maxUnits n → Nat.card Sˣ = maxUnits n → Nonempty (R ≃+* S))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_273868.main := by
  intro h1 h2 h3
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3⟩

end OMA.R_mo_273868_R1
