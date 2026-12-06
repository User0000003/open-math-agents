import OMAStatements.S_mo_150490

-- Reduction mo-150490.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_150490_R1

open OMA.S_mo_150490

def H1 : Prop := ∀ (M : Type) [Monoid M] (n : ℕ), 0 < n →
      ∀ (a b : Fin n → M),
      (∀ i j, Commute (a i) (a j)) →
      (∀ i j, Commute (b i) (b j)) →
      (∀ i, ¬ Commute (a i) (b i)) →
      (∀ i, a i * b i ≠ 1 ∧ b i * a i ≠ 1) →
      (∀ i, MutualInverse (a i) (b i)) →
      Submonoid.closure (Set.range a ∪ Set.range b) = ⊤ →
      (∀ x : M, ∃ y : M, x * y * x = x)

def H2 : Prop := ∀ (M : Type) [Monoid M] (n : ℕ), (∀ w : List (Fin n), MutualInverse (w.map a).prod (w.map b).prod)

theorem main : H1 → H2 → type_of% @OMA.S_mo_150490.main := by
  intro h1 h2
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2⟩

end OMA.R_mo_150490_R1
