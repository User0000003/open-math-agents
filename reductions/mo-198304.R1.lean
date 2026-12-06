import OMAStatements.S_mo_198304

-- Reduction mo-198304.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_198304_R1

open OMA.S_mo_198304

def H1 : Prop := ∀ n : ℕ, 0 < n →
      (∀ c : ℂ, examplePolynomial n ≠ C c)

def H2 : Prop := ∀ n : ℕ, ∀ (m : ℕ) (f : Fin m → MvPolynomial (Fin n) ℂ),
        (∑ i, (f i).totalDegree) = n - 1 →
        Ideal.span (Set.range f) ≠ ⊤ → examplePolynomial n ∉ Ideal.span (Set.range f)

theorem main : H1 → H2 → type_of% @OMA.S_mo_198304.main := by
  intro h1 h2
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2⟩

end OMA.R_mo_198304_R1
