import OMAStatements.S_mo_179089

-- Reduction mo-179089.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_179089_R1

open OMA.S_mo_179089

def H1 : Prop := ∀ (m n p q : ℕ), n ≤ m →
    ∀ (A : Matrix (Fin p) (Fin m) ℝ) (R : Matrix (Fin m) (Fin q) ℝ)
      (T : Matrix (Fin n) (Fin m) ℝ),
      (∀ x : Fin m → ℝ, A.mulVec x ≤ 0 ↔ ∃ y : Fin q → ℝ, 0 ≤ y ∧ R.mulVec y = x) →
      ∀ z : Fin n → ℝ,
        ((∃ x : Fin m → ℝ, A.mulVec x ≤ 0 ∧ T.mulVec x = z) ↔
          ∀ r ∈ imageRows A T, dotProduct r z ≤ 0)

def H2 : Prop := ∀ (m n p q : ℕ), ((∃ x : Fin m → ℝ, A.mulVec x ≤ 0 ∧ T.mulVec x = z) ↔
          ∃ y : Fin q → ℝ, 0 ≤ y ∧ (T * R).mulVec y = z)

theorem main : H1 → H2 → type_of% @OMA.S_mo_179089.main := by
  intro h1 h2
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2⟩

end OMA.R_mo_179089_R1
