import OMAStatements.S_mo_231263

-- Reduction mo-231263.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_231263_R1

open OMA.S_mo_231263

def H1 : Prop := ∀ d : ℕ, Function.Injective (@off d)

def H2 : Prop := ∀ d : ℕ, (∀ (v w : Fin d → ℝ) (c : ℝ), off (v + c • w) = off v + c • off w)

def H3 : Prop := ∀ d : ℕ, (∀ X : Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ,
      (∃ v, off v = X) ↔
      X.transpose = -X ∧ (∀ i j, X (.inl i) (.inl j) = 0) ∧
        X (.inr ()) (.inr ()) = 0)

def H4 : Prop := ∀ d : ℕ, (∀ (A : Matrix (Fin d) (Fin d) ℝ), A.transpose = -A →
      ∀ v, block A 0 * off v - off v * block A 0 = off (A.mulVec v)) ∧ (∀ (Q : Matrix (Fin d) (Fin d) ℝ),
      Q ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ →
      ∀ v, block Q 1 * off v * (block Q 1).transpose = off (Q.mulVec v))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_231263.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_231263_R1
