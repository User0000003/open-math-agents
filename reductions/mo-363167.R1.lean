import OMAStatements.S_mo_363167

-- Reduction mo-363167.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_363167_R1

open OMA.S_mo_363167

def H1 : Prop := (∀ (A : Finset ℕ) (f : ℝ[X]), ordinarySOS A f ↔
      ∃ Q : Matrix A A ℝ, Q.PosSemidef ∧
        ∀ k, f.coeff k = ∑ i : A, ∑ j : A, if i.val + j.val = k then Q i j else 0)

def H2 : Prop := 0 ∈ exponents

def H3 : Prop := supported (sumSupport exponents) examplePoly

def H4 : Prop := (∀ x : ℝ, 0 ≤ examplePoly.eval x) ∧ ¬ weightedSOS exponents examplePoly

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_363167.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_363167_R1
