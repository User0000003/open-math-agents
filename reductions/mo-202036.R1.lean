import OMAStatements.S_mo_202036

-- Reduction mo-202036.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_202036_R1

open OMA.S_mo_202036

def H1 : Prop := P 0 = 1

def H2 : Prop := P 1 = Polynomial.X + 2

def H3 : Prop := (∀ n : ℕ, P n ≠ 0 ∧ (∃ f : R, P n = f.comp (P 1)) ∧
      P n * P (n+2) = P (n+1)^2 - 1)

def H4 : Prop := ¬ (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) ∣
      (MvPolynomial.X (1 : Fin 2))^2 - 1

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_202036.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_202036_R1
