import OMAStatements.S_mo_249374

-- Reduction mo-249374.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_249374_R1

open OMA.S_mo_249374

def H1 : Prop := H1Vanishes 1

def H2 : Prop := (∀ P : MvPolynomial (Fin 2) ℂ, xx * pstar P ∈ H0 1)

def H3 : Prop := (∀ g ∈ H0 1, ∃! P : MvPolynomial (Fin 2) ℂ, xx * pstar P = g)

def H4 : Prop := (∀ P Q : MvPolynomial (Fin 2) ℂ, xx * pstar (P * Q) = pstar P * (xx * pstar Q)) ∧ (∀ P : MvPolynomial (Fin 2) ℂ, sigma (xx * pstar P) = xx * pstar (rho1 P))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_249374.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_249374_R1
