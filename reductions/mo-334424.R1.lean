import OMAStatements.S_mo_334424

-- Reduction mo-334424.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_334424_R1

open OMA.S_mo_334424

def H1 : Prop := (∀ (d m X : ℕ) (Q R : Fin m → MvPolynomial (Fin d) ℤ),
    (2*X+1)^d ≤ (hits (rationalValue Q R) X).card)

def H2 : Prop := ∀ d : ℕ, (∀ c : ℤ, exampleDen d ≠ MvPolynomial.C c)

def H3 : Prop := (∀ x : Fin (d+1) → ℝ, 0 < MvPolynomial.eval₂ (Int.castRingHom ℝ) x (exampleDen d))

def H4 : Prop := ∀ X : ℕ, (hits (rationalValue (fun _ : Fin 1 => exampleDen d)
        (fun _ : Fin 1 => exampleDen d)) X).card = (2*X+1)^(d+2)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_334424.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_334424_R1
