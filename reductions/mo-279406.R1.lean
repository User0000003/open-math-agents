import OMAStatements.S_mo_279406

-- Reduction mo-279406.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_279406_R1

open OMA.S_mo_279406

def H1 : Prop := ∀ n : ℕ, 0 < n →
    (∃ F G : Polynomial (MvPolynomial (Fin 5) ℤ), ∀ (K : Type) [Field K] (W : WeierstrassCurve K),
      W.Φ n = F.map (MvPolynomial.eval₂Hom (Int.castRingHom K) ![W.a₁, W.a₂, W.a₃, W.a₄, W.a₆]) ∧
      W.ΨSq n = G.map (MvPolynomial.eval₂Hom (Int.castRingHom K) ![W.a₁, W.a₂, W.a₃, W.a₄, W.a₆]))

def H2 : Prop := ∀ n : ℕ, ∀ (K : Type) [Field K] (W : WeierstrassCurve K),
      (W.Φ n).natDegree = n ^ 2

def H3 : Prop := ∀ n : ℕ, (W.Φ n).leadingCoeff = 1

def H4 : Prop := ∀ n : ℕ, ((n : K) ≠ 0 → (W.ΨSq n).natDegree = n ^ 2 - 1 ∧ (W.ΨSq n).leadingCoeff = (n : K) ^ 2)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_279406.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_279406_R1
