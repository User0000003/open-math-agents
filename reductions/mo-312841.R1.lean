import OMAStatements.S_mo_312841

-- Reduction mo-312841.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_312841_R1

open OMA.S_mo_312841

def H1 : Prop := ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ), A.PosDef → B.PosDef →
    (geomMean A B).PosDef

def H2 : Prop := ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ), geomMean A B * A⁻¹ * geomMean A B = B

def H3 : Prop := ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ), (∀ X : Matrix (Fin n) (Fin n) ℂ, X.PosDef → X * A⁻¹ * X = B → X = geomMean A B)

def H4 : Prop := ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ), (∀ X : Matrix (Fin n) (Fin n) ℂ, X.PosDef → (X * A⁻¹ * X = B ↔ X⁻¹ * A * X⁻¹ * B = 1))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_312841.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_312841_R1
