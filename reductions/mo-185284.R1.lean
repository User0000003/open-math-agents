import OMAStatements.S_mo_185284

-- Reduction mo-185284.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_185284_R1

open OMA.S_mo_185284

def H1 : Prop := ∀ (k n : ℕ) (p : Fin n → MvPolynomial (Fin k) ℝ), Continuous (secant p)

def H2 : Prop := ∀ (k n : ℕ) (p : Fin n → MvPolynomial (Fin k) ℝ), (∀ x v : Domain k, ∀ h : ℝ,
      polyMap p (x + h • v) - polyMap p x = h • secant p (x,v,h))

def H3 : Prop := ∀ (k n : ℕ) (p : Fin n → MvPolynomial (Fin k) ℝ), (∀ (x v : Domain k) (i : Fin n),
      HasDerivAt (fun h : ℝ => polyMap p (x + h • v) i) (secant p (x,v,0) i) 0)

def H4 : Prop := ∀ (k n : ℕ) (p : Fin n → MvPolynomial (Fin k) ℝ), (∀ (x v : Domain k) (L : Domain k →L[ℝ] Values n),
      HasFDerivAt (polyMap p) L x → secant p (x,v,0) = L v) ∧ (∀ (S : Set (Domain k)) (D : ℝ) (v₀ : Domain k),
      IsCompact S → S.Nonempty → 0 ≤ D → ‖v₀‖ = 1 →
      (∀ x ∈ S, ∀ y ∈ S, ‖y - x‖ ≤ D) →
      ∃ δ : ℝ, 0 ≤ δ ∧
        (∃ z ∈ secantDomain S D, δ = ‖secant p z‖) ∧
        (∀ x ∈ S, ∀ y ∈ S, δ * ‖y - x‖ ≤ ‖polyMap p y - polyMap p x‖) ∧
        (δ = 0 ↔
          (∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ polyMap p x = polyMap p y) ∨
          ∃ x ∈ S, ∃ v : Domain k, ‖v‖ = 1 ∧ secant p (x,v,0) = 0))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_185284.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_185284_R1
