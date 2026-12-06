import OMAStatements.S_mo_141091

-- Reduction mo-141091.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_141091_R1

open OMA.S_mo_141091

def H1 : Prop := ∀ f : Circle → ℂ, Hhalf f → (∀ᵐ x ∂haar, ‖f x‖ = 1) →
    ((fun x => (f x)⁻¹) =ᵐ[haar] (fun x => (starRingEnd ℂ) (f x)))

def H2 : Prop := ∀ f : Circle → ℂ, Hhalf (fun x => (f x)⁻¹)

def H3 : Prop := ∀ f : Circle → ℂ, (∀ᵐ x ∂haar, ‖(f x)⁻¹‖ = 1)

def H4 : Prop := ∀ f : Circle → ℂ, HminusHalf (angularDerivative f) ∧ (∀ g : Circle → ℂ, Hhalf g →
      Summable (fun n : ℤ => ‖(starRingEnd ℂ) (fourierCoeff g n) * angularDerivative f n‖)) ∧ ((∑' n : ℤ, (starRingEnd ℂ) (fourierCoeff f n) * angularDerivative f n) / Complex.I =
      ∑' n : ℤ, (n : ℂ) * (‖fourierCoeff f n‖ : ℂ) ^ 2)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_141091.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_141091_R1
