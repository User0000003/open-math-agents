import OMAStatements.S_mo_344405

-- Reduction mo-344405.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_344405_R1

open OMA.S_mo_344405

def H1 : Prop := ∀ (χ : G → ℂ), χ 0 = 1 → (∀ x y, χ (x+y) = χ x * χ y) →
  (∀ c u, dft χ (stencil c u) = symbol c χ * dft χ u)

def H2 : Prop := ∀ (χ : G → ℂ), (∀ c d u, dft χ (stencil c (stencil d u)) =
    symbol c χ * symbol d χ * dft χ u)

def H3 : Prop := ∀ (χ : G → ℂ), (∀ (K : G → G → ℂ) u, dft χ (gridStencil K u) =
    ∑ a, ∑ y, χ (y-a) * K (y-a) a * u y)

def H4 : Prop := ∀ (χ : G → ℂ), (∀ (A : (G → ℂ) → (G → ℂ)) (f u v : G → ℂ),
    dft χ ((A u + f) - (A v + f)) = dft χ (A u - A v))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_344405.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_344405_R1
