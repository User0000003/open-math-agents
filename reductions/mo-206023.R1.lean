import OMAStatements.S_mo_206023

-- Reduction mo-206023.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_206023_R1

open OMA.S_mo_206023

def H1 : Prop := ∀ (A : Type) [NonUnitalCStarAlgebra A] (α : ℝ → A ≃⋆ₐ[ℂ] A), (∀ x, α 0 x = x) →
      (∀ s t x, α (s + t) x = α s (α t x)) →
      (∀ x, Continuous (fun t ↦ α t x)) →
      ∀ (x : A) (n : ℕ), 0 < n →
        (∀ ζ : ℂ, Integrable (integrand α x n ζ) ∧ RiemannAgrees (integrand α x n ζ))

def H2 : Prop := ∀ (A : Type) [NonUnitalCStarAlgebra A] (α : ℝ → A ≃⋆ₐ[ℂ] A), AnalyticOnNhd ℂ (smear α x n) univ

def H3 : Prop := ∀ (A : Type) [NonUnitalCStarAlgebra A] (α : ℝ → A ≃⋆ₐ[ℂ] A), (∀ s : ℝ, smear α x n (s : ℂ) = α s (smear α x n 0))

def H4 : Prop := ∀ (A : Type) [NonUnitalCStarAlgebra A] (α : ℝ → A ≃⋆ₐ[ℂ] A), (∀ F : ℂ → A, AnalyticOnNhd ℂ F univ →
          (∀ s : ℝ, F (s : ℂ) = α s (smear α x n 0)) → F = smear α x n)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_206023.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_206023_R1
