import OMAStatements.S_mo_254545

-- Reduction mo-254545.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_254545_R1

open OMA.S_mo_254545

def H1 : Prop := ∀ a τ ξ : ℝ, a < 0 →
    (τ^2-a*ξ^2=0 → τ=0 ∧ ξ=0)

def H2 : Prop := ∀ a τ ξ : ℝ, (τ^2-(1:ℝ)*τ^2=0)

theorem main : H1 → H2 → type_of% @OMA.S_mo_254545.main := by
  intro h1 h2
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2⟩

end OMA.R_mo_254545_R1
