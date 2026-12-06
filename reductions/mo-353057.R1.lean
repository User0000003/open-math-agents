import OMAStatements.S_mo_353057

-- Reduction mo-353057.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_353057_R1

open OMA.S_mo_353057

def H1 : Prop := ∀ (k : Type) [Field k], R k ≤ S k

def H2 : Prop := ∀ (k : Type) [Field k], (∀ s ∈ S k, IsIntegral (R k) s)

def H3 : Prop := ∀ (k : Type) [Field k], (∀ s ∈ S k, ∃ a ∈ R k, ∃ b ∈ R k, b ≠ 0 ∧ s * b = a)

def H4 : Prop := ∀ (k : Type) [Field k], (∀ u : MvPolynomial (Fin 2) k,
        (∃ h : u ∈ R k, IsUnit (⟨u, h⟩ : R k)) ↔ (∃ h : u ∈ S k, IsUnit (⟨u, h⟩ : S k))) ∧ Prime (yR k) ∧ ¬ Prime (yS k)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_353057.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_353057_R1
