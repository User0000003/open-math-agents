import OMAStatements.S_mo_201289

-- Reduction mo-201289.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_201289_R1

open OMA.S_mo_201289

def H1 : Prop := ∀ (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X], (∀ (I : Type v) (μ : Ultrafilter I) (x : I → X),
        (∀ U : Set X, IsOpen U →
          ultralimitMap X μ (Quotient.mk (ultrapowerSetoid X μ) x) ∈ U →
            {j : I | x j ∈ U} ∈ μ) ∧
        (∀ y : X, (∀ U : Set X, IsOpen U → y ∈ U → {j : I | x j ∈ U} ∈ μ) →
          y = ultralimitMap X μ (Quotient.mk (ultrapowerSetoid X μ) x)))

def H2 : Prop := ∀ (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X], (∀ (I : Type v) (μ : Ultrafilter I), Continuous (ultralimitMap X μ))

def H3 : Prop := ∀ (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X], ((∀ (I : Type v) (μ : Ultrafilter I),
          ∃ h : Ultrapower X μ ≃ₜ X, (h : Ultrapower X μ → X) = ultralimitMap X μ) ↔ Finite X)

def H4 : Prop := ∀ (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X], ((∀ (μ : Ultrafilter ℕ),
          ∃ h : Ultrapower X μ ≃ₜ X, (h : Ultrapower X μ → X) = ultralimitMap X μ) ↔ Finite X)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_201289.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_201289_R1
