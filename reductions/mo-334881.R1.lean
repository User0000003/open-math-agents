import OMAStatements.S_mo_334881

-- Reduction mo-334881.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_334881_R1

open OMA.S_mo_334881

def H1 : Prop := ∀ {G A : Type*} [Group G] [Group A] (H : Subgroup G) [H.Normal] [H.FiniteIndex] (r s : G →* A), (∀ h ∈ H, r h = s h) →
  (∀ g h, h ∈ H → discrepancy r s (g*h) = discrepancy r s g)

def H2 : Prop := ∀ {G A : Type*} [Group G] [Group A] (H : Subgroup G) [H.Normal] [H.FiniteIndex] (r s : G →* A), (∀ g h, h ∈ H → Commute (discrepancy r s g) (r h))

def H3 : Prop := ∀ {G A : Type*} [Group G] [Group A] (H : Subgroup G) [H.Normal] [H.FiniteIndex] (r s : G →* A), (∀ g k, discrepancy r s (g*k) = discrepancy r s g * (r g * discrepancy r s k * (r g)⁻¹))

def H4 : Prop := ∀ {G A : Type*} [Group G] [Group A] (H : Subgroup G) [H.Normal] [H.FiniteIndex] (r s : G →* A), ((∃ a : A, ∀ g, s g = a * r g * a⁻¹) ↔ ∃ a : A, (∀ h ∈ H, Commute a (r h)) ∧ ∀ g, discrepancy r s g = a * r g * a⁻¹ * (r g)⁻¹)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_334881.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_334881_R1
