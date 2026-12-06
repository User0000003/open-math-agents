import OMAStatements.S_mo_314401

-- Reduction mo-314401.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_314401_R1

open OMA.S_mo_314401

def H1 : Prop := ∀ {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
      {E : Type u} [AddCommGroup E] [Module A E] (ι : ResidueField A →ₗ[A] E), IsInjectiveHullOfResidueField ι →
      ∀ (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M],
        (Nontrivial M → Module.support A (M →ₗ[A] E) = {closedPoint A})

def H2 : Prop := ∀ {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
      {E : Type u} [AddCommGroup E] [Module A E] (ι : ResidueField A →ₗ[A] E), (Subsingleton M → Module.support A (M →ₗ[A] E) = ∅)

def H3 : Prop := ∀ {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
      {E : Type u} [AddCommGroup E] [Module A E] (ι : ResidueField A →ₗ[A] E), (Module.support A (M →ₗ[A] E) = Module.support A M ↔
          Module.support A M ⊆ {closedPoint A})

def H4 : Prop := ∀ {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
      {E : Type u} [AddCommGroup E] [Module A E] (ι : ResidueField A →ₗ[A] E), (Module.supportDim A (M →ₗ[A] E) = Module.supportDim A M ↔
          Module.supportDim A M ≤ 0)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_314401.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_314401_R1
