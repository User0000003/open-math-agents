import OMAStatements.S_mo_343415

-- Reduction mo-343415.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_343415_R1

open OMA.S_mo_343415

def H1 : Prop := ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X] [Nontrivial X] (T : X →L[𝕜] X), (HC T).Nonempty → HC T ⊆ C T

def H2 : Prop := ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X] [Nontrivial X] (T : X →L[𝕜] X), Dense (C T)

def H3 : Prop := ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X] [Nontrivial X] (T : X →L[𝕜] X), IsGδ (C T)

def H4 : Prop := ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X] [Nontrivial X] (T : X →L[𝕜] X), IsMeagre (C T \ HC T)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_343415.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_343415_R1
