import OMAStatements.S_mo_119255

-- Reduction mo-119255.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_119255_R1

open OMA.S_mo_119255

def H1 : Prop := ∀ (G H : Type) [Group G] [Group H], IsEmpty (G ≃* H) →
      (∃ f : G →* H, Function.Surjective f) → (∃ g : H →* G, Function.Surjective g) →
      (∃ i : G →* H, Function.Injective i) → (∃ j : H →* G, Function.Injective j) →
      ¬ IsHopfian G

def H2 : Prop := ∀ (G H : Type) [Group G] [Group H], ¬ IsCoHopfian G

def H3 : Prop := ∀ (G H : Type) [Group G] [Group H], ¬ IsHopfian H

def H4 : Prop := ∀ (G H : Type) [Group G] [Group H], ¬ IsCoHopfian H

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_119255.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_119255_R1
