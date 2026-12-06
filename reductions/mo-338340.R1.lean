import OMAStatements.S_mo_338340

-- Reduction mo-338340.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_338340_R1

open OMA.S_mo_338340

def H1 : Prop := ∀ {V : Type*} (G : SimpleGraph V) (t : ℕ) (A : Set V), (BoundsOutside G t A ↔ bootstrapClosure G t A = A)

def H2 : Prop := ∀ {V : Type*} (G : SimpleGraph V) (t : ℕ) (A : Set V), A ⊆ bootstrapClosure G t A

def H3 : Prop := ∀ {V : Type*} (G : SimpleGraph V) (t : ℕ) (A : Set V), BoundsOutside G t (bootstrapClosure G t A)

def H4 : Prop := ∀ {V : Type*} (G : SimpleGraph V) (t : ℕ) (A : Set V), (∀ B : Set V, A ⊆ B → BoundsOutside G t B → bootstrapClosure G t A ⊆ B) ∧ (∀ d : ℕ, (∀ v : V, (G.neighborSet v).encard = (d : ℕ)) →
        (BoundsOutside G t A ↔
          ∀ v ∉ A, (d - t : ℕ) ≤ (G.neighborSet v ∩ Aᶜ).encard))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_338340.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_338340_R1
