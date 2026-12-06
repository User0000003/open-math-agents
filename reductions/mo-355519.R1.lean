import OMAStatements.S_mo_355519

-- Reduction mo-355519.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_355519_R1

open OMA.S_mo_355519

def H1 : Prop := ∀ (I J X : Type) [DecidableEq I] [DecidableEq J] (U : I → Set X) (V : J → Set X), (∀ s : Finset (I × J),
        Face (fun p : I × J => U p.1 ∩ V p.2) s ↔
          ∃ x : X, (∀ i ∈ s.image Prod.fst, x ∈ U i) ∧
            (∀ j ∈ s.image Prod.snd, x ∈ V j))

def H2 : Prop := ∀ (I J X : Type) [DecidableEq I] [DecidableEq J] (U : I → Set X) (V : J → Set X), (∀ s : Finset I, ∀ t : Finset J,
        Face (Sum.elim U V) (s.disjSum t) ↔
          ∃ x : X, (∀ i ∈ s, x ∈ U i) ∧ (∀ j ∈ t, x ∈ V j))

def H3 : Prop := ∀ (I J X : Type) [DecidableEq I] [DecidableEq J] (U : I → Set X) (V : J → Set X), (∀ s : Finset (I × J), s ⊆ (s.image Prod.fst) ×ˢ (s.image Prod.snd))

def H4 : Prop := ∀ (I J X : Type) [DecidableEq I] [DecidableEq J] (U : I → Set X) (V : J → Set X), (∀ s : Finset I, ∀ t : Finset J, s.Nonempty → t.Nonempty →
        (s ×ˢ t).image Prod.fst = s ∧ (s ×ˢ t).image Prod.snd = t)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_355519.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_355519_R1
