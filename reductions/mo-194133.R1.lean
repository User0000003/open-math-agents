import OMAStatements.S_mo_194133

-- Reduction mo-194133.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_194133_R1

open OMA.S_mo_194133

def H1 : Prop := ∀ (X : Type) (Z : Filter X), (∀ P : Set (Set X), Setoid.IsPartition P → Rel Z P P)

def H2 : Prop := ∀ (X : Type) (Z : Filter X), (∀ P Q : Set (Set X), Setoid.IsPartition P → Setoid.IsPartition Q →
      Rel Z P Q → Rel Z Q P)

def H3 : Prop := ∀ (X : Type) (Z : Filter X), (∀ P Q R : Set (Set X), Setoid.IsPartition P → Setoid.IsPartition Q →
      Setoid.IsPartition R → Rel Z P Q → Rel Z Q R → Rel Z P R)

def H4 : Prop := ∀ (X : Type) (Z : Filter X), (∀ P Q P' Q' : Set (Set X), Setoid.IsPartition P → Setoid.IsPartition Q →
      Setoid.IsPartition P' → Setoid.IsPartition Q' →
      Rel Z P Q → Rel Z P' Q' → Rel Z (meet P P') (meet Q Q'))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_194133.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_194133_R1
