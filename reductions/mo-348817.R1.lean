import OMAStatements.S_mo_348817

-- Reduction mo-348817.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_348817_R1

open OMA.S_mo_348817

def H1 : Prop := (∀ (X : Type*) (K : Set (Set X)), univ ∈ K →
      ((∃ t : TopologicalSpace X, ∀ A, @IsCompact X t A ↔ A ∈ K) ↔
        ∃ C ⊆ K, ClosedCore C ∧ ∀ A, A ∈ K ↔ FiniteWitness C A))

def H2 : Prop := (∀ (X : Type*) (t : TopologicalSpace X),
      @IsCompact X t univ →
      (∀ A : Set X, @IsCompact X t A → A.Finite ∨ A = univ) →
      ∀ A : Set X, @IsCompact X t A)

def H3 : Prop := (¬ ∃ t : TopologicalSpace ℕ, ∀ A : Set ℕ, @IsCompact ℕ t A ↔ A.Finite ∨ A = univ)

def H4 : Prop := (∀ (X : Type*) (t : TopologicalSpace X), ∃ t' : TopologicalSpace (Option X),
      ∀ A : Set (Option X),
        @IsCompact (Option X) t' A ↔ none ∈ A ∨ @IsCompact X t (Option.some ⁻¹' A))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_348817.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_348817_R1
