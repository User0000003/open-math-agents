import OMAStatements.S_mo_344459

-- Reduction mo-344459.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_344459_R1

open OMA.S_mo_344459

def H1 : Prop := ∀ {X : Type*} [MetricSpace X] [CompleteSpace X]
    (S T : Set (X → X)) (A B C : Set X), S.Finite → T.Finite →
    (∀ f ∈ S ∪ T, ∃ k : NNReal, ContractingWith k f) →
    IsAttractor S A → IsAttractor T B → IsAttractor (S ∪ T) C →
      C = closure (⋃ n : ℕ, (advance (S ∪ T))^[n] (A ∪ B))

def H2 : Prop := ∀ {X : Type*} [MetricSpace X] [CompleteSpace X]
    (S T : Set (X → X)) (A B C : Set X), (∀ D : Set X, IsAttractor (S ∩ T) D → D ⊆ A ∩ B)

def H3 : Prop := ∀ {X : Type*} [MetricSpace X] [CompleteSpace X]
    (S T : Set (X → X)) (A B C : Set X), (∀ D : Set X, IsAttractor (S \ T) D → D ⊆ A)

def H4 : Prop := ∀ {X : Type*} [MetricSpace X] [CompleteSpace X]
    (S T : Set (X → X)) (A B C : Set X), (∀ D : Set X, IsAttractor (T \ S) D → D ⊆ B)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_344459.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_344459_R1
