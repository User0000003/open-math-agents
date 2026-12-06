import OMAStatements.S_mo_371292

-- Reduction mo-371292.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_371292_R1

open OMA.S_mo_371292

def H1 : Prop := (∀ (A X : Type) [Countable A] [Countable X] (m : A → X), MonoFn m ↔ Function.Injective m)

def H2 : Prop := (∀ (X : Type) [Countable X] (s : Set X), ∃ (A : Type) (_ : Countable A) (m : A → X), Function.Injective m ∧ Set.range m = s)

def H3 : Prop := (∀ (A B X : Type) [Countable A] [Countable B] [Countable X] (m : A → X) (n : B → X), Function.Injective m → Function.Injective n → (Set.range m = Set.range n ↔ ∃ e : A ≃ B, n ∘ e = m))

def H4 : Prop := (∃ (χ : ∀ (X : Type) [Countable X], Set X ≃ (X → Bool)),
    (∀ (X : Type) [Countable X] (s : Set X), s = (χ X s) ⁻¹' {true}) ∧
    (∀ (X Y : Type) [Countable X] [Countable Y] (f : X → Y) (s : Set Y), χ X (f ⁻¹' s) = χ Y s ∘ f)) ∧ (∀ (X : Type) [Countable X] (a b c : Set X), (a ∩ b) ∩ c = a ∩ (b ∩ c) ∧ a ∩ b = b ∩ a ∧ a ∩ Set.univ = a ∧ ∀ (S : Set (Set X)), a ∩ ⋃₀ S = ⋃₀ ((fun s => a ∩ s) '' S)) ∧ (∀ (X Y : Type) [Countable X] [Countable Y] (f : X → Y) (a b : Set Y) (S : Set (Set Y)), f ⁻¹' (a ∩ b) = (f ⁻¹' a) ∩ (f ⁻¹' b) ∧ f ⁻¹' Set.univ = Set.univ ∧ f ⁻¹' (⋃₀ S) = ⋃₀ ((fun s => f ⁻¹' s) '' S)) ∧ (∀ (E : Type) [Countable E] (ev : E → ℕ → Bool), ¬ Function.Surjective ev)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_371292.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_371292_R1
