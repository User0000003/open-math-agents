import OMAStatements.S_mo_173101

-- Reduction mo-173101.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_173101_R1

open OMA.S_mo_173101

def H1 : Prop := (∀ (k : ℕ) (Y Z : Type) [Nonempty Y] (X : Set (Space k)) (R : Space k → Y → Set Z),
      fibers X R →
      common X R = tests X R (k+1) ∧
      (common X R = separate X R ↔ separate X R ⊆ tests X R (k+1)))

def H2 : Prop := ∀ k : ℕ, 0 < k → fibers (cube k) intervals

def H3 : Prop := (∀ j : Option (Fin k), Continuous (fun x : Space k => min 1 (cap x j)))

def H4 : Prop := (∀ x ∈ cube k, ∀ j, (0:ℝ) ∈ intervals x j ∧ intervals x j ⊆ Set.Icc 0 1) ∧ (1:ℝ) ∈ tests (cube k) intervals k ∧ (1:ℝ) ∉ common (cube k) intervals

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_173101.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_173101_R1
