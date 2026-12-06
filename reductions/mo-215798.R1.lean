import OMAStatements.S_mo_215798

-- Reduction mo-215798.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_215798_R1

open OMA.S_mo_215798

def H1 : Prop := (∀ (f : ℝ → ℝ) (s : ℝ), ContinuousOn f (Set.Ioi s) →
      ∃ (g : FunctionRep) (n : ℕ), ∀ x : ℝ, (n : ℝ) ≤ x → g x = f x)

def H2 : Prop := (∀ f g : FunctionRep, ofFunction none f ≤ ofFunction none g ↔ finiteLimits f g)

def H3 : Prop := (∃ f g : FunctionRep, (∀ x, 0 < f x ∧ 0 < g x) ∧
      ¬ ofFunction none f ≤ ofFunction none g ∧ ¬ ofFunction none g ≤ ofFunction none f)

def H4 : Prop := (∀ (n m : ℕ) (h : n ≤ m) (x : Stage (some n)),
      inclusion m (transition n m h x) = inclusion n x) ∧ (∀ (P : Type u) [PartialOrder P] (F : ∀ n : ℕ, Stage (some n) →o P),
      (∀ (n m : ℕ) (h : n ≤ m) (x : Stage (some n)), F m (transition n m h x) = F n x) →
      ∃! v : Stage none →o P, ∀ (n : ℕ) (x : Stage (some n)), v (inclusion n x) = F n x)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_215798.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_215798_R1
