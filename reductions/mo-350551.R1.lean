import OMAStatements.S_mo_350551

-- Reduction mo-350551.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_350551_R1

open OMA.S_mo_350551

def H1 : Prop := ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
      (a b : ℝ) (hab : a ≤ b) (u : ℝ → X) (L : NNReal), LipschitzOnWith L u (Set.Icc a b) →
      LipschitzWith 1 (clamp a b)

def H2 : Prop := ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
      (a b : ℝ) (hab : a ≤ b) (u : ℝ → X) (L : NNReal), (∀ t : ℝ, clamp a b t ∈ Set.Icc a b)

def H3 : Prop := ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
      (a b : ℝ) (hab : a ≤ b) (u : ℝ → X) (L : NNReal), (∀ t ∈ Set.Icc a b, clamp a b t = t)

def H4 : Prop := ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
      (a b : ℝ) (hab : a ≤ b) (u : ℝ → X) (L : NNReal), LipschitzWith L (extension a b u) ∧ (∀ t ∈ Set.Icc a b, extension a b u t = u t) ∧ (∀ (v : ℝ → X) (t : ℝ),
        extension a b (u + v) t = extension a b u t + extension a b v t) ∧ (∀ (c : ℝ) (t : ℝ),
        extension a b (c • u) t = c • extension a b u t)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_350551.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_350551_R1
