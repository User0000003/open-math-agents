import OMAStatements.S_mo_128985

-- Reduction mo-128985.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_128985_R1

open OMA.S_mo_128985

def H1 : Prop := ∀ (X : Type*) [PseudoMetricSpace X] (c : ℝ), 0 < c →
    (∀ x y : X, 0 < dist x y + c)

def H2 : Prop := ∀ (X : Type*) [PseudoMetricSpace X] (c : ℝ), (∀ x y : X, dist x y + c = dist y x + c)

def H3 : Prop := ∀ (X : Type*) [PseudoMetricSpace X] (c : ℝ), (∀ x y z : X, dist x z + c ≤ (dist x y + c) + (dist y z + c))

def H4 : Prop := ∀ (X : Type*) [PseudoMetricSpace X] (c : ℝ), (∀ x : X, dist x x + c = c)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_128985.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_128985_R1
