import OMAStatements.S_mo_279344

-- Reduction mo-279344.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_279344_R1

open OMA.S_mo_279344

def H1 : Prop := (∀ d : ℕ, 3 ≤ d → violations (surface d))

def H2 : Prop := (∀ (X : Type) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
       (μ : Measure X) [IsProbabilityMeasure μ] (o : X) (D : ℕ) (A B : ℝ),
      0 < A → 0 < B → (∀ r : ℝ, 0<r → r ≤ 1 →
        A*r^D ≤ μ.real (ball o r) ∧ μ.real (ball o r) ≤ B*r^3) → violations μ)

def H3 : Prop := (∀ (X : Type) [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
      (μ : Measure X) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure], concentrates μ ↔ ConnectedSpace X)

def H4 : Prop := (∀ d : ℕ, 1 ≤ d → concentrates (surface d))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_279344.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_279344_R1
