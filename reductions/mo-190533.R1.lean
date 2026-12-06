import OMAStatements.S_mo_190533

-- Reduction mo-190533.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_190533_R1

open OMA.S_mo_190533

def H1 : Prop := (∀ x : ℝ, ouLaw x 0 = Measure.dirac x)

def H2 : Prop := (∀ s t x : ℝ, 0 ≤ s → 0 ≤ t → ouStep t (ouLaw x s) = ouLaw x (s + t))

def H3 : Prop := (∀ t : ℝ, 0 ≤ t → ouStep t ouInvariant = ouInvariant)

def H4 : Prop := (∀ (m n : ℝ) (v w : ℝ≥0), v ≠ 0 → w ≠ 0 →
      affinity (gaussianPDFReal m v) (gaussianPDFReal n w) ^ 2 = gaussianAffinitySquared m n v w ∧
      eventTV (gaussianReal m v) (gaussianReal n w) ≤ Real.sqrt (1 - gaussianAffinitySquared m n v w)) ∧ (∀ x t : ℝ, 0 < t →
      eventTV (ouLaw x t) ouInvariant ≤ Real.exp (-t) * (|x| + Real.exp (-t))) ∧ (∀ x : ℝ, Tendsto (fun t : ℝ => eventTV (ouLaw x t) ouInvariant) atTop (𝓝 0)) ∧ (∀ t : ℝ, 0 ≤ t → (⨆ x : ℝ, eventTV (ouLaw x t) ouInvariant) = 1) ∧ (∀ t x : ℝ, HasDerivAt (fun s => contraction s x) (-contraction t x) t) ∧ (∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], μ.map (contraction 1) = μ ↔ μ = Measure.dirac 0) ∧ (∀ x : ℝ, x ≠ 0 → ∀ t : ℝ, 0 ≤ t →
      eventTV ((Measure.dirac x).map (contraction t)) (Measure.dirac 0) = 1)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_190533.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_190533_R1
