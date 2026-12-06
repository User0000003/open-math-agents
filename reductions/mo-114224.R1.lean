import OMAStatements.S_mo_114224

-- Reduction mo-114224.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_114224_R1

open OMA.S_mo_114224

def H1 : Prop := ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E], (∀ X Y : E, (∀ a : ℝ, risk X Y a =
        (1 - a)^2 * ‖X‖^2 + 2 * a * (1 - a) * ⟪X, Y⟫_ℝ + a^2 * ‖Y‖^2) ∧
      oracle X Y ∈ Set.Icc (0 : ℝ) 1 ∧
      (∀ a ∈ Set.Icc (0 : ℝ) 1, risk X Y (oracle X Y) ≤ risk X Y a) ∧
      (X = Y → ∀ a : ℝ, risk X Y a = ‖X‖^2) ∧
      (⟪X, Y⟫_ℝ = 0 → oracle X Y = ‖X‖^2 / (‖X‖^2 + ‖Y‖^2)))

def H2 : Prop := ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E], (∀ (X : ℕ → E) (R : E) (n : ℕ), 2 ≤ n →
      sampleVariance (fun i ↦ X i - R) n = sampleVariance X n)

def H3 : Prop := ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E], (∀ (X : ℕ → E) (n : ℕ), 2 ≤ n →
      (∀ i ∈ Finset.range n, ∀ j ∈ Finset.range n, i ≠ j → ⟪X i, X j⟫_ℝ = 0) →
      sampleVariance X n / n = ‖mean X n‖^2)

def H4 : Prop := ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E], (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [MeasurableSpace E]
        [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E]
        (X Y : Lp E 2 μ), IndepFun (⇑X) (⇑Y) μ →
      Integrable (⇑X) μ → Integrable (⇑Y) μ →
      (∫ ω, X ω ∂μ) = 0 → (∫ ω, Y ω ∂μ) = 0 → ⟪X, Y⟫_ℝ = 0) ∧ (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [MeasurableSpace E]
        [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E]
        (X : ℕ → Ω → E), Integrable (X 0) μ →
      Integrable (fun ω ↦ ‖X 0 ω‖^2) μ →
      Pairwise (fun i j ↦ IndepFun (X i) (X j) μ) →
      (∀ i, IdentDistrib (X i) (X 0) μ μ) →
      (∫ ω, X 0 ω ∂μ) = 0 →
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ sampleVariance (fun i ↦ X i ω) n) atTop
        (𝓝 (∫ ω, ‖X 0 ω‖^2 ∂μ))) ∧ (∀ (n m : ℕ → ℕ) (a b : ℕ → ℝ) (s t r : ℝ),
      Tendsto n atTop atTop → Tendsto m atTop atTop →
      Tendsto (fun k ↦ (n k : ℝ) / (m k : ℝ)) atTop (𝓝 r) →
      Tendsto a atTop (𝓝 s) → Tendsto b atTop (𝓝 t) → s + r * t ≠ 0 →
      Tendsto (fun k ↦ weight (n k) (m k) (a k) (b k) -
        weight (n k) (m k) s t) atTop (𝓝 0))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_114224.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_114224_R1
