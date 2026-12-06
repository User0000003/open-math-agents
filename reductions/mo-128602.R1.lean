import OMAStatements.S_mo_128602

-- Reduction mo-128602.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_128602_R1

open OMA.S_mo_128602

def H1 : Prop := (∀ {V : Type*} (s : V→ℝ) (T : SimpleGraph V), Function.Injective s → MinTree s T →
      ∀ a b, Delaunay s a b → T.dist a b = 1)

def H2 : Prop := (∀ d N : ℕ, 0<N → ∃ T : (Fin N→E d) → SimpleGraph (Fin N),
      (∀ s, MinTree s (T s)) ∧ ∀ i j, Measurable (fun s => (T s).dist i j))

def H3 : Prop := (∀ d N : ℕ, 2≤d → 0<N → ∀ (T : (Fin N→E d) → SimpleGraph (Fin N)),
      (∀ i j, Measurable (fun s => (T s).dist i j)) →
      (∀ᵐ s ∂sample d N, MinTree s (T s)) → ∀ i : Fin N,
      (∀ᵐ s ∂sample d N, maxHops s (T s) i < N) ∧
      ∀ J : ℕ, requiredSize d J ≤ N →
        ENNReal.ofReal ((∑ j ∈ Finset.range J, 1/((j:ℝ)+1))/(2*rootTailConstant d)) ≤
          ∫⁻ s, (maxHops s (T s) i:ℝ≥0∞) ∂sample d N)

def H4 : Prop := (∀ d : ℕ, 2≤d → ∀ B : ℝ, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ (T : (Fin N→E d) → SimpleGraph (Fin N)),
      (∀ i j, Measurable (fun s => (T s).dist i j)) →
      (∀ᵐ s ∂sample d N, MinTree s (T s)) → ∀ i : Fin N,
      ENNReal.ofReal B ≤ ∫⁻ s, (maxHops s (T s) i:ℝ≥0∞) ∂sample d N) ∧ (∀ {Ω : Type*} [MeasurableSpace Ω] (d : ℕ), 2≤d → ∀ (μ : Measure Ω) [IsProbabilityMeasure μ]
      (s : Ω→ℕ→E d) (T : Ω→SimpleGraph ℕ) (H : Ω→ℕ→ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν],
      BallPalmLaws d (unitBallVol d) μ s H ν →
      (∀ᵐ ω ∂μ, LocFinite (s ω) ∧ MinTree (s ω) (T ω) ∧
        ∀ i j, Delaunay (s ω) i j → (T ω).dist i j ≤ H ω i) →
      (∀ n : ℕ, 1/((n:ℝ)+1) ≤ (100000*(3:ℝ)^d/9)*(2:ℝ)^n*(ν {m | (2:ℕ)^n < m}).toReal) ∧
      (∫⁻ m : ℕ, (m:ℝ≥0∞) ∂ν) = ⊤)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_128602.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_128602_R1
