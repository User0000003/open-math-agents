import OMAStatements.S_mo_186203

-- Reduction mo-186203.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_186203_R1

open OMA.S_mo_186203

def H1 : Prop := (∀ (N c x : ℝ), 1 ≤ N → (1 : ℝ) / 2 ≤ c → 0 ≤ x → x ≤ 1 →
      generator N c (lyapunov N c) x ≤
        (3 * c * exponentWeight c - exponentWeight c * N * x ^ 2) * lyapunov N c x)

def H2 : Prop := (∀ (N : ℕ) (c t : ℝ), 0 < N → (1 : ℝ) / 2 ≤ c → 0 ≤ t → ∀ i : Fin (N + 1),
      let V : Fin (N + 1) → ℝ := fun j => exponentWeight c * (N : ℝ) * (grid j) ^ 2
      (NormedSpace.exp (t • (jumpMatrix N c + Matrix.diagonal V)) *ᵥ (fun _ => 1)) i ≤
        Real.exp ((3 * c * exponentWeight c) * t) * lyapunov (N : ℝ) c (grid i))

def H3 : Prop := (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (average energy : Ω → ℝ),
      Measurable energy →
      ∀ (N : ℕ) (c t C : ℝ), 0 < N → (1 : ℝ) / 2 ≤ c → 0 < t → 0 ≤ C →
      ∀ i : Fin (N + 1),
      (∀ ω, t * (N : ℝ) * (average ω) ^ 2 ≤ energy ω) →
      (∫⁻ ω, ENNReal.ofReal (Real.exp (exponentWeight c * energy ω)) ∂μ =
        ENNReal.ofReal ((NormedSpace.exp
          (t • (jumpMatrix N c + Matrix.diagonal (fun j => exponentWeight c * (N : ℝ) * (grid j) ^ 2)))
          *ᵥ (fun _ => 1)) i)) →
      μ {ω | C / Real.sqrt (N : ℝ) < average ω} ≤
        ENNReal.ofReal (Real.exp ((3 * c * exponentWeight c) * t +
          exponentWeight c * (N : ℝ) * (grid i) ^ 2 - exponentWeight c * (C ^ 2 * t))))

def H4 : Prop := (∀ (N : ℕ) (c : ℝ), 0 < N → (1 : ℝ) / 2 ≤ c → ∀ pi : Fin (N + 1) → ℝ,
      (∀ i, 0 ≤ pi i) → (∑ i, pi i) = 1 →
      (∑ i, pi i * (jumpMatrix N c *ᵥ (fun j => lyapunov (N : ℝ) c (grid j))) i) = 0 →
      (∑ i, pi i * lyapunov (N : ℝ) c (grid i)) ≤ 2 * Real.exp (6 * c * exponentWeight c))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_186203.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_186203_R1
