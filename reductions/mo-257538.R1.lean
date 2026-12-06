import OMAStatements.S_mo_257538

-- Reduction mo-257538.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_257538_R1

open OMA.S_mo_257538

def H1 : Prop := (∀ (f : ℕ → (Icc (0:ℝ) 1) → ℝ), (∀ k, Continuous (f k)) →
      (∀ k x, 0 ≤ f k x) → (∀ x, Summable fun k => f k x) →
      LowerSemicontinuous (fun x => ∑' k, f k x))

def H2 : Prop := ContDiff ℝ ∞ gamma

def H3 : Prop := Topology.IsEmbedding gamma

def H4 : Prop := (∀ t, deriv gamma t ≠ 0) ∧ gamma 0 = (1,0) ∧ gamma 1 = (0,1) ∧ (∀ t ∈ Ioo (0:ℝ) 1, (gamma t).1 ∈ Ico 0 1 ∧ (gamma t).2 ∈ Ico 0 1) ∧ (∀ t ∈ Icc (0:ℝ) 1, gamma t ∈ absDomain ∧ 0 ≤ along t ∧ along t < 1) ∧ (∀ t ∈ Ico (0:ℝ) 1, gamma t ∈ interior absDomain) ∧ gamma 1 ∉ interior absDomain ∧ (∀ t ∈ Icc (0:ℝ) (1/4), along t = 0) ∧ (∀ t ∈ Ico (1/2:ℝ) 1, along t = t) ∧ along 1 = 0 ∧ Tendsto along (𝓝[<] 1) (𝓝 1) ∧ ¬ContinuousWithinAt along (Icc 0 1) 1

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_257538.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_257538_R1
