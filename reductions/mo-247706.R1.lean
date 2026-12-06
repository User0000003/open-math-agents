import OMAStatements.S_mo_247706

-- Reduction mo-247706.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_247706_R1

open OMA.S_mo_247706

def H1 : Prop := (∀ a : ℕ → ℝ, PowerHyp a ↔ LaplaceHyp a)

def H2 : Prop := (∀ a : ℕ → ℝ, PowerHyp a → PartialHyp a)

def H3 : Prop := (∀ a : ℕ → ℝ, LaplaceHyp a → PartialHyp a)

def H4 : Prop := (∀ (a : ℕ → ℝ) (A : ℝ), LambertHyp a A →
      Tendsto (fun m : ℕ => ∑ n ∈ Finset.range m, a n) atTop (𝓝 A))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_247706.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_247706_R1
