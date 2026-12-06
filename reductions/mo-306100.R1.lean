import OMAStatements.S_mo_306100

-- Reduction mo-306100.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_306100_R1

open OMA.S_mo_306100

def H1 : Prop := (∀ A : ℝ, 0 ≤ A → A ≤ 3 * Real.sqrt 3 / 4 →
      ∃ a ∈ Set.Icc (0 : ℝ) 1, parameter a = A)

def H2 : Prop := (∀ a : ℝ, 0 < a → a < 1 →
      IntervalIntegrable (integrand a) volume (zLeft a) (zRight a) ∧
      (∫ y in zLeft a..zRight a, integrand a y) = closedForm a)

def H3 : Prop := (¬ IntervalIntegrable (integrand 0) volume (zLeft 0) (zRight 0))

def H4 : Prop := ((∫ y in zLeft 1..zRight 1, integrand 1 y) = 0) ∧ Tendsto (fun a : ℝ => ∫ y in zLeft a..zRight a, integrand a y)
      (𝓝[<] (1 : ℝ)) (𝓝 (2 * Real.pi / 3))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_306100.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_306100_R1
