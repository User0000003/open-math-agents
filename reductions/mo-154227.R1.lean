import OMAStatements.S_mo_154227

-- Reduction mo-154227.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_154227_R1

open OMA.S_mo_154227

def H1 : Prop := ∀ (n : ℕ) (M : E n →L[ℝ] E n), (∀ (x : ℝ → E n) (t : ℝ), HasDerivAt x (M (x t)) t →
      ‖deriv x t‖ ≤ ‖M‖ * ‖x t‖)

def H2 : Prop := ∀ (n : ℕ) (M : E n →L[ℝ] E n), (∀ b : ℝ, 0 ≤ b → (∀ v, ‖M v‖ ≤ b * ‖v‖) → ‖M‖ ≤ b)

def H3 : Prop := ∀ (n : ℕ) (M : E n →L[ℝ] E n), (∀ v : E n, (∀ t : ℝ, HasDerivAt (fun _ : ℝ => v) (M v) t) ↔
      v ∈ LinearMap.ker M.toLinearMap)

def H4 : Prop := ∀ (n : ℕ) (M : E n →L[ℝ] E n), M.toLinearMap.singularValues.support.card = Module.finrank ℝ M.toLinearMap.range ∧ M.toLinearMap.singularValues.support.card + Module.finrank ℝ M.toLinearMap.ker = n

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_154227.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_154227_R1
