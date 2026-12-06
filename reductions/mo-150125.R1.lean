import OMAStatements.S_mo_150125

-- Reduction mo-150125.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_150125_R1

open OMA.S_mo_150125

def H1 : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (O : E ≃ₗᵢ[ℝ] E), ContDiff ℝ ⊤ (fun x : E => (2:ℝ) • x)

def H2 : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (O : E ≃ₗᵢ[ℝ] E), ContDiff ℝ ⊤ (fun x : E => (1/2:ℝ) • x)

def H3 : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (O : E ≃ₗᵢ[ℝ] E), (∀ x : E, (1<‖x‖ ∧ ‖x‖<2) ↔ (2<‖(2:ℝ) • x‖ ∧ ‖(2:ℝ) • x‖<4))

def H4 : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (O : E ≃ₗᵢ[ℝ] E), (∀ x : E, (1/2:ℝ) • ((2:ℝ) • x) = x) ∧ (∀ x : E, (2:ℝ) • ((1/2:ℝ) • x) = x) ∧ (∀ x : E, O ((2:ℝ) • x) = (2:ℝ) • O x)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_150125.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_150125_R1
