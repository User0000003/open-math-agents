import OMAStatements.S_mo_154146

-- Reduction mo-154146.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_154146_R1

open OMA.S_mo_154146

def H1 : Prop := ∀ (q : ℝ) (A : Coefficients), q < 1 →
    (∀ i j : Fin 2, AnalyticOnNhd ℝ (fun x ↦ A x i j) Set.univ) →
    (∀ x i j, A x i j ∈ Set.Icc 0 1) →
    (A 0).det = 0 → (1 - A 0).det ≠ 0 →
    ∀ hA : ∀ x ≠ 0, (A x).det ≠ 0,
    (q = 0 → ∀ u, Solutions q A u ↔ u = 0)

def H2 : Prop := ∀ (q : ℝ) (A : Coefficients), ∀ hq : q ≠ 0,
      let d

theorem main : H1 → H2 → type_of% @OMA.S_mo_154146.main := by
  intro h1 h2
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2⟩

end OMA.R_mo_154146_R1
