import OMAStatements.S_mo_164823

-- Reduction mo-164823.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_164823_R1

open OMA.S_mo_164823

def H1 : Prop := ∀ (f : ℕ → C(UnitAddCircle, ℂ)) (g : C(UnitAddCircle, ℂ)) (M : ℝ), 0 < M →
    (∀ n, Summable (fun k : ℤ => ‖fourierCoeff (f n) k‖)) →
    (∀ n, (∑' k : ℤ, ‖fourierCoeff (f n) k‖) ≤ M) →
    (∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) →
    Summable (fun k : ℤ => ‖fourierCoeff g k‖)

def H2 : Prop := ∀ (f : ℕ → C(UnitAddCircle, ℂ)) (g : C(UnitAddCircle, ℂ)) (M : ℝ), (∑' k : ℤ, ‖fourierCoeff g k‖) ≤ M

theorem main : H1 → H2 → type_of% @OMA.S_mo_164823.main := by
  intro h1 h2
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2⟩

end OMA.R_mo_164823_R1
