import OMAStatements.S_mo_159719

-- Reduction mo-159719.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_159719_R1

open OMA.S_mo_159719

def H1 : Prop := ∀ (s : ℝ), 0 < s →
    ∀ (θ : ℝ), Complex.exp (Complex.I * (θ : ℂ)) ≠ 1 →
      Filter.Tendsto (fun n : ℕ => hypF s n (Complex.exp (Complex.I * (θ : ℂ))))
        Filter.atTop
        (nhds ((1 - Complex.exp (Complex.I * (θ : ℂ))) ^ (-(s : ℂ))))

def H2 : Prop := ∀ (s : ℝ), Filter.Tendsto (fun n : ℕ => ‖hypF s n (Complex.exp (Complex.I * (θ : ℂ)))‖)
        Filter.atTop
        (nhds ((2 * |Real.sin (θ / 2)|) ^ (-s)))

theorem main : H1 → H2 → type_of% @OMA.S_mo_159719.main := by
  intro h1 h2
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2⟩

end OMA.R_mo_159719_R1
