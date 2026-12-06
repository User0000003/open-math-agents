import OMAStatements.S_mo_263670

-- Reduction mo-263670.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_263670_R1

open OMA.S_mo_263670

def H1 : Prop := ∀ (n : ℕ) (u : Fin (n + 1) → ℝ), (∀ h : ℝ, 0 < h → h * Real.log (∑ j, Real.exp (u j / h)) =
          univ.sup' univ_nonempty u +
            h * Real.log (∑ j, Real.exp ((u j - univ.sup' univ_nonempty u) / h)))

def H2 : Prop := ∀ (n : ℕ) (u : Fin (n + 1) → ℝ), (∀ h : ℝ, h < 0 → h * Real.log (∑ j, Real.exp (u j / h)) =
          univ.inf' univ_nonempty u +
            h * Real.log (∑ j, Real.exp ((u j - univ.inf' univ_nonempty u) / h)))

def H3 : Prop := ∀ (n : ℕ) (u : Fin (n + 1) → ℝ), Tendsto (fun h : ℝ => h * Real.log (∑ j, Real.exp (u j / h))) (𝓝[>] 0)
        (𝓝 (univ.sup' univ_nonempty u))

def H4 : Prop := ∀ (n : ℕ) (u : Fin (n + 1) → ℝ), Tendsto (fun h : ℝ => h * Real.log (∑ j, Real.exp (u j / h))) (𝓝[<] 0)
        (𝓝 (univ.inf' univ_nonempty u))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_263670.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_263670_R1
