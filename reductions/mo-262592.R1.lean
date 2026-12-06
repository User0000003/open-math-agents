import OMAStatements.S_mo_262592

-- Reduction mo-262592.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_262592_R1

open OMA.S_mo_262592

def H1 : Prop := (∀ x c : ℝ, x ≠ 0 →
      HasDerivAt (fun t => c * orbit t) (slope x (c * orbit x)) x)

def H2 : Prop := (∀ x y c : ℝ, slope (-x) (c * y) = -(c * slope x y))

def H3 : Prop := (∀ y : ℝ → ℝ, (∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt y (slope x (y x)) x) →
      ∃ c : ℝ, ∀ x ∈ Set.Ioi (0 : ℝ), y x = c * orbit x)

def H4 : Prop := (∃ w : ℝ → ℝ, regularHeun w ∧
      (∀ e ∈ Set.Ico (0 : ℝ) 1, decay e = (e^2) ^ a / (2 * a) * w (e^2)) ∧
      ∀ v : ℝ → ℝ, regularHeun v → Set.EqOn v w (Set.Ico 0 1))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_262592.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_262592_R1
