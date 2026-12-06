import OMAStatements.S_mo_210881

-- Reduction mo-210881.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_210881_R1

open OMA.S_mo_210881

def H1 : Prop := ∀ (n : ℕ) (hn : 0 < n), (∀ (y : Fin n → ℝ), y ≠ 0 →
        1 / Real.sqrt n ≤ infNorm (sphereProj y) ∧ infNorm (sphereProj y) ≤ 1)

def H2 : Prop := ∀ (n : ℕ) (hn : 0 < n), (∀ (r : ℝ), r ≤ 1 / Real.sqrt n →
        (stdNormalPi n).real {y | infNorm (sphereProj y) < r} = 0)

def H3 : Prop := ∀ (n : ℕ) (hn : 0 < n), (∀ (r : ℝ), 1 ≤ r →
        (stdNormalPi n).real {y | infNorm (sphereProj y) ≤ r} = 1)

def H4 : Prop := ∀ (n : ℕ) (hn : 0 < n), (∀ (r : ℝ), 0 < r → ∀ (i : Fin n),
        (stdNormalPi n).real {y | |sphereProj y i| < r} =
          (stdNormalPi n).real {y | y i ^ 2 < r ^ 2 * ∑ j, y j ^ 2} ∧
        (stdNormalPi n).real {y | |sphereProj y i| < r} =
          (stdNormalPi n).real {y | |sphereProj y ⟨0, hn⟩| < r}) ∧ (2 ≤ n → ∀ (r : ℝ), 0 < r → r ≤ 1 / Real.sqrt n →
        (stdNormalPi n).real {y | infNorm (sphereProj y) < r} <
          ∏ i : Fin n, (stdNormalPi n).real {y | |sphereProj y i| < r}) ∧ (∀ (r : ℝ), 1 / Real.sqrt 2 ≤ r →
        (stdNormalPi n).real {y | r < infNorm (sphereProj y)} =
          (n : ℝ) * (stdNormalPi n).real {y | r < |sphereProj y ⟨0, hn⟩|} ∧
        (stdNormalPi n).real {y | infNorm (sphereProj y) ≤ r} =
          1 - (n : ℝ) * (stdNormalPi n).real {y | r < |sphereProj y ⟨0, hn⟩|}) ∧ (2 ≤ n → ∀ (r : ℝ), 0 < r → r < 1 →
        (stdNormalPi n).real {y | r < |sphereProj y ⟨0, hn⟩|} =
          (∫ θ in (0 : ℝ)..Real.arccos r, Real.sin θ ^ (n - 2)) /
            (∫ θ in (0 : ℝ)..Real.pi / 2, Real.sin θ ^ (n - 2))) ∧ (2 ≤ n → ∀ (r : ℝ), 1 / Real.sqrt n < r → r < 1 →
        (stdNormalPi n).real {y | r ≤ infNorm (sphereProj y)} ≤
          (n : ℝ) * (r * Real.sqrt n *
            ((1 - r ^ 2) / (1 - 1 / (n : ℝ))) ^ (((n : ℝ) - 1) / 2)))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_210881.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_210881_R1
