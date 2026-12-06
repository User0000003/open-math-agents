import OMAStatements.S_mo_143611

-- Reduction mo-143611.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_143611_R1

open OMA.S_mo_143611

def H1 : Prop := (∀ d n k : ℕ, 0 < d → 0 < k →
      layerMean d (n + 1) k =
        (n + 1 : ℕ) * ∫ x in unitCube d,
          let q := ∏ a, x a
          ∑ m ∈ Finset.range (n + 1),
            (n.choose m : ℝ) * q ^ m * (1 - q) ^ (n - m) * heightMass d m (k - 1))

def H2 : Prop := (∀ n k : ℕ, 0 < k →
      layerMean 2 n k =
        ∑ j ∈ Finset.range n,
          (∑ m ∈ Finset.range (j + 1), heightMass 2 m (k - 1)) / ((j : ℝ) + 1))

def H3 : Prop := (∀ k : ℕ, 0 < k →
      Summable (fun m : ℕ => heightMass 2 m (k - 1)) ∧
      Tendsto (fun n : ℕ => layerMean 2 n k / Real.log n) atTop (𝓝 (layerConstant k)))

def H4 : Prop := layerConstant 1 = 1 ∧ layerConstant 2 = Real.exp 1 - 1

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_143611.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_143611_R1
