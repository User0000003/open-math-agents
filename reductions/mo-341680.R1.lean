import OMAStatements.S_mo_341680

-- Reduction mo-341680.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_341680_R1

open OMA.S_mo_341680

def H1 : Prop := ∀ n a b t : ℕ, gapCDF 0 a b t = 1

def H2 : Prop := ∀ n a b t : ℕ, gapCDF (n + 1) a b t =
        ∑ ij : Fin (a + 1) × Fin (b + 1),
          (((a + 1 : ℕ) : ℝ≥0∞) * ((b + 1 : ℕ) : ℝ≥0∞))⁻¹ *
            (if gap ij.1 ij.2 ≤ t then gapCDF n ij.1 ij.2 t else 0)

def H3 : Prop := ∀ n a b t : ℕ, (∀ z : ℝ,
        (maxGapLaw (n + 1) a b).toMeasure {r | extendedLog r ≤ (z : EReal)} =
          gapCDF (n + 1) a b ⌊Real.exp z⌋₊)

def H4 : Prop := ∀ n a b t : ℕ, (let μ := (maxGapLaw (n + 1) a b).toMeasure
       let pos := ∫⁻ r, (extendedLog r).toENNReal ∂μ
       let neg := ∫⁻ r, (-extendedLog r).toENNReal ∂μ
       pos < ⊤ ∧ ((pos : EReal) - (neg : EReal)) = ⊥)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_341680.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_341680_R1
