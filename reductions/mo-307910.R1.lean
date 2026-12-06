import OMAStatements.S_mo_307910

-- Reduction mo-307910.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_307910_R1

open OMA.S_mo_307910

def H1 : Prop := (∀ (a b c d x : ℝ), a < b → c < d → x ∈ Icc a b → x ∈ Icc c d →
      feasible a b c d x (comonotone a b c d x) ∧
      ∀ r : Row, feasible a b c d x r →
        loss a b c d (comonotone a b c d x) ≤ loss a b c d r ∧
        (loss a b c d r = loss a b c d (comonotone a b c d x) ↔ r = comonotone a b c d x))

def H2 : Prop := (∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (a b c d : ℝ),
      a < b → c < d → (∀ᵐ x ∂μ, x ∈ Icc a b ∧ x ∈ Icc c d) →
      ∀ r : ℝ → Row, Measurable (fun x => (r x).ll) → Measurable (fun x => (r x).lh) →
        Measurable (fun x => (r x).hl) → Measurable (fun x => (r x).hh) →
        (∀ᵐ x ∂μ, feasible a b c d x (r x)) →
        (∫ x, loss a b c d (comonotone a b c d x) ∂μ) ≤ ∫ x, loss a b c d (r x) ∂μ)

def H3 : Prop := (∀ (A B x : ℝ), 0 < A → A ≤ B →
      loss (-A) A (-B) B (comonotone (-A) A (-B) B x) =
        (B-A)^2 + 2*(B-A)*|x|)

def H4 : Prop := (∀ {Ω : Type*} (m : MeasurableSpace Ω) [m₀ : MeasurableSpace Ω]
      (μ : Measure Ω) [IsFiniteMeasure μ] (X Y Z : Ω → ℝ),
      m ≤ m₀ → AEStronglyMeasurable[m] X μ → MemLp X 2 μ → MemLp Y 2 μ → MemLp Z 2 μ →
      μ[Y | m] =ᵐ[μ] X → μ[Z | m] =ᵐ[μ] X →
      varianceBound μ X Y Z ≤ second μ (Y-Z) ∧
      (∀ (W : Ω → ℝ) (a b : ℝ), MemLp W 2 μ → 0 ≤ a → 0 ≤ b →
        (Y-X) =ᵐ[μ] (a • W) → (Z-X) =ᵐ[μ] (b • W) →
        second μ (Y-Z) = varianceBound μ X Y Z))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_307910.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_307910_R1
