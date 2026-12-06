import OMAStatements.S_mo_229725

-- Reduction mo-229725.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_229725_R1

open OMA.S_mo_229725

def H1 : Prop := (∀ (n : ℕ) (ω : ℂ) (σ : Fin n → ℝ) (ε : ℝ) (J : Matrix (Fin n) (Fin n) ℝ),
      0 < ε → (hessian ω σ ε J).PosDef)

def H2 : Prop := (∀ (n : ℕ) (K : Matrix (Fin n) (Fin n) ℂ),
      K.PosDef → complexIntegral K = (K.det.re)⁻¹)

def H3 : Prop := (∀ (n : ℕ) (ω : ℂ) (σ : Fin n → ℝ) (ε : ℝ) (J : Matrix (Fin n) (Fin n) ℝ)
      (z : Fin n → ℂ), n ≠ 0 → (∀ i, σ i ≠ 0) →
      let y : Fin n → ℂ := fun i => (σ i : ℂ) * z i
      (n : ℝ) * Q ω σ ε J y =
        (star z ⬝ᵥ (hessian ω σ ε J *ᵥ z)).re + (n : ℝ) / 2 * ∑ i, ∑ j, (J i j) ^ 2)

def H4 : Prop := (∀ (n : ℕ) (σ : Fin n → ℝ) (f : EuclideanSpace ℂ (Fin n) → ℝ), (∀ i, σ i ≠ 0) →
      AEStronglyMeasurable f volume →
      (∫ z : EuclideanSpace ℂ (Fin n), f ((colScale σ).toEuclideanLin z)) =
        (∏ i, (σ i ^ 2)⁻¹) * ∫ y : EuclideanSpace ℂ (Fin n), f y) ∧ (∀ (n : ℕ) (ω : ℂ) (σ : Fin n → ℝ) (ε : ℝ), n ≠ 0 → (∀ i, σ i ≠ 0) →
      (∫⁻ J : Fin n → Fin n → ℝ, matrixWeight J *
        ∫⁻ z : EuclideanSpace ℂ (Fin n), ENNReal.ofReal (Real.exp
          (-(star (WithLp.ofLp z) ⬝ᵥ (hessian ω σ ε J *ᵥ WithLp.ofLp z)).re))) =
        ENNReal.ofReal (∏ i, (σ i ^ 2)⁻¹) * ∫⁻ y, hatWeight ω σ ε y) ∧ (∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (f : Ω → ℝ), (∀ᵐ x ∂μ, 0 < f x) → Integrable f μ →
      Integrable (fun x => Real.log (f x)) μ →
      (∫ x, Real.log (f x) ∂μ) ≤ Real.log (∫ x, f x ∂μ) ∧
      ((∫ x, Real.log (f x) ∂μ) = Real.log (∫ x, f x ∂μ) ↔
        f =ᵐ[μ] fun _ => ∫ x, f x ∂μ))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_229725.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_229725_R1
