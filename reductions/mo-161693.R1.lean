import OMAStatements.S_mo_161693

-- Reduction mo-161693.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_161693_R1

open OMA.S_mo_161693

def H1 : Prop := -- 1. Exact Gaussian Feynman–Kac smoothing, classical C^{1,2} PDE, and α-Hölder initial convergence
    ((∀ (b σ : ℝ) (f : ℝ → ℝ) (M : ℝ),
        0 < σ → Measurable f → (∀ y, |f y| ≤ M) →
        ∀ t : ℝ, 0 < t → ∀ x : ℝ,
          fkSemigroup b σ f t x = ∫ y : ℝ, f y * gaussKernel b σ t x y ∧
          HasDerivAt (fun x' => fkSemigroup b σ f t x')
            ((σ * Real.sqrt t)⁻¹ *
              ∫ z : ℝ, f (x + b * t + σ * Real.sqrt t * z) * z * stdGauss z) x ∧
          HasDerivAt (fun x' => deriv (fkSemigroup b σ f t) x')
            ((σ ^ 2 * t)⁻¹ *
              ∫ z : ℝ, f (x + b * t + σ * Real.sqrt t * z) * (z ^ 2 - 1) * stdGauss z) x ∧
          HasDerivAt (fun t' => fkSemigroup b σ f t' x)
            (b * deriv (fkSemigroup b σ f t) x +
              (1 / 2 : ℝ) * σ ^ 2 * deriv (deriv (fkSemigroup b σ f t)) x) t) ∧
      (∀ (b σ L α : ℝ) (f : ℝ → ℝ),
        0 < σ → 0 ≤ L → 0 < α → α ≤ 1 → Measurable f →
        (∀ x y, |f x - f y| ≤ L * |x - y| ^ α) →
        ∀ t : ℝ, 0 < t → ∀ x : ℝ,
          |fkSemigroup b σ f t x - f x| ≤ L * ((|b| * t) ^ α + (σ * Real.sqrt t) ^ α)))

def H2 : Prop := -- 2. Bismut–Elworthy–Li sharp smoothing bounds, α-Hölder Schauder rates, and integrability threshold
    ((∀ (b σ M : ℝ) (f : ℝ → ℝ),
        0 < σ → 0 ≤ M → Measurable f → (∀ y, |f y| ≤ M) →
        ∀ t : ℝ, 0 < t → ∀ x : ℝ,
          |deriv (fkSemigroup b σ f t) x| ≤ M * Real.sqrt (2 / Real.pi) / (σ * Real.sqrt t) ∧
          |deriv (deriv (fkSemigroup b σ f t)) x| ≤ 2 * M / (σ ^ 2 * t)) ∧
      (∀ (b σ L α M : ℝ) (f : ℝ → ℝ),
        0 < σ → 0 ≤ L → 0 < α → α ≤ 1 → Measurable f →
        (∀ y, |f y| ≤ M) → (∀ x y, |f x - f y| ≤ L * |x - y| ^ α) →
        ∀ t : ℝ, 0 < t → ∀ x : ℝ,
          |deriv (fkSemigroup b σ f t) x| ≤ 2 * L * σ ^ (α - 1) * t ^ ((α - 1) / 2) ∧
          |deriv (deriv (fkSemigroup b σ f t)) x| ≤ 5 * L * σ ^ (α - 2) * t ^ ((α - 2) / 2)) ∧
      (∀ (T α : ℝ), 0 < T →
        (IntervalIntegrable (fun t : ℝ => t ^ ((α - 2) / 2)) volume 0 T ↔ 0 < α)))

def H3 : Prop := -- 3. Sharpness of uniform ellipticity (σ = 0 counterexample for α-Hölder vs C² flow differentiation)
    ((∀ (α b t : ℝ), 0 < α → α < 1 →
        (∀ y, |holderCusp α y| ≤ 1) ∧
        (∀ x y, |holderCusp α x - holderCusp α y| ≤ |x - y| ^ α) ∧
        ¬ DifferentiableAt ℝ (fun x => fkSemigroup b 0 (holderCusp α) t x) (-b * t)) ∧
      (∀ (b : ℝ) (f : ℝ → ℝ),
        (∀ y, DifferentiableAt ℝ f y ∧ DifferentiableAt ℝ (deriv f) y) →
        ∀ t x : ℝ,
          HasDerivAt (fun x' => fkSemigroup b 0 f t x') (deriv f (x + b * t)) x ∧
          HasDerivAt (fun x' => deriv (fkSemigroup b 0 f t) x') (deriv (deriv f) (x + b * t)) x ∧
          HasDerivAt (fun t' => fkSemigroup b 0 f t' x) (b * deriv (fkSemigroup b 0 f t) x) t))

def H4 : Prop := -- 4. Variable-coefficient parabolic maximum principle, Chapman–Kolmogorov, and Phragmén–Lindelöf uniqueness
    ((∀ (b σ : ℝ → ℝ) (T a c M : ℝ) (u : ℝ → ℝ → ℝ),
        0 < T → a < c →
        ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.Icc a c) →
        (∀ t ∈ Set.Ioc 0 T, ∀ x ∈ Set.Ioo a c,
          DifferentiableAt ℝ (fun t' => u t' x) t ∧
          DifferentiableAt ℝ (fun x' => u t x') x ∧
          DifferentiableAt ℝ (fun x' => deriv (u t) x') x ∧
          deriv (fun t' => u t' x) t ≤
            b x * deriv (u t) x + (1 / 2 : ℝ) * (σ x) ^ 2 * deriv (deriv (u t)) x) →
        (∀ x ∈ Set.Icc a c, u 0 x ≤ M) →
        (∀ t ∈ Set.Icc 0 T, u t a ≤ M ∧ u t c ≤ M) →
        ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc a c, u t x ≤ M) ∧
      (∀ (b σ M : ℝ) (f : ℝ → ℝ),
        0 < σ → Measurable f → (∀ y, |f y| ≤ M) →
        ∀ t s : ℝ, 0 < t → 0 < s → ∀ x : ℝ,
          fkSemigroup b σ (fkSemigroup b σ f s) t x = fkSemigroup b σ f (t + s) x) ∧
      (∀ (b σ : ℝ → ℝ) (B S T M : ℝ) (u₁ u₂ : ℝ → ℝ → ℝ),
        0 < T →
        (∀ x, |b x| ≤ B) → (∀ x, |σ x| ≤ S) →
        IsClassicalParabolicSol b σ T u₁ →
        IsClassicalParabolicSol b σ T u₂ →
        (∀ t ∈ Set.Icc 0 T, ∀ x, |u₁ t x - u₂ t x| ≤ M) →
        (∀ x, u₁ 0 x = u₂ 0 x) →
        ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, u₁ t x = u₂ t x)) ∧ -- 5. Global variable-drift Duhamel / parametrix fixed-point existence on [0, T] × ℝ
    (∀ (σ T : ℝ) (bPert : BoundedContinuousFunction ℝ ℝ)
        (w₀ : BoundedContinuousFunction (Set.Icc (0 : ℝ) T × ℝ) ℝ),
      0 < σ → 0 < T →
      ∃! w : BoundedContinuousFunction (Set.Icc (0 : ℝ) T × ℝ) ℝ,
        ∀ (t : Set.Icc (0 : ℝ) T) (x : ℝ),
          w (t, x) = w₀ (t, x) +
            ∫ s in Set.Ioo (0 : ℝ) t.1,
              belGradOp σ (t.1 - s)
                (fun y =>
                  if hs : s ∈ Set.Icc (0 : ℝ) T then bPert y * w (⟨s, hs⟩, y) else 0) x)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_161693.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_161693_R1
