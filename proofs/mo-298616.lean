import OMAStatements.S_mo_298616
import Mathlib

/-!
Integrating-factor quadrature for a one-dimensional diffusion: the explicit solution of the
second order ODE satisfies the initial condition and the equation.
-/

theorem OMA.solution : type_of% @OMA.S_mo_298616.main := by
  intro σ μ g hσ hμ hg hne β a c d
  dsimp only
  set p : ℝ → ℝ := fun x => 2 * μ x / (σ x) ^ 2 with hp_def
  set q : ℝ → ℝ := fun x => 2 * (β - g x) / (σ x) ^ 2 with hq_def
  set M : ℝ → ℝ := fun x => Real.exp (∫ t in a..x, p t) with hM_def
  set N : ℝ → ℝ := fun x => d + ∫ t in a..x, M t * q t with hN_def
  set v : ℝ → ℝ := fun x => N x / M x with hv_def
  set f : ℝ → ℝ := fun x => c + ∫ t in a..x, v t with hf_def
  have hp : Continuous p := by
    rw [hp_def]
    exact (continuous_const.mul hμ).div (hσ.pow 2) fun x => pow_ne_zero 2 (hne x)
  have hq : Continuous q := by
    rw [hq_def]
    exact (continuous_const.mul (continuous_const.sub hg)).div (hσ.pow 2) fun x => pow_ne_zero 2 (hne x)
  have hprim : Continuous fun x => ∫ t in a..x, p t :=
    intervalIntegral.continuous_primitive (fun _ _ => hp.intervalIntegrable _ _) a
  have hMcont : Continuous M := by
    rw [hM_def]; exact Real.continuous_exp.comp hprim
  have hMpos : ∀ x, 0 < M x := by intro x; rw [hM_def]; exact Real.exp_pos _
  have hMderiv : ∀ x, HasDerivAt M (M x * p x) x := by
    intro x
    rw [hM_def]
    have h1 : HasDerivAt (fun y => ∫ t in a..y, p t) (p x) x :=
      intervalIntegral.integral_hasDerivAt_right (hp.intervalIntegrable a x)
        hp.aestronglyMeasurable.stronglyMeasurableAtFilter hp.continuousAt
    have h2 := (Real.hasDerivAt_exp (∫ t in a..x, p t)).comp x h1
    have h3 : HasDerivAt (fun y => Real.exp (∫ t in a..y, p t))
        (Real.exp (∫ t in a..x, p t) * p x) x := h2
    exact h3
  have hMq : Continuous fun t => M t * q t := hMcont.mul hq
  have hNcont : Continuous N := by
    rw [hN_def]
    exact continuous_const.add (intervalIntegral.continuous_primitive (fun _ _ => hMq.intervalIntegrable _ _) a)
  have hNderiv : ∀ x, HasDerivAt N (M x * q x) x := by
    intro x
    rw [hN_def]
    have h1 : HasDerivAt (fun y => ∫ t in a..y, M t * q t) (M x * q x) x :=
      intervalIntegral.integral_hasDerivAt_right (hMq.intervalIntegrable a x)
        hMq.aestronglyMeasurable.stronglyMeasurableAtFilter hMq.continuousAt
    exact h1.const_add d
  have hvderiv : ∀ x, HasDerivAt v ((M x * q x * M x - N x * (M x * p x)) / (M x) ^ 2) x := by
    intro x
    rw [hv_def]
    exact (hNderiv x).div (hMderiv x) (ne_of_gt (hMpos x))
  have hv_eq : ∀ x, deriv v x = q x - v x * p x := by
    intro x
    have h := (hvderiv x).deriv
    rw [h, hv_def]
    have hMx : M x ≠ 0 := ne_of_gt (hMpos x)
    field_simp
    try ring
  have hvcont : Continuous v := by
    rw [hv_def]
    exact hNcont.div hMcont fun x => ne_of_gt (hMpos x)
  have hfderiv : ∀ x, HasDerivAt f (v x) x := by
    intro x
    rw [hf_def]
    have h1 : HasDerivAt (fun y => ∫ t in a..y, v t) (v x) x :=
      intervalIntegral.integral_hasDerivAt_right (hvcont.intervalIntegrable a x)
        hvcont.aestronglyMeasurable.stronglyMeasurableAtFilter hvcont.continuousAt
    exact h1.const_add c
  have hderivf : deriv f = v := funext fun x => (hfderiv x).deriv
  refine ⟨?_, ?_, ?_⟩
  · simp
  · rw [hderivf]
    simp only [hv_def, hN_def, hM_def, intervalIntegral.integral_same, Real.exp_zero, add_zero, div_one]
  · intro x
    have hsx : σ x ≠ 0 := hne x
    rw [hderivf, hv_eq x, hp_def, hq_def]
    field_simp
    try ring
