import OMAStatements.S_mo_322505

-- Reduction mo-322505.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_322505_R1

open OMA.S_mo_322505

def H1 : Prop := (∀ b : Bool, ∀ x y d : ℝ, 0 ≤ d → |x-y| ≤ d →
      0 < likelihood b x ∧ likelihood b x ≤ 1 ∧
      likelihood b x ≤ Real.exp d*likelihood b y ∧
      likelihood b y ≤ Real.exp d*likelihood b x)

def H2 : Prop := (∀ (u z z' : ℕ → ℝ) (obs : ℕ → Bool) (δ : ℝ), 0 ≤ δ → |z 0-z' 0| ≤ δ →
      (∀ t, z (t+1)=z t+u t) → (∀ t, |z' (t+1)-(z' t+u t)| ≤ δ) →
      (∀ n, |z n-z' n| ≤ δ*((n:ℝ)+1)) ∧
      (∀ n, pathWeight obs z n ≤ Real.exp (accumulatedError δ n)*pathWeight obs z' n ∧
        pathWeight obs z' n ≤ Real.exp (accumulatedError δ n)*pathWeight obs z n))

def H3 : Prop := (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (a b f g : Ω → ℝ) (h ε : ℝ),
      1 ≤ h → Integrable a μ → Integrable b μ →
      Integrable (fun ω => a ω*f ω) μ → Integrable (fun ω => b ω*f ω) μ →
      Integrable (fun ω => b ω*g ω) μ →
      (∀ᵐ ω ∂μ, 0 ≤ a ω ∧ 0 ≤ b ω ∧ a ω ≤ h*b ω ∧ b ω ≤ h*a ω) →
      (∀ᵐ ω ∂μ, 0 ≤ f ω ∧ f ω ≤ 1 ∧ 0 ≤ g ω ∧ g ω ≤ 1 ∧ |f ω-g ω| ≤ ε) →
      0 < (∫ ω, a ω ∂μ) →
      0 < (∫ ω, b ω ∂μ) ∧
      |posteriorMean μ a f-posteriorMean μ b g| ≤ ε+(h-1)/(h+1))

def H4 : Prop := (∀ retained lost x y overflow : ℝ, 0 < retained → 0 ≤ lost → lost ≤ overflow →
      0 ≤ x → x ≤ retained → 0 ≤ y → y ≤ lost →
      |(x+y)/(retained+lost)-x/retained| ≤ overflow/(retained+overflow))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_322505.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_322505_R1
