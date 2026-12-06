import OMAStatements.S_mo_153595

-- Reduction mo-153595.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_153595_R1

open OMA.S_mo_153595

def H1 : Prop := ∀ {X V : Type*} [Fintype X] [Fintype V] (p : X → ℝ) (C : V → X → ℝ), Distribution p → (∀ x, 0 < p x) → Kernel C →
      (∀ {Z : Type*} [Fintype Z] (w : Z → ℝ) (q : Z → X → ℝ),
        information p w q =
          ∑ x, ∑ z, (w z * q z x) * Real.log ((w z * q z x) / (p x * w z)))

def H2 : Prop := ∀ {X V : Type*} [Fintype X] [Fintype V] (p : X → ℝ) (C : V → X → ℝ), (∀ {Z : Type*} [Fintype Z] (K : X → Z → ℝ),
        (∀ x, Distribution (K x)) ↔
          ∃ (w : Z → ℝ) (q : Z → X → ℝ), Release p w q ∧
            ∀ x z, p x * K x z = w z * q z x)

def H3 : Prop := ∀ {X V : Type*} [Fintype X] [Fintype V] (p : X → ℝ) (C : V → X → ℝ), (∀ {Z : Type*} [Fintype Z] (w : Z → ℝ) (q : Z → X → ℝ),
        Release p w q → information (push C p) w (fun z => push C (q z)) = 0 →
        0 < information p w q → ∃ h : X → ℝ, h ≠ 0 ∧ push C h = 0)

def H4 : Prop := ∀ {X V : Type*} [Fintype X] [Fintype V] (p : X → ℝ) (C : V → X → ℝ), ((∃ h : X → ℝ, h ≠ 0 ∧ push C h = 0) →
        ∃ q : Bool → X → ℝ,
          Release p (fun _ => 1 / 2) q ∧
          information (push C p) (fun _ : Bool => 1 / 2) (fun z => push C (q z)) = 0 ∧
          0 < information p (fun _ : Bool => 1 / 2) q) ∧ (∀ {Z : Type*} [Fintype Z] (w : Z → ℝ) (q : Z → X → ℝ) (η κ : ℝ),
        Release p w q → 0 < η → (∀ x, η ≤ p x) → 0 < κ →
        (∀ h : X → ℝ, (∑ x, h x) = 0 →
          κ * squaredNorm h ≤ squaredNorm (push C h)) →
        κ * η * information p w q ≤
          4 * information (push C p) w (fun z => push C (q z)))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_153595.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_153595_R1
