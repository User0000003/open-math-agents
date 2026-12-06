import OMAStatements.S_mo_235650

-- Reduction mo-235650.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_235650_R1

open OMA.S_mo_235650

def H1 : Prop := (∀ J h : ℝ, 0 ≤ h → h ≤ J →
      (∀ q₁ q₂, admissible q₁ → admissible q₂ → finalValue J h q₁ q₂ ≤ J) ∧
        finalValue J h plus greedy = J)

def H2 : Prop := (∀ J h : ℝ, 0 ≤ h → h ≤ J → ∀ β : Policy, (∀ s i, 0 ≤ β s i) →
      ∀ q₂ : Policy, admissible q₂ → finalValue J h (firstHeatBath J h β) q₂ ≤ J-h)

def H3 : Prop := (∀ J h : ℝ, J < 2*h → h ≤ J → ∀ β : Policy, (∀ s i, 0 ≤ β s i) →
      ∀ q₂ : Policy, admissible q₂ →
        finalValue J h (firstHeatBath J h β) q₂ < finalValue J h plus plus)

def H4 : Prop := (let guide := firstHeatBath 0 1 (constantPolicy (Real.log 7/2));
      finalValue 1 (3/4) guide guide = 3/8 ∧
        ∀ β : Policy, (∀ s i, 0 ≤ β s i) → ∀ q₂ : Policy, admissible q₂ →
          finalValue 1 (3/4) (firstHeatBath 1 (3/4) β) q₂ ≤ 1/4)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_235650.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_235650_R1
