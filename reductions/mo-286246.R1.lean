import OMAStatements.S_mo_286246

-- Reduction mo-286246.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_286246_R1

open OMA.S_mo_286246

def H1 : Prop := ContDiff ℝ (⊤ : ℕ∞) shear

def H2 : Prop := Function.Bijective shear

def H3 : Prop := (∀ p : ℝ × ℝ, Function.Injective (anchor p))

def H4 : Prop := (∀ c t : ℝ, HasDerivAt (leaf c) (anchor (leaf c t) 1) t) ∧ (∀ c t : ℝ, HasDerivAt (fun s => anchor (leaf c s) 1) (0,2) t) ∧ (∀ p v, v ∈ Set.range (anchor p) → anchor p (split v) = v) ∧ (∀ c t f g, DifferentiableAt ℝ f t → DifferentiableAt ℝ g t →
      push c (br f g) t = vbr (push c f) (push c g) t ∧
      br (split ∘ push c f) (split ∘ push c g) t - split (vbr (push c f) (push c g) t) = 0)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_286246.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_286246_R1
