import OMAStatements.S_mo_277371

-- Reduction mo-277371.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_277371_R1

open OMA.S_mo_277371

def H1 : Prop := (∀ t : ℝ, Isometry (flow t))

def H2 : Prop := (∀ z : H, flow 0 z = z)

def H3 : Prop := (∀ (s t : ℝ) (z : H), flow (s + t) z = flow s (flow t z))

def H4 : Prop := (∀ z w : H, (∃ f : H ≃ᵢ H, f z = w) ↔ z.val.re = w.val.re) ∧ (∀ z : H, ∃ w : H, z.val.im = w.val.im ∧ ¬ (∃ f : H ≃ᵢ H, f z = w))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_277371.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_277371_R1
