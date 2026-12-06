import OMAStatements.S_mo_179414

-- Reduction mo-179414.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_179414_R1

open OMA.S_mo_179414

def H1 : Prop := ∀ b c d : ℝ, b ^ 2 + c ^ 2 + d ^ 2 = 1 →
      q b c d * q b c d = -1

def H2 : Prop := ∀ b c d : ℝ, (∀ z w : ℂ, φ b c d (z * w) = φ b c d z * φ b c d w)

def H3 : Prop := ∀ b c d : ℝ, φ b c d 1 = 1

def H4 : Prop := ∀ b c d : ℝ, ∀ z : ℂ, ‖z‖ = 1 → Quaternion.normSq (φ b c d z) = 1

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_179414.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_179414_R1
