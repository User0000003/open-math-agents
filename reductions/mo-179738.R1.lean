import OMAStatements.S_mo_179738

-- Reduction mo-179738.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_179738_R1

open OMA.S_mo_179738

def H1 : Prop := (∀ a b c, Heights a b c →
      Monotone (plateau a b c) ∧ plateau a b c 0 = 0 ∧ plateau a b c 1 = 1)

def H2 : Prop := (∀ a b c d e f, Heights a b c → Heights d e f →
      Heights (a * d) (b * e) (c * f) ∧
      ∀ x, plateau a b c x * plateau d e f x = plateau (a * d) (b * e) (c * f) x)

def H3 : Prop := (∀ a b c, Heights a b c →
      Heights (1 - c) (1 - b) (1 - a) ∧
      ∀ x, 1 - plateau a b c (1 - x) = plateau (1 - c) (1 - b) (1 - a) x)

def H4 : Prop := Function.Injective (fun p : ℝ × ℝ × ℝ => plateau p.1 p.2.1 p.2.2)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_179738.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_179738_R1
