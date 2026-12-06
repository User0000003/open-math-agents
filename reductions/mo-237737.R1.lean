import OMAStatements.S_mo_237737

-- Reduction mo-237737.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_237737_R1

open OMA.S_mo_237737

def H1 : Prop := Irrational (Real.sqrt 2 / 2)

def H2 : Prop := (∀ a b : ℤ, (1 : ℝ) / 2 ≠ (a : ℝ) * (Real.sqrt 2 / 2) + (b : ℝ))

def H3 : Prop := StrictMono (fun n => (pellPair n).2)

def H4 : Prop := (∀ q : ℤ, qualifies q ↔ ∃ n : ℕ, (q.natAbs : ℤ) = (pellPair n).2)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_237737.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_237737_R1
