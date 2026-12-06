import OMAStatements.S_mo_233844

-- Reduction mo-233844.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_233844_R1

open OMA.S_mo_233844

def H1 : Prop := (∀ v w : Fin 4, (∀ i, vector v i = vector w i) → v = w)

def H2 : Prop := (∀ x y : Fin 2, ∃ v : Fin 4, vector v 0 = (x.val : ZMod 2) ∧ vector v 1 = (y.val : ZMod 2))

def H3 : Prop := independentPair 1 2

def H4 : Prop := independentPair 1 3 ∧ independentPair 2 3 ∧ (∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ¬ (independentPair a b ∧ independentPair a c ∧ independentPair a d ∧
         independentPair b c ∧ independentPair b d ∧ independentPair c d))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_233844.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_233844_R1
