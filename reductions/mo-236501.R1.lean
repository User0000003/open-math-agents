import OMAStatements.S_mo_236501

-- Reduction mo-236501.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_236501_R1

open OMA.S_mo_236501

def H1 : Prop := (∀ w : W, below 1 w ∧ below w coxeter ↔ w=1 ∨ w∈refls ∨ w=coxeter)

def H2 : Prop := (∀ R : W → W → Prop, Intrinsic R → idealCount (onIndices R) = 8)

def H3 : Prop := idealCount rootLE = 5

def H4 : Prop := (∀ i j, onIndices labeled i j ↔ rootLE i j) ∧ ¬ Intrinsic labeled

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_236501.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_236501_R1
