import OMAStatements.S_mo_243756

-- Reduction mo-243756.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_243756_R1

open OMA.S_mo_243756

def H1 : Prop := A.transpose = A

def H2 : Prop := B.transpose = B

def H3 : Prop := (∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) →
      0 < dotProduct ![x, y] (A.mulVec ![x, y]) ∧
      0 < dotProduct ![x, y] (B.mulVec ![x, y]))

def H4 : Prop := dotProduct ![1, 10] ((A * A + A * B + B * A).mulVec ![1, 10]) < 0

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_243756.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_243756_R1
