import OMAStatements.S_mo_124612

-- Reduction mo-124612.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_124612_R1

open OMA.S_mo_124612

def H1 : Prop := ∀ b t : ℝ, 0 < b →
  HasDerivAt (fun s : ℝ => Real.exp (-b*s)) (-b*Real.exp (-b*t)) t

def H2 : Prop := ∀ b t : ℝ, (t ≠ 0 → Real.log |Real.exp (-b*t)| / t = -b)

theorem main : H1 → H2 → type_of% @OMA.S_mo_124612.main := by
  intro h1 h2
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2⟩

end OMA.R_mo_124612_R1
