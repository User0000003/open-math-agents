import OMAStatements.S_mo_224376

-- Reduction mo-224376.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_224376_R1

open OMA.S_mo_224376

def H1 : Prop := ∀ printed : Bool, 0 < radius printed

def H2 : Prop := ∀ printed : Bool, Real.sin (angle printed) ≠ 0

def H3 : Prop := ∀ printed : Bool, (∀ n : ℕ, plot printed n =
        ellipsePoint printed (phase n) ((↑n * angle printed : ℝ) : Real.Angle))

def H4 : Prop := ∀ printed : Bool, (∀ i : Fin 6, closure (Set.range fun n : ℕ => plot printed (6 * (n + 1) + i.val)) =
        Set.range (ellipsePoint printed i)) ∧ Function.Injective (fun i : Fin 6 => Set.range (ellipsePoint printed i))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_224376.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_224376_R1
