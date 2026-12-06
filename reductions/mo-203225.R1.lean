import OMAStatements.S_mo_203225

-- Reduction mo-203225.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_203225_R1

open OMA.S_mo_203225

def H1 : Prop := Function.Bijective (List.map collapse)

def H2 : Prop := ∀ (p : Point) (steps : List PairStep),
      steps.foldl fineStep (liftPoint p) = liftPoint ((steps.map collapse).foldl advance p)

def H3 : Prop := ∀ keepEnd : Bool,
        (fineVisits keepEnd (liftPoint p) steps).Nodup ↔
          (vertices keepEnd p (steps.map collapse)).Nodup

def H4 : Prop := (squares p (steps.map collapse)).Nodup

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_203225.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_203225_R1
