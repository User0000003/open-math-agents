import OMAStatements.S_mo_171643

-- Reduction mo-171643.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_171643_R1

open OMA.S_mo_171643

def H1 : Prop := (∀ runs : List ℕ, (∀ k ∈ runs, 0 < k) →
      rootedLatticeCount normalizedTurn runs =
        (((directionWords runs.length).filter (admissibleWord normalizedTurn 0 [0] [] runs)).toFinset).card)

def H2 : Prop := (∀ (a b : SnakeDir) (ds : List SnakeDir), permitted turnAllowed [] (a::b::ds) = true →
      ∃ f, IsFrame f ∧ permitted normalizedTurn [] ((a::b::ds).map f) = true)

def H3 : Prop := (∀ (f : SnakeDir → SnakeDir), IsFrame f → ∀ (a b : SnakeDir) (ds : List SnakeDir),
      permitted normalizedTurn [] (a::b::ds) = true →
      permitted normalizedTurn [] ((a::b::ds).map f) = true → (a::b::ds).map f = a::b::ds)

def H4 : Prop := ∀ (r : List ℕ) (maximize : Bool), r ∈ optimalSignatures maximize ↔ physicalSignature r ∧ ∀ s, physicalSignature s → (if maximize then signatureScore s ≤ signatureScore r
        else signatureScore r ≤ signatureScore s)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_171643.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_171643_R1
