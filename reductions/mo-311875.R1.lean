import OMAStatements.S_mo_311875

-- Reduction mo-311875.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_311875_R1

open OMA.S_mo_311875

def H1 : Prop := original.card = 36

def H2 : Prop := original ∈ crackPatterns

def H3 : Prop := pivotCount occupied allowedPaint firstFree 216 candidates Finset.univ ∅ = crackPatterns.card

def H4 : Prop := ∀ (U : Finset Placement) (R : Finset Cell) (used : Finset Placement) (c : Cell),
      c ∈ R → (completions occupied allowedPaint U R used).card =
        ∑ a ∈ choices occupied U R c,
          (completions occupied allowedPaint (U.erase a) (R \ occupied a) (insert a used)).card

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_311875.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_311875_R1
