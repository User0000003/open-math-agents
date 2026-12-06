import OMAStatements.S_mo_230428

-- Reduction mo-230428.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_230428_R1

open OMA.S_mo_230428

def H1 : Prop := (({3, 4} : Multiset ℕ) ×ˢ ({2, 5, 5} : Multiset ℕ)).map (fun x => x.1 * x.2) =
      ({6, 8, 15, 15, 20, 20} : Multiset ℕ)

def H2 : Prop := Multiset.card ({3, 4} : Multiset ℕ) = 2

def H3 : Prop := Multiset.card ({2, 5, 5} : Multiset ℕ) = 3

def H4 : Prop := Multiset.card ({6, 8, 15, 15, 20, 20} : Multiset ℕ) = 2 * 3

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_230428.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_230428_R1
