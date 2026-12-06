import OMAStatements.S_mo_268478

-- Reduction mo-268478.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_268478_R1

open OMA.S_mo_268478

def H1 : Prop := (∀ (n : ℕ) (G : SimpleGraph (Fin n)), 0 < n → 0 ≤ q G ∧ q G < 1)

def H2 : Prop := (∀ k : ℕ, 1 ≤ k → 0 ≤ qSup k ∧ qSup k ≤ 1)

def H3 : Prop := qSup 1 = 0

def H4 : Prop := qSup 2 = 1

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_268478.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_268478_R1
