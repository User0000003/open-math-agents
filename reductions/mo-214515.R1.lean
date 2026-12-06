import OMAStatements.S_mo_214515

-- Reduction mo-214515.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_214515_R1

open OMA.S_mo_214515

def H1 : Prop := (diag positiveDiv ∧ unit positiveDiv ∧ medial positiveDiv)

def H2 : Prop := (∀ (n : ℕ) (s t : Expr n),
      (∀ v : Fin n → PositiveRat, s.eval positiveDiv v = t.eval positiveDiv v) ↔
      ∀ (D : Type) (d : D → D → D), diag d → unit d → medial d →
        ∀ v : Fin n → D, s.eval d v = t.eval d v)

def H3 : Prop := (∃ (D : Type) (d : D → D → D), ¬ diag d ∧ unit d ∧ medial d)

def H4 : Prop := (∃ (D : Type) (d : D → D → D), diag d ∧ ¬ unit d ∧ medial d) ∧ (∃ (D : Type) (d : D → D → D), diag d ∧ unit d ∧ ¬ medial d)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_214515.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_214515_R1
