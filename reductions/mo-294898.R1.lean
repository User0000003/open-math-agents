import OMAStatements.S_mo_294898

-- Reduction mo-294898.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_294898_R1

open OMA.S_mo_294898

def H1 : Prop := ∀ (P L : Type) [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]
    [∀ (p : P) (l : L), Decidable (p ∈ l)], Fintype.card P = ProjectivePlane.order P L ^ 2 + ProjectivePlane.order P L + 1

def H2 : Prop := ∀ (P L : Type) [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]
    [∀ (p : P) (l : L), Decidable (p ∈ l)], Fintype.card L = ProjectivePlane.order P L ^ 2 + ProjectivePlane.order P L + 1

def H3 : Prop := ∀ (P L : Type) [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]
    [∀ (p : P) (l : L), Decidable (p ∈ l)], Function.Injective (vec P L)

def H4 : Prop := ∀ (P L : Type) [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]
    [∀ (p : P) (l : L), Decidable (p ∈ l)], (∀ l : L, ∑ p, vec P L l p ^ 2 = 1) ∧ ∀ l l' : L, l ≠ l' →
      ∑ p, vec P L l p * vec P L l' p = 1 / ((ProjectivePlane.order P L : ℝ) + 1)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_294898.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_294898_R1
