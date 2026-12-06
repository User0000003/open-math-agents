import OMAStatements.S_mo_106899

-- Reduction mo-106899.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_106899_R1

open OMA.S_mo_106899

def H1 : Prop := ∀ (R : Type) [CommRing R] (n : ℕ) (A B : Matrix (Fin n) (Fin n) R), UnitUpper (liftA A)

def H2 : Prop := ∀ (R : Type) [CommRing R] (n : ℕ) (A B : Matrix (Fin n) (Fin n) R), UnitUpper (liftB B)

def H3 : Prop := ∀ (R : Type) [CommRing R] (n : ℕ) (A B : Matrix (Fin n) (Fin n) R), liftA A * liftB B = fun p q =>
          if p.1 = q.1 then (if p.2 = q.2 then 1 else 0)
          else if p.1 = 0

def H4 : Prop := ∀ (R : Type) [CommRing R] (n : ℕ) (A B : Matrix (Fin n) (Fin n) R), q.1 = 1 then A p.2 q.2
          else if p.1 = 1 ∧ q.1 = 2 then B p.2 q.2
          else if p.1 = 0 ∧ q.1 = 2 then (A * B) p.2 q.2 else 0

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_106899.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_106899_R1
