import OMAStatements.S_mo_171573

-- Reduction mo-171573.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_171573_R1

open OMA.S_mo_171573

def H1 : Prop := (∀ f, RepFun k f ↔ ShiftFinite k f)

def H2 : Prop := (∃ A : Subalgebra k (ℤ → k), ∀ f, f ∈ A ↔ RepFun k f)

def H3 : Prop := (∀ f, RepFun k f → RepFun k (fun n => f (-n)))

def H4 : Prop := (∀ f, RepFun k f → ∃ (d : ℕ) (p q : Fin d → ℤ → k), (∀ i, RepFun k (p i) ∧ RepFun k (q i)) ∧ ∀ a b, f (a+b) = ∑ i, p i a * q i b)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_171573.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_171573_R1
