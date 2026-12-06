import OMAStatements.S_mo_333492

-- Reduction mo-333492.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_333492_R1

open OMA.S_mo_333492

def H1 : Prop := (∀ d p, Filtered d p → Graded d (leading d p))

def H2 : Prop := (∀ d q, Graded d q → ∃ p, Filtered d p ∧ leading d p = q)

def H3 : Prop := (∀ d p q, Filtered d p → Filtered d q →
      (leading d p = leading d q ↔ ∀ n, p n = q n ∨ (p n - q n).totalDegree < d))

def H4 : Prop := ∀ d e p q, Filtered d p → Filtered e q →
      leading (d + e) (fun n => p n * q n) = fun n => leading d p n * leading e q n

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_333492.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_333492_R1
