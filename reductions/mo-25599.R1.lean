import OMAStatements.S_mo_25599

-- Reduction mo-25599.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_25599_R1

open OMA.S_mo_25599

def H1 : Prop := (∀ p : X, act 0 p = p)

def H2 : Prop := (∀ t s : ℂ, ∀ p : X, act t (act s p) = act (t+s) p)

def H3 : Prop := (∀ t : ℂ, ∀ p : X, act t p = p → t = 0)

def H4 : Prop := (∀ p : X, p ∈ U false ∨ p ∈ U true) ∧ (∀ i : Bool,
      Function.Injective (fun q : ℂ × ℂ => chart i q.1 q.2) ∧
      Set.range (fun q : ℂ × ℂ => chart i q.1 q.2) = U i ∧
      (∀ a u t : ℂ, act t (chart i a u) = chart i a (u+t)) ∧
      (∀ p ∈ U i, x p ≠ 0 ∨ z p + sign i ≠ 0) ∧
      (∀ a u : ℂ,
        (a ≠ 0 → (z (chart i a u) - sign i) / a = u) ∧
        (z (chart i a u) + sign i ≠ 0 →
          y (chart i a u) / (z (chart i a u) + sign i) = u))) ∧ (U false ∩ U true = {p | x p ≠ 0}) ∧ (mixedDiagonal = {q | q.1 = q.2 ∧ q.1 ≠ 0}) ∧ ¬ ZariskiClosedPlane mixedDiagonal

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_25599.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_25599_R1
