import OMAStatements.S_mo_233946

-- Reduction mo-233946.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_233946_R1

open OMA.S_mo_233946

def H1 : Prop := ∀ (n : ℕ) [NeZero n], 3 ≤ n → ∀ x : ZMod n → ℂ,
    (simpleWalk (·+1) x ↔ gramSimple (ZMod.dft x))

def H2 : Prop := ∀ (n : ℕ) [NeZero n], (supportsHull (·+1) x ↔ gramSupport (ZMod.dft x))

def H3 : Prop := ∀ (n : ℕ) [NeZero n], (supportsHull (·+1) x ↔ psdSupport (ZMod.dft x))

def H4 : Prop := ∀ (n : ℕ) [NeZero n], (simpleConvex x ↔ gramSimple (ZMod.dft x) ∧ gramSupport (ZMod.dft x)) ∧ (dominatedModes (ZMod.dft x) → simpleConvex x)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_233946.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_233946_R1
