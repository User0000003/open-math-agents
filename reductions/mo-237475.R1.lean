import OMAStatements.S_mo_237475

-- Reduction mo-237475.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_237475_R1

open OMA.S_mo_237475

def H1 : Prop := (∀ a b c : D, bracket (a + b) c = bracket a c + bracket b c)

def H2 : Prop := (∀ (q : ℚ) (a b : D), bracket (q • a) b = q • bracket a b)

def H3 : Prop := (∀ a b : D, bracket a b = -bracket b a)

def H4 : Prop := (∀ a b c : D, bracket a (bracket b c) = 0) ∧ (∃ a b : D, bracket a b ≠ 0) ∧ (∀ a b c : D, pairing (a + b) c = pairing a c + pairing b c) ∧ (∀ (q : ℚ) (a b : D), pairing (q • a) b = q * pairing a b) ∧ (∀ a b : D, pairing a b = pairing b a) ∧ (∀ a b c : D, pairing (bracket a b) c = pairing a (bracket b c)) ∧ (∀ a b : D, Left a → Left b → Left (bracket a b)) ∧ (∀ a b : D, Right a → Right b → Right (bracket a b)) ∧ (∀ a : D, ∃ b c : D, Left b ∧ Right c ∧ a = b + c) ∧ (∀ a : D, Left a ∧ Right a → a = 0) ∧ (∀ a : D, (∀ b : D, Left b → pairing a b = 0) ↔ Left a) ∧ (∀ a : D, (∀ b : D, Right b → pairing a b = 0) ↔ Right a)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_237475.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_237475_R1
