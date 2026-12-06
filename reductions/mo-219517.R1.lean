import OMAStatements.S_mo_219517

-- Reduction mo-219517.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_219517_R1

open OMA.S_mo_219517

def H1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    (c : K), c ≠ 0 →
    (∀ f : K[X], f ≠ 0 → digitBound p (f.rootMultiplicity c) ≤ f.support.card)

def H2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    (c : K), (∀ m : ℕ, ((X-C c)^m).rootMultiplicity c = m ∧
      ((X-C c)^m).support.card = digitBound p m)

theorem main : H1 → H2 → type_of% @OMA.S_mo_219517.main := by
  intro h1 h2
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2⟩

end OMA.R_mo_219517_R1
