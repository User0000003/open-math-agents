import OMAStatements.S_mo_366286

-- Reduction mo-366286.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_366286_R1

open OMA.S_mo_366286

def H1 : Prop := ∀ (f g : RatFunc ℂ), f ≠ 0 → g ≠ 0 →
    (sourcePair f g ↔ rowHolds (leading g) (solve f g))

def H2 : Prop := ∀ (f g : RatFunc ℂ), (∀ c : ℂˣ, sourcePair f (withLeading g c) ↔ rowHolds c (solve f g))

def H3 : Prop := ∀ (f g : RatFunc ℂ), ∀ (n : ℤ) (w : ℂˣ), solve f g = some (n,w) →
      n = (exponentGCD (symbolRows f g) : ℤ)

def H4 : Prop := ∀ (f g : RatFunc ℂ), (∃ c₀ : ℂˣ, ∀ c : ℂˣ, sourcePair f (withLeading g c) ↔ (c/c₀)^n = 1) ∧ (0<n → Nat.card { c : ℂˣ // sourcePair f (withLeading g c) } = n.toNat)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_366286.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_366286_R1
