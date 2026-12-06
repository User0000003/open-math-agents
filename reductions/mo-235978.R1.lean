import OMAStatements.S_mo_235978

-- Reduction mo-235978.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_235978_R1

open OMA.S_mo_235978

def H1 : Prop := ∀ {S : Type*} [Fintype S] [DecidableEq S] (P : TwoPolymatroid S), (dualFun P ∅ = 0)

def H2 : Prop := ∀ {S : Type*} [Fintype S] [DecidableEq S] (P : TwoPolymatroid S), (∀ X Y : Finset S, X ⊆ Y → dualFun P X ≤ dualFun P Y)

def H3 : Prop := ∀ {S : Type*} [Fintype S] [DecidableEq S] (P : TwoPolymatroid S), (∀ X Y : Finset S,
      dualFun P (X ∪ Y) + dualFun P (X ∩ Y) ≤ dualFun P X + dualFun P Y)

def H4 : Prop := ∀ {S : Type*} [Fintype S] [DecidableEq S] (P : TwoPolymatroid S), (∀ x : S, dualFun P {x} ≤ 2) ∧ (∀ X : Finset S,
      IsMatching (dualFun P) X ↔ IsSpanning (P.f) (Finset.univ \ X)) ∧ (∀ X : Finset S,
      IsSpanning (dualFun P) X ↔ IsMatching (P.f) (Finset.univ \ X)) ∧ (∀ (w : S → ℤ) (X : Finset S),
      weight w (Finset.univ \ X) = weight w Finset.univ - weight w X) ∧ (∀ (w : S → ℤ) (t : ℤ),
      (∃ X : Finset S, IsMatching (P.f) X ∧ weight w X = t) ↔
      (∃ Y : Finset S,
        IsSpanning (dualFun P) Y ∧ weight w Y = weight w Finset.univ - t)) ∧ (∀ (w : S → ℤ) (t : ℤ),
      (∃ X : Finset S, IsSpanning (P.f) X ∧ weight w X = t) ↔
      (∃ Y : Finset S,
        IsMatching (dualFun P) Y ∧ weight w Y = weight w Finset.univ - t))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_235978.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_235978_R1
