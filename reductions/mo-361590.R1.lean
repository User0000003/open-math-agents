import OMAStatements.S_mo_361590

-- Reduction mo-361590.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_361590_R1

open OMA.S_mo_361590

def H1 : Prop := (∀ (S : Finset Plane) (hS : S.Nonempty), ∃ b ∈ frontier (convexHull ℝ (S : Set Plane)),
      Encloses (S : Set Plane) b (radius S hS b) ∧
      ∀ (c : Plane) (r : ℝ), Encloses (S : Set Plane) c r → radius S hS b ≤ r)

def H2 : Prop := (∀ (S : Finset Plane), S.Nonempty → ∀ c : Plane,
      Oriented (S : Set Plane) c ↔ c ∉ interior (convexHull ℝ (S : Set Plane)))

def H3 : Prop := (∀ (s : ShapeCost) (S : Finset Point), noncollinear S →
      ∃ a p, (allowed s a p ∧ feasible a S p) ∧ ∀ a' q,
        allowed s a' q → feasible a' S q → cost a p ≤ cost a' q)

def H4 : Prop := (∀ k (s : ShapeCost) (S : Finset Point), noncollinear S →
      ∃ a p, polyFeasible s a S p ∧ ∀ a' q, polyFeasible s a' S q →
        polyValue k a p ≤ polyValue k a' q) ∧ (∀ (s : ShapeCost) (S : Finset Point), noncollinear S → ∀ bits : ℕ,
      (∃ a p, certificate s S bits a p) ∧
      ∀ a p, certificate s S bits a p → allowed s a p ∧ feasible a S p ∧
        ∀ a' p', allowed s a' p' → feasible a' S p' →
          cost a p ≤ (1+(1/2:ℝ)^bits)*cost a' p') ∧ (∀ k, (upperPolynomial k).natDegree ≤ 4*k+1)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_361590.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_361590_R1
