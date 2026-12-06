import OMAStatements.S_mo_218359

-- Reduction mo-218359.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_218359_R1

open OMA.S_mo_218359

def H1 : Prop := (∀ n : ℕ, 3 ≤ n → ∀ s : ℝ, 0 ≤ s →
      complexityBounds n (uniformInput n s)
        (totalWeight n*Real.log (1+(⌊s/n⌋₊:ℝ))/4)
        (2*(n:ℝ)^3+2*totalWeight n*Real.log (2+s/n)) ∧
      complexityBounds n (growingInput n s)
        (totalWeight n*Real.log (1+(⌊s⌋₊:ℝ))/4)
        (2*(n:ℝ)^3+2*totalWeight n*Real.log (2+s)))

def H2 : Prop := (∀ n : ℕ, 6*totalWeight n=(n:ℝ)*(n-1)*(n+1))

def H3 : Prop := (∀ n : ℕ, n ≤ 2 → ∀ u : State,
      ∃ l : List ℤ, follows (greedy n) u l ∧ sorted n (run u l) ∧ l.length ≤ 1)

def H4 : Prop := (∃ u : State, ∃ g l : List ℤ, (∀ k, ∃ z : ℤ, u k=z) ∧ follows (greedy 4) u g ∧ sorted 4 (run u g) ∧
      follows (legal 4) u l ∧ sorted 4 (run u l) ∧ l.length < g.length)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_218359.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_218359_R1
