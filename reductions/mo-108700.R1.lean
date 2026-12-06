import OMAStatements.S_mo_108700

-- Reduction mo-108700.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_108700_R1

open OMA.S_mo_108700

def H1 : Prop := (∀ m : ℕ, ∀ s x : ℝ, 0<s → strictRoundingCell m s x →
      ∀ j : ℤ, j ≠ (m:ℤ) → |x-(m:ℝ)*s| < |x-(j:ℝ)*s|)

def H2 : Prop := (strictRoundingCell 6369051672525773 (1/2^52) (Real.sqrt 2) ∧
      strictRoundingCell 6369051672525772 (1/2^53) (1/lowerRoot) ∧
      strictRoundingCell 9007199254740990 (1/2^54) (lowerRatio^2) ∧
      corner-roundedSquare = 1/2^54 ∧ Real.sqrt (corner-roundedSquare) = 1/2^27 ∧
      exampleMatrix.det = -(1/2^53) ∧
      energy exampleMatrix ![-1/2,1] < 0 ∧ 0 < energy exampleMatrix ![1,0])

def H3 : Prop := (∀ u : ℝ, 0 ≤ u → u < 1 → ∀ (ps : List ℝ) (a q : ℝ), roundedUpdate u ps a q →
      |a-(q+ps.sum)| ≤ gamma u (ps.length+2)*(|q|+(ps.map abs).sum))

def H4 : Prop := (∀ (n : ℕ) (A L : Mat n) (g : ℝ), 0≤g → g<1 →
      (∀ i, 0 < L i i) → (∀ i j, |A i j-factorGram L i j| ≤ g*absGram L i j) →
      (∀ i, 0 < A i i) ∧
      (∀ x : Fin n → ℝ, -(g/(1-g))*(∑ i, A i i)*(∑ i, (x i)^2) ≤ energy A x) ∧
      (∀ x : Fin n → ℝ, -(g/(1-g))*(n:ℝ)*(∑ i, (x i)^2) ≤ energy (scaled A) x)) ∧ (∀ (n : ℕ) (u : ℝ) (A L : Mat n), 0 ≤ u → u < 1 → gamma u (n+2) < 1 →
      completed u A L →
      (∀ i j, |A i j-factorGram L i j| ≤ gamma u (n+2)*absGram L i j) ∧
      (∀ i, 0 < A i i) ∧
      (∀ x : Fin n → ℝ, -(gamma u (n+2)/(1-gamma u (n+2)))*(n:ℝ)*(∑ i, (x i)^2) ≤
        energy (scaled A) x))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_108700.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_108700_R1
