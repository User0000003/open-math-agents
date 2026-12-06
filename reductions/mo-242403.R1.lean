import OMAStatements.S_mo_242403

-- Reduction mo-242403.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_242403_R1

open OMA.S_mo_242403

def H1 : Prop := ∀ a b : ℝ, a ≤ b →
      (∀ c l β M q : ℝ, 0 ≤ M → 0 ≤ q → q < 1 →
        (∀ x ∈ Icc a b, |Real.exp (l*x)/2| ≤ M) →
        (∀ x ∈ Icc a b, |(1+ratio c β x)/2| ≤ q) →
        CertifiedSeries a b M q (∫ x in a..b, quotient c l β x) (lowTerm c l β a b))

def H2 : Prop := ∀ a b : ℝ, (∀ c l β M q : ℝ, c ≠ 0 → (∀ x ∈ Icc a b, x ≠ 0) →
        0 ≤ M → 0 ≤ q → q < 1 →
        (∀ x ∈ Icc a b, |-Real.exp (l*x)/ratio c β x| ≤ M) →
        (∀ x ∈ Icc a b, |(ratio c β x)⁻¹| ≤ q) →
        CertifiedSeries a b M q (∫ x in a..b, quotient c l β x) (highTerm c l β a b))

def H3 : Prop := ∀ a b : ℝ, (∀ r : ℝ, r ≠ 1 → |(1+r)/2| < 1 ∨ (r ≠ 0 ∧ |r⁻¹| < 1))

def H4 : Prop := ∀ a b : ℝ, (∀ M q : ℝ, 0 < a → 0 ≤ M → 0 ≤ q → q < 1 →
        (∀ x ∈ Icc a b, x ≠ 1) →
        (∀ x ∈ Icc a b, |1/(Real.sqrt 2 * Real.log x)| ≤ M) →
        (∀ x ∈ Icc a b, |(1-4*x)/2| ≤ q) →
        CertifiedSeries a b M q (∫ x in a..b, logarithmKernel x) (logLowTerm a b)) ∧ (∀ M q : ℝ, 0 < a → 0 ≤ M → 0 ≤ q → q < 1 →
        (∀ x ∈ Icc a b, x ≠ 1) →
        (∀ x ∈ Icc a b, |1/(2*Real.sqrt x * Real.log x)| ≤ M) →
        (∀ x ∈ Icc a b, |-1/(4*x)| ≤ q) →
        CertifiedSeries a b M q (∫ x in a..b, logarithmKernel x) (logHighTerm a b)) ∧ (∀ x : ℝ, 0 < x → |(1-4*x)/2| < 1 ∨ |-1/(4*x)| < 1) ∧ (∀ x : ℝ, 1/(Real.exp x-x) = quotient 1 (-1) (-1) x ∧
        1/(x*Real.exp x-1) = -quotient 1 0 1 x) ∧ ((∀ t ∈ Icc a b, Real.exp t+t ≠ 0) →
        (∫ x in Real.exp a..Real.exp b, 1/(x+Real.log x)) =
          ∫ t in a..b, quotient (-1) 0 (-1) t) ∧ (0 < a → (∀ t ∈ Icc (logChange a) (logChange b), t ≠ 1) →
        (∫ x in a..b, 1/(Real.log x+Real.log (x+1))) =
          ∫ t in logChange a..logChange b, logarithmKernel t) ∧ (∀ l : ℝ, ∀ k : ℤ, (1 ≤ k ∨ ∀ x ∈ Icc a b, x ≠ 0) →
        (k:ℝ)*moment l (k-1) a b + l*moment l k a b =
          b^k*Real.exp (l*b) - a^k*Real.exp (l*a)) ∧ (∀ k : ℕ, moment 0 k a b = (b^(k+1)-a^(k+1))/(k+1)) ∧ (∀ l : ℝ, l ≠ 0 → moment l 0 a b = (Real.exp (l*b)-Real.exp (l*a))/l) ∧ ((∀ x ∈ Icc a b, x ≠ 0) → moment 0 (-1) a b = Real.log (b/a)) ∧ (∀ l : ℝ, l ≠ 0 → (∀ x ∈ Icc a b, x ≠ 0) →
        moment l (-1) a b = eiDifference (l*a) (l*b))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_242403.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_242403_R1
