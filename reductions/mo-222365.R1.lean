import OMAStatements.S_mo_222365

-- Reduction mo-222365.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_222365_R1

open OMA.S_mo_222365

def H1 : Prop := (∀ (K : Type*) [Field K] (q : K), Regular q →
      (a q q = q/(1-2*q) ∧
        1-a q q = (1-3*q)/(1-2*q) ∧
        c q q = -q^2*((1-2*q^2)/((1-2*q)*(1-3*q^2)))) ∧
      (∀ (f : K → K) (z : K), RegularAt q z →
        bad q f z - original q f z =
          (c z q / c q q)*(f q-original q f q) ∧
        good q f z - original q f z =
          (a z q / (1-a q q))*(original q f q-f q) ∧
        repaired q f z = original q f z) ∧
      (∀ (f : K → K) (n : ℕ), ((bad q)^[n] f) q = f q) ∧
      (∀ f : K → K, FixedOnRegular original q f → FixedOnRegular bad q f) ∧
      (∀ f : K → K, FixedOnRegular good q f ↔ FixedOnRegular original q f) ∧
      (∀ z : K, RegularAt q z →
        (z-2*q)*r0Denominator z q*r0Denominator q q*bad q (fun _ => 0) z =
          (z-2*q)*r0Denominator q q*r0Numerator z q +
            q*r0Denominator z q*r0Numerator q q))

def H2 : Prop := (∀ q : ℝ, 0 < q → q < 1/4 → Regular q)

def H3 : Prop := (¬ ∃ f : Series, BadFirstSeries f)

def H4 : Prop := (badDenominatorSeries.order = 2 ∧ goodDenominatorSeries.order = 0)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_222365.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_222365_R1
