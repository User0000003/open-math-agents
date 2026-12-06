import OMAStatements.S_oeis_a374385

-- Reduction oeis-a374385.R2: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_oeis_a374385_R2

open OMA.S_oeis_a374385

def H1 : Prop := ∀ n : ℕ, 0<n →
    (∀ k : ℕ,((sourcePoly n).roots.map (·^k)).sum=(parity n:ℂ)*(weight (n.gcd k):ℂ))

def H2 : Prop := ∀ n : ℕ, (sourcePoly n).eval 1=(cyclotomic n ℂ).eval 1

def H3 : Prop := ∀ n : ℕ, (1<n → Squarefree n → sourcePoly n=cyclotomic n ℂ)

def H4 : Prop := ∀ n : ℕ, (1<n → sourcePoly n=cyclotomic (radical n) ℂ) ∧ (((sourcePoly n).roots.card:ℕ):ℂ)=(parity n:ℂ)*(weight n:ℂ)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a374385.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_oeis_a374385_R2
