import OMAStatements.S_mo_112232

-- Reduction mo-112232.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_112232_R1

open OMA.S_mo_112232

def H1 : Prop := ∀ n d k l : ℕ, (∀ c : Exp n d → ℂ,
      Module.finrank ℂ (shiftedSpan k l (ofCoeffs n d c)) ≤ answer n d k l)

def H2 : Prop := ∀ n d k l : ℕ, (∃ p : MvPolynomial (Exp n d) ℂ, p ≠ 0 ∧ p.totalDegree ≤ answer n d k l ∧
      ∀ c : Exp n d → ℂ, eval c p ≠ 0 →
        Module.finrank ℂ (shiftedSpan k l (ofCoeffs n d c)) = answer n d k l)

def H3 : Prop := ∀ n d k l : ℕ, (∀ f : Poly n, f.IsHomogeneous d → ∃ c : Exp n d → ℂ, ofCoeffs n d c = f)

def H4 : Prop := ∀ n d k l : ℕ, (0 < n → 0 < k → k ≤ d → (n-1)*(d-k-1) ≤ l →
      answer n d k l = (n+(d-k+l)-1).choose (d-k+l))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_112232.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_112232_R1
