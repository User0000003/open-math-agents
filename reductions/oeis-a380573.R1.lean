import OMAStatements.S_oeis_a380573

-- Reduction oeis-a380573.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_oeis_a380573_R1

open OMA.S_oeis_a380573

def H1 : Prop := ∀ k : ℕ, 0<k →
      HasStraightTerrace (2*k-1) k

def H2 : Prop := ∀ k : ℕ, ∀ n : ℕ, 0<n → n<2*k-1 → ¬HasStraightTerrace n k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a380573.main := by
  intro h1 h2
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2⟩

end OMA.R_oeis_a380573_R1
