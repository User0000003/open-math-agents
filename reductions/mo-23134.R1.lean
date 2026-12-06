import OMAStatements.S_mo_23134

-- Reduction mo-23134.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_23134_R1

open OMA.S_mo_23134

def H1 : Prop := ∀ n : ℕ, 1 ≤ n →
      (GenContFract.of (Real.sqrt ((n : ℝ) ^ 2 + 1))).h = n

def H2 : Prop := ∀ n : ℕ, ∀ k : ℕ, (GenContFract.of (Real.sqrt ((n : ℝ) ^ 2 + 1))).s.get? k =
        some ⟨1, 2 * (n : ℝ)⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_23134.main := by
  intro h1 h2
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2⟩

end OMA.R_mo_23134_R1
