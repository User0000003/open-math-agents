import OMAStatements.S_mo_106340

-- Reduction mo-106340.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_106340_R1

open OMA.S_mo_106340

def H1 : Prop := ∀ (n r : ℕ) (B : Matrix (Fin n) (Fin (r + 1)) ℚ), Function.Injective B.mulVec →
        (optimizers B).Nonempty

def H2 : Prop := ∀ (n r : ℕ) (B : Matrix (Fin n) (Fin (r + 1)) ℚ), ∀ v, v ∈ optimizers B ↔
          v ≠ 0

def H3 : Prop := ∀ (n r : ℕ) (B : Matrix (Fin n) (Fin (r + 1)) ℚ), inLattice B v

def H4 : Prop := ∀ (n r : ℕ) (B : Matrix (Fin n) (Fin (r + 1)) ℚ), ∀ w, w ≠ 0 → inLattice B w → height v ≤ height w

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_106340.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_106340_R1
