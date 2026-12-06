import OMAStatements.S_mo_223639

-- Reduction mo-223639.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_223639_R1

open OMA.S_mo_223639

def H1 : Prop := ∀ (n m : ℕ) (c : ℝ) (a : Fin n → ℝ) (b : Fin m → ℝ)
    (d : Fin m → ℕ) (v : ∀ j, Fin (d j) → Fin n), (∀ j, 2 ≤ d j) →
    (quadratic c a b 0 = input c a b d v 0)

def H2 : Prop := ∀ (n m : ℕ) (c : ℝ) (a : Fin n → ℝ) (b : Fin m → ℝ)
    (d : Fin m → ℕ) (v : ∀ j, Fin (d j) → Fin n), (∀ x, squareNorm x ≤ 1 → input c a b d v x ≤ quadratic c a b x)

def H3 : Prop := ∀ (n m : ℕ) (c : ℝ) (a : Fin n → ℝ) (b : Fin m → ℝ)
    (d : Fin m → ℕ) (v : ∀ j, Fin (d j) → Fin n), (∀ x, 1 ≤ squareNorm x → 0 < quadratic c a b x)

def H4 : Prop := ∀ (n m : ℕ) (c : ℝ) (a : Fin n → ℝ) (b : Fin m → ℝ)
    (d : Fin m → ℕ) (v : ∀ j, Fin (d j) → Fin n), {x | quadratic c a b x ≤ 0} ⊆ {x | input c a b d v x ≤ 0}

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_223639.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_223639_R1
