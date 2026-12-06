import OMAStatements.S_mo_249414

-- Reduction mo-249414.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_249414_R1

open OMA.S_mo_249414

def H1 : Prop := (∀ (n : ℕ) (S : Set (Fin n → ℝ)), IsSemialgebraic S → IsSemialgebraic (posCone S))

def H2 : Prop := (∀ (N n k : ℕ) (p : Fin k → MvPolynomial (Fin N ⊕ Fin n) ℤ) (W : Set (Fin k → SignType)),
      ∃ (k' : ℕ) (q : Fin k' → MvPolynomial (Fin N ⊕ Fin n) ℤ) (W' : Set (Fin k' → SignType)),
        ∀ a : Fin N → ℝ,
          posCone {x : Fin n → ℝ |
              (fun i => SignType.sign (MvPolynomial.aeval (Sum.elim a x) (p i))) ∈ W} =
            {x : Fin n → ℝ |
              (fun i => SignType.sign (MvPolynomial.aeval (Sum.elim a x) (q i))) ∈ W'})

def H3 : Prop := (∀ (n k : ℕ) (A : Fin (n + 1) → Matrix (Fin k) (Fin k) ℝ), (∀ i, (A i).IsSymm) →
      IsSemialgebraic (posCone {x : Fin n → ℝ | (A 0 + ∑ i : Fin n, x i • A i.succ).PosSemidef}))

def H4 : Prop := (∀ (n m : ℕ) (f : Fin m → MvPolynomial (Fin n) ℝ),
      IsSemialgebraic (posCone (convexHull ℝ {x : Fin n → ℝ | ∀ j, MvPolynomial.eval x (f j) = 0})))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_249414.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_249414_R1
