import OMAStatements.S_mo_325850

-- Reduction mo-325850.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_325850_R1

open OMA.S_mo_325850

def H1 : Prop := -- Part 1: Fenchel–Moreau envelope identity on any real Hilbert space
    (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        (g : H → EReal),
        (∃ (a : H) (b : ℝ), ∀ x : H, ((@inner ℝ H _ a x + b : ℝ) : EReal) ≤ g x) →
        IsConvexEReal (lscConvEnv g) ∧
        LowerSemicontinuous (lscConvEnv g) ∧
        (∀ x : H, lscConvEnv g x ≤ g x) ∧
        (∀ x : H, fenchelConj (fenchelConj g) x = lscConvEnv g x) ∧
        (∀ x : H, fenchelBiconj g x = lscConvEnv g x))

def H2 : Prop := -- Part 2: Finite-valued functions on ℝⁿ with an affine minorant satisfy g** = convEnv g
    (∀ (n : ℕ) (g : EuclideanSpace ℝ (Fin n) → ℝ),
        (∃ (a : EuclideanSpace ℝ (Fin n)) (b : ℝ), ∀ x, @inner ℝ _ _ a x + b ≤ g x) →
        (∀ x, convEnv (fun z => (g z : EReal)) x ≠ ⊥ ∧
              convEnv (fun z => (g z : EReal)) x ≠ ⊤) ∧
        Continuous (fun x => (convEnv (fun z => (g z : EReal)) x).toReal) ∧
        (∀ x, fenchelConj (fenchelConj (fun z => (g z : EReal))) x =
              convEnv (fun z => (g z : EReal)) x))

def H3 : Prop := -- Part 3: 1D extended-real counterexample where convEnv g₁ is not lower semicontinuous
    (convEnv g₁ = g₁ ∧
      ¬ LowerSemicontinuous (convEnv g₁) ∧
      lscConvEnv g₁ 0 = 0 ∧ convEnv g₁ 0 = 1 ∧ lscConvEnv g₁ 0 < convEnv g₁ 0)

def H4 : Prop := -- Part 4: 2D lower semicontinuous counterexample whose convex envelope is not l.s.c.
    (LowerSemicontinuous g₂ ∧
      (∀ y : ℝ, 0 < y → convEnv g₂ (WithLp.toLp 2 ![0, y]) = 0) ∧
      convEnv g₂ 0 = 1 ∧
      ¬ LowerSemicontinuous (convEnv g₂) ∧
      lscConvEnv g₂ 0 = 0 ∧ lscConvEnv g₂ 0 < convEnv g₂ 0)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_325850.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_325850_R1
