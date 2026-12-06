import OMAStatements.S_mo_294546

-- Reduction mo-294546.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_294546_R1

open OMA.S_mo_294546

def H1 : Prop := -- 1. Classical circle baseline: derivative multiplier, Parseval, and exact Sobolev equivalence
    ((∀ (S : Finset ℤ) (c : ℤ → ℂ) (k : ℕ) (n : ℤ),
        (∫ θ in (0 : ℝ)..1,
            iteratedDeriv k (trigPoly S c) θ * Complex.exp (-(2 * Real.pi * Complex.I * n * θ))) =
          (2 * Real.pi * Complex.I * n) ^ k * (if n ∈ S then c n else 0)) ∧
      (∀ (S : Finset ℤ) (c : ℤ → ℂ) (k : ℕ),
        (∫ θ in (0 : ℝ)..1, ‖iteratedDeriv k (trigPoly S c) θ‖ ^ 2) =
          ∑ n ∈ S, (2 * Real.pi * n) ^ (2 * k) * ‖c n‖ ^ 2) ∧
      (∀ (m : ℕ) (S : Finset ℤ) (c : ℤ → ℂ),
        circleSobolevNormSq m S c ≤ ∑ n ∈ S, (1 + (2 * Real.pi * n) ^ 2) ^ m * ‖c n‖ ^ 2 ∧
        ∑ n ∈ S, (1 + (2 * Real.pi * n) ^ 2) ^ m * ‖c n‖ ^ 2 ≤
          (2 : ℝ) ^ m * circleSobolevNormSq m S c ∧
        ∑ n ∈ S, (1 + (n : ℝ) ^ 2) ^ m * ‖c n‖ ^ 2 ≤
          (2 : ℝ) ^ m * circleSobolevNormSq m S c ∧
        circleSobolevNormSq m S c ≤
          (2 * Real.pi) ^ (2 * m) * ∑ n ∈ S, (1 + (n : ℝ) ^ 2) ^ m * ‖c n‖ ^ 2))

def H2 : Prop := -- 2. Non-abelian finite-group Schur multiplier theorem & explicit S₃ Peter–Weyl Sobolev isomorphism
    ((∀ (G : Type) [Group G] [Fintype G] (d : ℕ)
        (k : G → ℂ) (ρ : G →* Matrix (Fin d) (Fin d) ℂ),
        IsCentralKernel k → IsHermitianKernel k → IsUnitaryRep ρ → IsSchurIrrep ρ →
        ∃ lam : ℝ,
          groupFourier ρ k = (lam : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) ∧
          ∀ (f : G → ℂ) (m : ℕ),
            groupFourier ρ ((fun u => u + haarConv k u)^[m] f) =
              (((1 + lam) ^ m : ℝ) : ℂ) • groupFourier ρ f) ∧
      (∃ (ρ₀ : Equiv.Perm (Fin 3) →* Matrix (Fin 1) (Fin 1) ℂ)
         (ρ₁ : Equiv.Perm (Fin 3) →* Matrix (Fin 1) (Fin 1) ℂ)
         (ρ₂ : Equiv.Perm (Fin 3) →* Matrix (Fin 2) (Fin 2) ℂ),
        IsUnitaryRep ρ₀ ∧ IsSchurIrrep ρ₀ ∧
        IsUnitaryRep ρ₁ ∧ IsSchurIrrep ρ₁ ∧
        IsUnitaryRep ρ₂ ∧ IsSchurIrrep ρ₂ ∧
        (∀ (f : Equiv.Perm (Fin 3) → ℂ) (g : Equiv.Perm (Fin 3)),
          f g = (groupFourier ρ₀ f * (ρ₀ g)ᴴ).trace +
                (groupFourier ρ₁ f * (ρ₁ g)ᴴ).trace +
                2 * (groupFourier ρ₂ f * (ρ₂ g)ᴴ).trace) ∧
        (∀ f : Equiv.Perm (Fin 3) → ℂ,
          (1 / 6 : ℝ) * ∑ g : Equiv.Perm (Fin 3), ‖f g‖ ^ 2 =
            hsNormSq (groupFourier ρ₀ f) +
            hsNormSq (groupFourier ρ₁ f) +
            2 * hsNormSq (groupFourier ρ₂ f)) ∧
        (∀ (m : ℕ) (f : Equiv.Perm (Fin 3) → ℂ),
          (1 / 6 : ℝ) * ∑ g : Equiv.Perm (Fin 3), ‖((fun u => u + s3Laplacian u)^[m] f) g‖ ^ 2 =
            (1 + 0 : ℝ) ^ (2 * m) * hsNormSq (groupFourier ρ₀ f) +
            (1 + 6 : ℝ) ^ (2 * m) * hsNormSq (groupFourier ρ₁ f) +
            2 * (1 + 3 : ℝ) ^ (2 * m) * hsNormSq (groupFourier ρ₂ f))))

def H3 : Prop := -- 3. Exact su(2) Hermitian generators, commutation relations, and Casimir eigenvalue n(n+2)/4
    (∀ n : ℕ,
      (su2Jx n)ᴴ = su2Jx n ∧ (su2Jy n)ᴴ = su2Jy n ∧ (su2Jz n)ᴴ = su2Jz n ∧
      su2Jx n * su2Jy n - su2Jy n * su2Jx n = Complex.I • su2Jz n ∧
      su2Jy n * su2Jz n - su2Jz n * su2Jy n = Complex.I • su2Jx n ∧
      su2Jz n * su2Jx n - su2Jx n * su2Jz n = Complex.I • su2Jy n ∧
      su2Casimir n = (su2CasimirEig n : ℂ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))

def H4 : Prop := -- 4. SU(2) Peter–Weyl Casimir Sobolev embedding and sharp threshold s > 3/2 = dim(SU(2))/2
    ((∀ s : ℝ, Summable (su2EmbedWeight s) ↔ (3 : ℝ) / 2 < s) ∧
      (∀ (s : ℝ), (3 : ℝ) / 2 < s →
        ∀ c : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
          Summable (su2SobolevTerm s c) →
          Summable (su2WienerTerm c) ∧
          (∑' n, su2WienerTerm c n) ^ 2 ≤
            (∑' n, su2EmbedWeight s n) * (∑' n, su2SobolevTerm s c n) ∧
          ∀ U : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
            (∀ n, (U n)ᴴ * U n = 1) →
            Summable (fun n : ℕ => ((n : ℂ) + 1) * (c n * U n).trace) ∧
            ‖∑' n : ℕ, ((n : ℂ) + 1) * (c n * U n).trace‖ ≤
              Real.sqrt (∑' n, su2EmbedWeight s n) *
                Real.sqrt (∑' n, su2SobolevTerm s c n)) ∧
      (∀ s : ℝ, s ≤ (3 : ℝ) / 2 →
        ∃ c : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
          Summable (su2SobolevTerm s c) ∧ ¬ Summable (su2WienerTerm c)))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_294546.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_294546_R1
