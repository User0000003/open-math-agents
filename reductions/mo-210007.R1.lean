import OMAStatements.S_mo_210007

-- Reduction mo-210007.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_210007_R1

open OMA.S_mo_210007

def H1 : Prop := ∀ (r : Rates), Positive r →
    (∀ p, AntiStationary.Stationary r.lam r.mu r.a r.v p ↔
      r.lam < r.mu+r.a ∧ p=AntiStationary.law r.lam r.mu r.a r.v)

def H2 : Prop := ∀ (r : Rates), (∀ p, AntiStationary.Stationary r.lam r.mu r.a r.v p →
      AntiFlux.removed r.lam r.a p + AntiFlux.completed r.mu p = r.lam ∧
      AntiFlux.removed r.lam r.a p / (AntiFlux.removed r.lam r.a p + AntiFlux.completed r.mu p)
        = AntiFlux.deletionFraction r.lam r.mu r.a r.v)

def H3 : Prop := ∀ (r : Rates), (∀ s : ℕ, ∀ᵐ ω ∂streamLaw r,
      Tendsto (fun n : ℕ => deletions n s (firstEvents n ω) / removals n s (firstEvents n ω))
        atTop (𝓝 (if r.mu+r.a < r.lam then r.a/(r.mu+r.a)
          else AntiFlux.deletionFraction r.lam r.mu r.a r.v)))

def H4 : Prop := ∀ (r : Rates), (r.lam ≤ r.mu+r.a → ∀ N s : ℕ,
      expectation r N (fun w => (deletions N s w -
        AntiFlux.deletionFraction r.lam r.mu r.a r.v * removals N s w)^2) ≤ 21*N+6*(s:ℝ)^2 ∧
      expectation r N (fun w => (removals N s w -
        (N:ℝ)*(r.lam/AntiDynamics.scale r.lam r.mu r.a r.v))^2) ≤ 21*N+6*(s:ℝ)^2)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_210007.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_210007_R1
