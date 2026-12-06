import OMAStatements.S_mo_299643

-- Reduction mo-299643.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_299643_R1

open OMA.S_mo_299643

def H1 : Prop := (IsProbabilityMeasure lognormal ∧ lognormal ≪ volume ∧
      (∀ k : ℕ, Integrable (fun x : ℝ => x^k) lognormal) ∧
      (∀ n (i j : Fin n), gram lognormal n i j=Real.exp (-2*((i.val:ℝ)-j.val)^2)) ∧
      ∀ n (i : Fin n), 1/3≤eigenvalue lognormal n i)

def H2 : Prop := (∀ n : ℕ, ∃ i : Fin (n+1), eigenvalue symmetricUniform (n+1) i≤(2*(n:ℝ)+1)/4^(n-1))

def H3 : Prop := (∀ n : ℕ, ∃ i : Fin (n+1), eigenvalue (gaussianReal 0 1) (n+1) i≤((n:ℝ)+1)/2^n)

def H4 : Prop := (∀ n : ℕ, 0<n → ∀ (A : Mat n) (hA : A.PosDef), (∀ i,A i i=1) →
      (∀ k : ℕ, 0<k → ∀ i, traceBound A k≤hA.1.eigenvalues i) ∧
        ∃ k : ℕ, 0<k ∧ 0<traceBound A k)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_299643.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_299643_R1
