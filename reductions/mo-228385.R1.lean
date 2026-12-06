import OMAStatements.S_mo_228385

-- Reduction mo-228385.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_228385_R1

open OMA.S_mo_228385

def H1 : Prop := ∀ (m n : ℕ) (p : Fin m → ℝ) (P : Fin m → Fin m → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x=1)
    (hP : ∀ x y, 0 ≤ P x y) (hP1 : ∀ x, ∑ y, P x y=1) (j t : Fin n), (∀ w : Fin n → Fin m, 0 ≤ weight P n p w)

def H2 : Prop := ∀ (m n : ℕ) (p : Fin m → ℝ) (P : Fin m → Fin m → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x=1)
    (hP : ∀ x y, 0 ≤ P x y) (hP1 : ∀ x, ∑ y, P x y=1) (j t : Fin n), (∑ w : Fin n → Fin m, weight P n p w)=1

def H3 : Prop := ∀ (m n : ℕ) (p : Fin m → ℝ) (P : Fin m → Fin m → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x=1)
    (hP : ∀ x y, 0 ≤ P x y) (hP1 : ∀ x, ∑ y, P x y=1) (j t : Fin n), (∀ i : Fin m, pathProb p P (fun w => kth w j=i) =
      rankMass p P (fun _ _ => true) j i)

def H4 : Prop := ∀ (m n : ℕ) (p : Fin m → ℝ) (P : Fin m → Fin m → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x=1)
    (hP : ∀ x y, 0 ≤ P x y) (hP1 : ∀ x, ∑ y, P x y=1) (j t : Fin n), (pathProb p P (fun w => w t=kth w j) =
      ∑ i : Fin m, rankMass p P (atState t i) j i)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_228385.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_228385_R1
