import OMAStatements.S_mo_198378

-- Reduction mo-198378.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_198378_R1

open OMA.S_mo_198378

def H1 : Prop := (∀ (m n t : ℕ) (P : Fin n → Finset (Fin m)) (ε K : ℝ), 0<ε → 0<K →
      (∀ j, K ≤ ((P j).card:ℝ)) →
      ∃ S : Finset (Fin n → ℝ), cube S ∧ S.card ≤ (2*n+1)^t ∧
        ∀ r p, source r p → missed p P S ε ≤ (2:ℝ)^r *
          (((2*n+1:ℕ):ℝ)*Real.exp (-2*ε^2*K))^(t+1))

def H2 : Prop := (∀ (m n s : ℕ) (P : Fin n → Finset (Fin m)), 0<s → 20000 ≤ Real.log n →
      (∀ j, (Real.log n)^2 ≤ ((P j).card:ℝ)) →
      ∃ S : Finset (Fin n → ℝ), cube S ∧ S.card ≤ s ∧
        ∀ r p, source r p → missed p P S (1/100) ≤ (2:ℝ)^r/s)

def H3 : Prop := (∀ (m n r : ℕ) (P : Fin n → Finset (Fin m)), 20000 ≤ Real.log n →
      (∀ j, (Real.log n)^2 ≤ ((P j).card:ℝ)) →
      ∃ S : Finset (Fin n → ℝ), cube S ∧ S.card ≤ 100*2^r ∧
        ∀ p, source r p → missed p P S (1/100) ≤ 1/100)

def H4 : Prop := (∃ C : ℕ, ∀ (m n r : ℕ) (P : Fin n → Finset (Fin m)),
      (∀ j, (Real.log n)^2 ≤ ((P j).card:ℝ)) →
      ∃ S : Finset (Fin n → ℝ), cube S ∧ S.card ≤ C*2^r ∧
        ∀ p, source r p → missed p P S (1/100) ≤ 1/100)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_198378.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_198378_R1
