import OMAStatements.S_mo_173718

-- Reduction mo-173718.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_173718_R1

open OMA.S_mo_173718

def H1 : Prop := ∀ (K : Type*) [Field K] [CharP K 2] [IsAlgClosed K], (∀ (m : ℕ) (a b : Fin m → K), (∑ i, a i) = 0 → (∑ i, b i) = 0 →
      second (a+b) - second a - second b = dot a b)

def H2 : Prop := ∀ (K : Type*) [Field K] [CharP K 2] [IsAlgClosed K], (∀ (m : ℕ) (a : Fin m → K) (t : K), second (t • a) = t^2 * second a)

def H3 : Prop := ∀ (K : Type*) [Field K] [CharP K 2] [IsAlgClosed K], (∀ (m : ℕ) (a : Fin (m+1) → K), (∑ i, a i) = 0 →
      ((∀ b : Fin (m+1) → K, (∑ i, b i) = 0 → dot a b = 0) ↔
        ∃ c : K, ∀ i, a i = c))

def H4 : Prop := ∀ (K : Type*) [Field K] [CharP K 2] [IsAlgClosed K], (∀ (m : ℕ) (p a : Fin (m+1) → K), Function.Injective p →
      (∀ i, simpleResidue p a i = a i) ∧
      ((numerator p a).degree < (m : WithBot ℕ) ↔ (∑ i, a i) = 0)) ∧ (∀ P : K[X], P.Monic → P.nextCoeff = 0 →
      ∃ a : Multiset K, a.card = P.natDegree ∧ a.sum = 0 ∧
        P = (a.map (fun x => X - C x)).prod)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_173718.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_173718_R1
