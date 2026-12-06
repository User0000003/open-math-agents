import OMAStatements.S_mo_311947

-- Reduction mo-311947.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_311947_R1

open OMA.S_mo_311947

def H1 : Prop := ∀ N : ℕ, 0 < N → (∀ i, (F N i).IsHomogeneous 2)

def H2 : Prop := ∀ N : ℕ, LinearIndependent ℤ (F N)

def H3 : Prop := ∀ N : ℕ, (Finset.univ.sup (fun i => height (F N i)) = N)

def H4 : Prop := ∀ N : ℕ, Function.Injective point ∧ ∀ k < N, point k 0 = 1 ∧ (∀ i, point k i ≠ 0 ∧ (point k i).natAbs < Nat.choose (2+2) 2 * N) ∧ ∀ i, eval (point k) (F N i) = 0

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_311947.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_311947_R1
