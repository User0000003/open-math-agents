import OMAStatements.S_mo_126508

-- Reduction mo-126508.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_126508_R1

open OMA.S_mo_126508

def H1 : Prop := ∀ (n : ℕ), 0 < n →
  ∀ (R : Fin n → Fin n → Fin n → Fin n → ℝ),
  (∀ a b c d, R a b c d = -R b a c d) →
  (∀ a b c d, R a b c d = -R a b d c) →
  (∀ a b c d, R a b c d = R c d a b) →
  (∀ a b c d, R a b c d + R b c a d + R c a b d = 0) →
  ((∀ i j, Ric R i j = 0) ↔ (∀ v, Matrix.trace (Jac R v) = 0))

def H2 : Prop := ∀ (n : ℕ), (∀ v, Matrix.trace (Jac R v) = ∑ i, ∑ j, v i * v j * Ric R i j)

def H3 : Prop := ∀ (n : ℕ), (∀ i, Ric R i i = ∑ a, R a i a i)

def H4 : Prop := ∀ (n : ℕ), (∑ i, Ric R i i) = 2 * ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), R i j i j

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_126508.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_126508_R1
