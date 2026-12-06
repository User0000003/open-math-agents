import OMAStatements.S_mo_296712

-- Reduction mo-296712.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_296712_R1

open OMA.S_mo_296712

def H1 : Prop := ∀ n : ℕ, 0<n → ∀ (A : M n) (a : Fin n → ℝ) (r : ℝ), 0<r → (∀ i, 0≤a i) →
    (directions A a r=Set.univ ↔ ∀ i, r*‖row A i‖≤a i)

def H2 : Prop := ∀ n : ℕ, (∀ m, lower A a r m ≤ area A a r ∧ area A a r ≤ upper A a r m)

def H3 : Prop := ∀ n : ℕ, Tendsto (upper A a r) atTop (𝓝 (area A a r))

def H4 : Prop := ∀ n : ℕ, Tendsto (lower A a r) atTop (𝓝 (area A a r))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_296712.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_296712_R1
