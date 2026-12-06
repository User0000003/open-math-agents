import OMAStatements.S_mo_163851

-- Reduction mo-163851.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_163851_R1

open OMA.S_mo_163851

def H1 : Prop := (∀ m, 2 ≤ m → ∀ z : Fin m → ℂ, Function.Injective z →
      (∀ k, b z k ≠ 0) ∧ ∑ k, (b z k)⁻¹ = 0)

def H2 : Prop := (∀ m, 2 ≤ m → Set.range (b (m := m)) ⊆ Allowed m)

def H3 : Prop := Set.range (b (m := 3)) = Allowed 3

def H4 : Prop := (¬ ∃ (z : Fin 4 → ℂ) (c : ℂ), Function.Injective z ∧
      ∀ k, (![1, -1, 1, -1] : Fin 4 → ℂ) k = c * (b z k)⁻¹) ∧ (![1, -1, 1, -1] : Fin 4 → ℂ) ∉ Set.range (b (m := 4))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_163851.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_163851_R1
