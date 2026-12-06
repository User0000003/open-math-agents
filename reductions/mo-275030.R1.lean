import OMAStatements.S_mo_275030

-- Reduction mo-275030.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_275030_R1

open OMA.S_mo_275030

def H1 : Prop := (∀ (P : Type) [PartialOrder P], Nonempty (P ↪o (P → ℝ)))

def H2 : Prop := (∀ (P : Type) [PartialOrder P] [Countable P], ∃ f : P → ℝ, Injective f ∧ Monotone f)

def H3 : Prop := (∃ (P : Type) (order : PartialOrder P), letI := order
      Countable P ∧ FinitePrincipalNeighborhoods P ∧
        ∀ d : ℕ, IsEmpty (P ↪o (Fin d → ℝ)))

def H4 : Prop := (∃ (P : Type) (order : PartialOrder P), letI := order
      FinitePrincipalNeighborhoods P ∧
        ∀ d : ℕ, ¬ ∃ f : P → Fin d → ℝ, Injective f ∧ Monotone f)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_275030.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_275030_R1
