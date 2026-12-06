import OMAStatements.S_mo_292489

-- Reduction mo-292489.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_292489_R1

open OMA.S_mo_292489

def H1 : Prop := (∀ C : ℝ → ℝ, (∀ x, ∃ K : Set ℝ, IsCompact K ∧ ∀ t : ℝ, t * deriv C x ∈ K) ↔ ∀ x, deriv C x = 0)

def H2 : Prop := (∀ (T : ℝ) (H : ℝ → ℝ), 0 < T → Function.Periodic H T → ContDiff ℝ 1 H → (∀ x, H x ≠ 0) →
      (∫ x in 0..T, coeff (fun y => H y ^ 2 / 2) (fun y => -H y) x) = 0)

def H3 : Prop := (∃ f C : ℝ → ℝ, Function.Periodic f (2 * π) ∧ Function.Periodic C (2 * π) ∧ ContDiff ℝ ⊤ f ∧ ContDiff ℝ ⊤ C ∧ (∀ x, C x ≠ 0) ∧
      (∫ x in 0..2 * π, coeff f C x) ≠ 0)

def H4 : Prop := (∀ f : ℝ → ℝ, ∀ c : ℝ, Function.Periodic f (2 * π) → ContDiff ℝ 1 f → c ≠ 0 →
      (∫ x in 0..2 * π, coeff f (fun _ => c) x) = 0)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_292489.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_292489_R1
