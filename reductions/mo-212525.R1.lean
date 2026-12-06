import OMAStatements.S_mo_212525

-- Reduction mo-212525.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_212525_R1

open OMA.S_mo_212525

def H1 : Prop := (∀ (ι : Type) [Fintype ι] (f : (ι → ℂ) → ℝ) (x z : ι → ℂ),
      IsMinOn (fun w => f x + cSq x w / 2) Set.univ z ↔ z = x)

def H2 : Prop := (¬ IsMinOn (fun w : Fin 1 → ℂ => cSq w 0 + cSq (fun _ => 1) w / 2)
      Set.univ (fun _ => 1))

def H3 : Prop := (∀ (ι : Type) [Fintype ι], ∃ R : (ι → ℂ) ≃ₗ[ℝ] (ι × Bool → ℝ),
      (∀ x, R x = realify x) ∧
      (∀ x y, rSq (R x) (R y) = cSq x y) ∧
      (∀ f : (ι → ℂ) → ℝ,
        (ConvexOn ℝ Set.univ (f ∘ R.symm) ↔ ConvexOn ℝ Set.univ f) ∧
        ∀ (S : Set (ι → ℂ)) (γ : ℝ) (x z : ι → ℂ),
          IsMinOn (fun w => γ * f w + cSq x w / 2) S z ↔
          IsMinOn (fun w => γ * f (R.symm w) + rSq (R x) w / 2) (R '' S) (R z)) ∧
      (∀ (x p q : ι → ℂ) (a : ℝ), R ((2 : ℝ) • p - x) = (2 : ℝ) • R p - R x ∧
        R (x + a • (q - p)) = R x + a • (R q - R p)))

def H4 : Prop := (∀ (N L : ℕ) (e : Fin L → Fin N → ℂ) (b : Fin L → ℂ) (δ : ℝ) X,
      (dataError e b X ≤ δ ∧ IsMinOn nuclear {W | dataError e b W ≤ δ} X) ↔
      (realError e b (realify X) ≤ δ ∧ IsMinOn (nuclear ∘ unpack)
        {Y | realError e b Y ≤ δ} (realify X)))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_212525.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_212525_R1
