import OMAStatements.S_mo_271853

-- Reduction mo-271853.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_271853_R1

open OMA.S_mo_271853

def H1 : Prop := (∀ m n, ∀ (X Y : Mat m n) (z : ℂ) (t : ℝ), 0≤t →
      (‖X-z•Y‖ ≤ t ↔ (fromBlocks ((t:ℂ) • (1:Mat m m)) (X-z•Y)
        ((X-z•Y)ᴴ) ((t:ℂ) • (1:Mat n n))).PosSemidef))

def H2 : Prop := (∀ m n, 1 ≤ m → 1 ≤ n → ∀ (X Y : Mat m n) (z : ℂ),
      ‖X-coef X Y • Y‖ ≤ ((1+Real.sqrt (min m n))/2)*‖X-z•Y‖)

def H3 : Prop := (∀ n, 2≤n → ∃ Y : Mat n n,
      (∀ z : ℂ, 1≤‖1-z•Y‖) ∧ ‖(1:Mat n n)-coef 1 Y • Y‖=(1+Real.sqrt n)/2)

def H4 : Prop := (∀ n (Y : Mat n n) (hY : Y.IsHermitian) (lo hi : ℝ), 0<lo →
      (∀ i, lo≤hY.eigenvalues i ∧ hY.eigenvalues i≤hi) →
      (∃ i, hY.eigenvalues i=lo) → (∃ j, hY.eigenvalues j=hi) →
      ‖(1:Mat n n)-((2/(lo+hi):ℝ):ℂ) • Y‖=(hi-lo)/(hi+lo) ∧
        ∀ z : ℂ, (hi-lo)/(hi+lo)≤‖(1:Mat n n)-z•Y‖)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_271853.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_271853_R1
