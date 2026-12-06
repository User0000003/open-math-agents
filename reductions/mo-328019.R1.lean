import OMAStatements.S_mo_328019

-- Reduction mo-328019.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_328019_R1

open OMA.S_mo_328019

def H1 : Prop := ∀ d : ℕ, 3 ≤ d →
      (∀ n : ℤ, Multipliable (fun k : ℕ => Real.cos (Real.pi * (n : ℝ) / (d : ℝ) ^ (k + 1))))

def H2 : Prop := ∀ d : ℕ, (∀ n : ℤ,
        |cantorFourier d n| ≤
          (Real.cos (Real.pi / (d : ℝ) ^ 2)) ^ badPosCount d n.natAbs)

def H3 : Prop := ∀ d : ℕ, (∀ ε : ℝ, 0 < ε → ε < 1 →
        ∃ K : ℕ, ∀ n ∈ largeFourierSet d ε, badPosCount d n.natAbs ≤ K)

def H4 : Prop := ∀ d : ℕ, (0 < tailCosProd d ∧
        (∀ n : ℤ, onlyExtremalDigits d n.natAbs →
          (tailCosProd d) ^ (transCount d n.natAbs + 1) ≤ |cantorFourier d n|) ∧
        (∀ r : ℕ, ∀ ε : ℝ, 0 < ε → ε < (tailCosProd d) ^ (r + 1) →
          ∀ n : ℤ, onlyExtremalDigits d n.natAbs → transCount d n.natAbs ≤ r →
            n ∈ largeFourierSet d ε) ∧
        (∀ ε : ℝ, 0 < ε → ε < tailCosProd d → (largeFourierSet d ε).Infinite)) ∧ (∀ ε : ℝ, 0 < ε → ε < 1 → hasZeroDensity (largeFourierSet d ε)) ∧ (∀ B : Set ℤ, PosLiminfOn d Bᶜ → hasZeroDensity Bᶜ) ∧ (∀ B : Set ℤ, PosLiminfOn d Bᶜ →
        ∃ B' : Set ℤ, B' ⊂ B ∧ (B \ B').Infinite ∧ PosLiminfOn d (B'ᶜ)) ∧ (∀ B : Set ℤ, Bᶜ.Infinite → PosLiminfOn d Bᶜ →
        ∃ B' : Set ℤ, B ⊂ B' ∧ B'ᶜ.Infinite ∧ PosLiminfOn d (B'ᶜ))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_328019.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_328019_R1
