import OMAStatements.S_mo_266781

-- Reduction mo-266781.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_266781_R1

open OMA.S_mo_266781

def H1 : Prop := ∀ n : ℕ, alternating n (fun _ => 1) = (-1 : ℂ) ^ n

def H2 : Prop := ∀ n : ℕ, (2 : ℝ) ^ n ≤ weightSum n

def H3 : Prop := ∀ n : ℕ, ∀ δ : ℝ, 0 ≤ δ →
        (∀ g h : ℕ → ℂ, (∀ k ≤ n, ‖g k - h k‖ ≤ δ) →
          ‖alternating n g - alternating n h‖ ≤ δ * weightSum n)

def H4 : Prop := ∀ n : ℕ, (∃ g : ℕ → ℂ, (∀ k ≤ n, ‖g k - 1‖ ≤ δ) ∧
          ‖alternating n g - alternating n (fun _ => 1)‖ = δ * weightSum n)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_266781.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_266781_R1
