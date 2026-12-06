import OMAStatements.S_mo_253576

-- Reduction mo-253576.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_253576_R1

open OMA.S_mo_253576

def H1 : Prop := (∀ n a : ℕ, 1 ≤ a → N n 1 a = a * (a ^ n - (a - 1) ^ n))

def H2 : Prop := (∀ n a : ℕ, 1 ≤ n → 1 ≤ a → N n n a = a ^ n)

def H3 : Prop := (∀ n k a : ℕ, 1 ≤ k → k ≤ n → 1 ≤ a →
      N n k a ≤ a ^ n * min (a ^ k) (n - k + 1))

def H4 : Prop := (∀ n k a : ℕ, 1 ≤ k → k ≤ n → 1 ≤ a →
      a ^ (n + k) - a ^ (k + n % k) * (a ^ k - 1) ^ (n / k) ≤ N n k a) ∧ (∀ k a : ℕ, 1 ≤ k → 1 ≤ a →
      Tendsto (fun n : ℕ => (N n k a : ℝ) / (a : ℝ) ^ n) atTop (nhds ((a : ℝ) ^ k)))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_253576.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_253576_R1
