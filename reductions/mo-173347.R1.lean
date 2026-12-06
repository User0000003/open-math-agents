import OMAStatements.S_mo_173347

-- Reduction mo-173347.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_173347_R1

open OMA.S_mo_173347

def H1 : Prop := (∀ n : ℕ, 1 ≤ n → ∀ r : ℝ, Real.sqrt 5 ≤ r →
      (∀ X : Fin n × Fin n → ℝ × ℝ, (∀ c, X c ∈ unitSquare c.1 c.2) →
        (connGraph X r).Connected) ∧
      connProb n r = 1)

def H2 : Prop := (∀ n : ℕ, ∀ r : ℝ, r < 1 / 3 →
      ∀ X : Fin n × Fin n → ℝ × ℝ, (∀ c, X c ∈ unitSquare c.1 c.2) →
        ∀ c, ({v | (connGraph X r).Reachable c v} : Set (Fin n × Fin n)).encard ≤ 4)

def H3 : Prop := (∀ n : ℕ, 3 ≤ n → ∀ r : ℝ, r < 1 / 3 →
      (∀ X : Fin n × Fin n → ℝ × ℝ, (∀ c, X c ∈ unitSquare c.1 c.2) →
        ¬ (connGraph X r).Connected) ∧
      connProb n r = 0)

def H4 : Prop := (∀ r : ℝ, r < Real.sqrt 5 →
      (∃ p : ℝ, 0 < p ∧ p < 1 ∧ ∀ n : ℕ, connProb n r ≤ (1 - p) ^ ((n / 6) ^ 2)) ∧
      Tendsto (fun n : ℕ => connProb n r) atTop (𝓝 0))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_173347.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_173347_R1
