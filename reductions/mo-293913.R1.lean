import OMAStatements.S_mo_293913

-- Reduction mo-293913.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_293913_R1

open OMA.S_mo_293913

def H1 : Prop := (∀ (ε : ℝ) (p q : Law 1), (p,q) ∈ feasible 1 ε → ε = 1 ∧ jointEntropy (p,q) = 0)

def H2 : Prop := (∀ n : ℕ, 2 ≤ n → ∃ S : Finset (Fin n), S.card = n / 2 ∧
      (uniformOn S, uniformOn Sᶜ) ∈ feasible n 0 ∧
      jointEntropy (uniformOn S, uniformOn Sᶜ) =
        log (((n / 2 : ℕ) : ℝ) * ((n - n / 2 : ℕ) : ℝ)) ∧
      IsMaxOn jointEntropy (feasible n 0) (uniformOn S, uniformOn Sᶜ))

def H3 : Prop := (∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε → ε < (n : ℝ)⁻¹ →
      ∃ v, IsGreatest (stationaryCandidates n ε) v ∧
        ∃ pq ∈ feasible n ε, jointEntropy pq = v ∧ IsMaxOn jointEntropy (feasible n ε) pq)

def H4 : Prop := (∀ n : ℕ, 2 ≤ n → (uniform n, uniform n) ∈ feasible n ((n : ℝ)⁻¹) ∧
      jointEntropy (uniform n, uniform n) = 2 * log (n : ℝ) ∧
      IsMaxOn jointEntropy (feasible n ((n : ℝ)⁻¹)) (uniform n, uniform n)) ∧ (∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, (n : ℝ)⁻¹ < ε → ε < 1 → ∀ i : Fin n,
      (heavyLaw i ε, heavyLaw i ε) ∈ feasible n ε ∧
      IsMaxOn jointEntropy (feasible n ε) (heavyLaw i ε, heavyLaw i ε)) ∧ (∀ n : ℕ, 2 ≤ n → ∀ i : Fin n, (atom i, atom i) ∈ feasible n 1 ∧
      jointEntropy (atom i, atom i) = 0 ∧ IsMaxOn jointEntropy (feasible n 1) (atom i, atom i))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_293913.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_293913_R1
