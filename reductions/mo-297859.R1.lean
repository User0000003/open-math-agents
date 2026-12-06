import OMAStatements.S_mo_297859

-- Reduction mo-297859.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_297859_R1

open OMA.S_mo_297859

def H1 : Prop := (∀ {n b k : ℕ} (c : Counts n), fits c b k ↔ (∑ a,c a) ≤ b*k ∧ ∀ a,c a ≤ b)

def H2 : Prop := (∀ {n t k : ℕ} (c : Counts n), 0 < k → (completeFull c t k ↔ t*k ≤ ∑ a,min (c a) t))

def H3 : Prop := (∀ {n k : ℕ} (c : Counts n), 0 < k →
      minimumGroups c k = smallFormula c k ∧ maximumFull c k = fullFormula c k)

def H4 : Prop := (∀ m n k : ℕ, 0 < n → 0 < k →
      expectation m n (fun c => minimumGroups c k) = occupancyAverage m n (fun c => smallFormula c k) ∧
      expectation m n (fun c => maximumFull c k) = occupancyAverage m n (fun c => fullFormula c k))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_297859.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_297859_R1
