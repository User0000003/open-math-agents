import OMAStatements.S_mo_36071

-- Reduction mo-36071.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_36071_R1

open OMA.S_mo_36071

def H1 : Prop := (∀ M n r k, test M n r k = true ↔
      ∃ ops : List (Move M), (charges ops).length ≤ k ∧ legal n (charges ops) ∧
        balanced r (run ops))

def H2 : Prop := (∀ M n, ∃ K, ∀ k ≥ K,
      IsGreatest {r | r ≤ M ∧ attainable M n r} (bestRank M n k))

def H3 : Prop := (∀ M n r, attainable M n r → ∃ t,
      (∀ k, t ≤ k → costAtMost M n r k = some t) ∧
      IsLeast {l | ∃ ss : List (Finset (Fin M)),
        ss.length = l ∧ legal n ss ∧ balanced r (law ss)} t)

def H4 : Prop := (∀ M n r p, r ≤ M → attainable M n r → p.Prime → p ∣ M.descFactorial r → p ≤ n) ∧ (∀ M n p, p.Prime → n < p → p ∣ M →
      IsGreatest {r | r ≤ M ∧ attainable M n r} 0) ∧ (∀ M (a : Fin M) (q : Histogram M) (v : ℕ),
      (∀ x : Fin M, (∑ f : Deck M, if f x = a then q f else 0) = v) →
        balanced M (advance (Finset.univ.erase a) q)) ∧ (∀ M n, 0 < M → (attainable M n 1 ↔ ∀ p, p.Prime → p ∣ M → p ≤ n)) ∧ (∀ a b n, 0 < a → 0 < b → a ≤ n → b ≤ n → test (a*b) n 1 (a+b) = true) ∧ costAtMost 4 3 4 4 = some 4

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_36071.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_36071_R1
