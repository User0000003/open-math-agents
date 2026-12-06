import OMAStatements.S_mo_315485

-- Reduction mo-315485.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_315485_R1

open OMA.S_mo_315485

def H1 : Prop := (∀ n k l, l ∈ partitions 1 k n ↔ IsPartition n k l)

def H2 : Prop := (∀ n k, (partitions 1 k n).card = count 1 k n)

def H3 : Prop := (∀ n k, cutoff k ≤ n → ∃ l, IsPartition n (k+1) l)

def H4 : Prop := (∀ k b : ℕ, ∃ M : ℕ, 0 < M ∧ ∀ n : ℕ, 0 < n → M ∣ n → b ≤ count 1 (k+2) n) ∧ (∀ k, (∀ n l, IsPartition n k l → 2^k-1 ≤ n) ∧ ∃! l, IsPartition (2^k-1) k l)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_315485.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_315485_R1
