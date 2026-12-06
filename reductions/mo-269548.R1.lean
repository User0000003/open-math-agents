import OMAStatements.S_mo_269548

-- Reduction mo-269548.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_269548_R1

open OMA.S_mo_269548

def H1 : Prop := (∀ (v k lam : ℕ), lam < k → k ≤ v →
        ∀ (B : Finset (Finset (Fin v))),
          (∀ A ∈ B, A.card = k) →
          (∀ A ∈ B, ∀ C ∈ B, A ≠ C → (A ∩ C).card = lam) →
          B.card ≤ v)

def H2 : Prop := (∀ (v k : ℕ), 2 ≤ k → k ≤ v →
        ∀ (B : Finset (Finset (Fin v))),
          (∀ A ∈ B, A.card = k) →
          (∀ A ∈ B, ∀ C ∈ B, A ≠ C → (A ∩ C).card = 1) →
          ((∃ x : Fin v, ∀ A ∈ B, x ∈ A) ∧ B.card ≤ (v - 1) / (k - 1)) ∨
            B.card ≤ k ^ 2 - k + 1)

def H3 : Prop := (∀ (v : ℕ), 1 ≤ v →
        ∃ (B : Finset (Finset (Fin v))),
          B.card = v ∧ (∀ A ∈ B, A.card = 1) ∧
          (∀ A ∈ B, ∀ C ∈ B, A ≠ C → (A ∩ C).card = 0))

def H4 : Prop := (∀ (v : ℕ), 2 ≤ v →
        ∃ (B : Finset (Finset (Fin v))),
          B.card = v ∧ (∀ A ∈ B, A.card = v - 1) ∧
          (∀ A ∈ B, ∀ C ∈ B, A ≠ C → (A ∩ C).card = v - 2))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_269548.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_269548_R1
