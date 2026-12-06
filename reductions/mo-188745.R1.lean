import OMAStatements.S_mo_188745

-- Reduction mo-188745.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_188745_R1

open OMA.S_mo_188745

def H1 : Prop := (∀ a b : ℝ, ∀ m n : Multiset ℝ, ∀ w v : ℝ → ℝ,
      supported m w → supported n v →
      combine (encode a m w) (encode b n v) = encode (a*b) (m+n) (w+v))

def H2 : Prop := (∀ m n : Multiset ℝ, ∀ w v : ℝ → ℝ,
      residueData m w → residueData n v → residueData (m+n) (w+v))

def H3 : Prop := (∀ a b : ℝ, a ≠ 0 → b ≠ 0 → ∀ m n : Multiset ℝ, ∀ w v : ℝ → ℝ,
      supported m w → supported n v → encode a m w = encode b n v →
        a = b ∧ m = n ∧ w = v)

def H4 : Prop := (∀ (s : Finset ℝ) (p : ℝ[X]), p.degree < (s.card : WithBot ℕ) →
      p = numerator s.val (fun t => p.eval t / (rootProduct (s.val.erase t)).eval t)) ∧ (∀ (s : Finset ℝ) (w : ℝ → ℝ), (∀ t ∈ s, 0 < w t) →
      ∀ a ∈ s, ∀ b ∈ s, a < b → (∀ t ∈ s, t ≤ a ∨ b ≤ t) →
      ∃! c : ℝ, c ∈ Ioo a b ∧ (numerator s.val w).eval c = 0)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_188745.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_188745_R1
