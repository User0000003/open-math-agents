import OMAStatements.S_mo_159844

-- Reduction mo-159844.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_159844_R1

open OMA.S_mo_159844

def H1 : Prop := (∀ {ι : Type} [Fintype ι] (A : Mat (Option ι)) (μ r : ℝ),
      sym A → coercive A μ → r ≤ μ → (protectedAt A none r ↔ test A r))

def H2 : Prop := (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (A B : Mat ι) (K : ℝ), 0<K →
      B*A=1 → A.mulVec 1=1 → rows B K → ∀ i, protectedAt A i (1/(2*K)))

def H3 : Prop := (∀ n : ℕ, 1 ≤ n → ∀ r : ℝ, (∀ i : Option (Fin n), protectedAt 1 i r) ↔ r ≤ radius n)

def H4 : Prop := (∀ c : ℝ, 1/2 < c → ∃ n : ℕ, 1 ≤ n ∧ radius n < c)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_159844.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_159844_R1
