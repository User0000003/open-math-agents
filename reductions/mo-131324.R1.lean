import OMAStatements.S_mo_131324

-- Reduction mo-131324.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_131324_R1

open OMA.S_mo_131324

def H1 : Prop := (∀ (m N : ℕ), 0 < m → ∀ (S : Finset (Fin m)),
      ((Finset.univ.filter (fun X : Fin N → Fin m => ∀ b ∈ S, ∃ i, X i = b)).card : ℝ) /
          (m : ℝ) ^ N =
        ∑ j ∈ Finset.range (S.card + 1),
          (-1 : ℝ) ^ j * (S.card.choose j : ℝ) * (1 - (j : ℝ) / m) ^ N)

def H2 : Prop := (∀ (m N : ℕ), 0 < m → ∀ (S : Finset (Fin m)),
      ((Finset.univ.filter (fun X : Fin N → Fin m => ∀ b ∈ S, ∃ i, X i = b)).card : ℝ) /
          (m : ℝ) ^ N ≤
        (1 - (1 - 1 / (m : ℝ)) ^ N) ^ S.card)

def H3 : Prop := (∀ (m N k : ℕ), 0 < m →
      ((Finset.univ.filter
          (fun p : (Fin N → Fin m) × (Fin k → Fin m) => ∀ j, ∃ i, p.1 i = p.2 j)).card : ℝ) /
          (m : ℝ) ^ (N + k) =
        ∑ r ∈ Finset.range (m + 1),
          (m.choose r : ℝ) *
            (∑ j ∈ Finset.range (r + 1),
              (-1 : ℝ) ^ j * (r.choose j : ℝ) * (((r : ℝ) - j) / m) ^ N) *
            ((r : ℝ) / m) ^ k)

def H4 : Prop := (∀ (c k : ℝ), 0 < c → 0 < k →
      (1 / 2 : ℝ) ^ (Real.log 2 / c) ≤ (1 - Real.exp (-c * k)) ^ k ∧
      ((1 - Real.exp (-c * k)) ^ k = (1 / 2 : ℝ) ^ (Real.log 2 / c) ↔ k = Real.log 2 / c))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_131324.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_131324_R1
