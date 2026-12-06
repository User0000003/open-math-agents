import OMAStatements.S_mo_202089

-- Reduction mo-202089.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_202089_R1

open OMA.S_mo_202089

def H1 : Prop := -- (1) Exact threshold for s = 1: z(m, n; 1, t) = m * (t - 1) + 1
    (∀ m n t : ℕ, 1 ≤ t → t ≤ n →
      (∀ E : Finset (Fin m × Fin n), m * (t - 1) < E.card → HasSubboard E 1 t) ∧
      (∃ E : Finset (Fin m × Fin n), E.card = m * (t - 1) ∧ ¬ HasSubboard E 1 t))

def H2 : Prop := -- (2) General Kővári–Sós–Turán upper bound (double-counting, explicit real-power, and symmetric)
    (∀ m n s t : ℕ, 1 ≤ s → 1 ≤ t →
      ∀ E : Finset (Fin m × Fin n), ¬ HasSubboard E s t →
        (∑ c : Fin n, Nat.choose ((E.filter (fun p => p.2 = c)).card) s ≤
          (t - 1) * Nat.choose m s) ∧
        ((E.card : ℝ) ≤
          ((t : ℝ) - 1) ^ (1 / (s : ℝ)) * (m : ℝ) * (n : ℝ) ^ (1 - 1 / (s : ℝ)) +
            ((s : ℝ) - 1) * (n : ℝ)) ∧
        ((E.card : ℝ) ≤
          ((s : ℝ) - 1) ^ (1 / (t : ℝ)) * (n : ℝ) * (m : ℝ) ^ (1 - 1 / (t : ℝ)) +
            ((t : ℝ) - 1) * (m : ℝ)))

def H3 : Prop := -- (3) Sharper Reiman bound for s = t = 2
    (∀ m n : ℕ, 0 < n →
      ∀ E : Finset (Fin m × Fin n), ¬ HasSubboard E 2 2 →
        (E.card : ℝ) ≤
          ((n : ℝ) / 2) * (1 + Real.sqrt (1 + 4 * (m : ℝ) * ((m : ℝ) - 1) / (n : ℝ))))

def H4 : Prop := -- (4) Exact Fano-plane sharpness: z(7, 7; 2, 2) = 22
    ((∀ E : Finset (Fin 7 × Fin 7), 22 ≤ E.card → HasSubboard E 2 2) ∧
      (∃ E : Finset (Fin 7 × Fin 7), E.card = 21 ∧ ¬ HasSubboard E 2 2))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_202089.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_202089_R1
