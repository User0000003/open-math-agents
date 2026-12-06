import OMAStatements.S_mo_277981

-- Reduction mo-277981.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_277981_R1

open OMA.S_mo_277981

def H1 : Prop := (∀ n, IsLeast {k | ∃ rows : Fin k → Pool n, Works rows} (testNumber n false))

def H2 : Prop := (∀ n, IsLeast {k | ∃ rows : Fin k → Pool n, Identifies true rows} (testNumber n true))

def H3 : Prop := (∀ n ≤ 7, IsLeast {k | ∃ rows : Fin k → Pool n, Works rows} (n - 1))

def H4 : Prop := IsLeast {k | ∃ rows : Fin k → Pool 8, Works rows} 6 ∧ IsLeast {k | ∃ rows : Fin k → Pool 9, Works rows} 7 ∧ (∀ k, ∀ rows : Fin k → Pool 1000, Works rows → 17 ≤ k) ∧ BoundedWeightCount ∧ ProjectiveAnswer ∧ ProjectiveThousand ∧ (∀ n, 2 ≤ n → ∀ k, ∀ r : Fin k → Pool n,
      ∃ p a : Fin n, p ≠ a ∧
        ∀ i, symmetricPositive (r i) p a ↔ symmetricPositive (r i) a p)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_277981.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_277981_R1
