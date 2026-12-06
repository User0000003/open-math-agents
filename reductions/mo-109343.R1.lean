import OMAStatements.S_mo_109343

-- Reduction mo-109343.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_109343_R1

open OMA.S_mo_109343

def H1 : Prop := (∀ (t a b : ℕ), 0 < t → 0 < a → 0 < b →
      feasible t a b ([t * a], [t * b]))

def H2 : Prop := (∀ (m : Cost) (t a b : ℕ), 0 < t → 0 < a → 0 < b →
      ∀ seed : Train, feasible t a b seed →
        (∃ g, optimal m t a b g) ∧
        ∀ g, optimal m t a b g ↔
          feasible t a b g ∧ cost m g = bestCost m t a b (cost m seed))

def H3 : Prop := (optimal .teeth 8 1 256 (quarters 4) ∧ cost .teeth (quarters 4) = 160)

def H4 : Prop := (optimal .teeth 8 1 65536 (quarters 8) ∧ cost .teeth (quarters 8) = 320) ∧ (optimal .teeth 2 1 4 ([2], [8]) ∧ optimal .metal 2 1 4 ([2, 2], [4, 4]) ∧
      ¬ ∃ g, optimal .teeth 2 1 4 g ∧ optimal .metal 2 1 4 g)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_109343.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_109343_R1
