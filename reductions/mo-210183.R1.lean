import OMAStatements.S_mo_210183

-- Reduction mo-210183.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_210183_R1

open OMA.S_mo_210183

def H1 : Prop := ∀ m : ℕ, (∀ v : V, (steps v).length = 3 ∧
      ((twoSteps v).map (fun (a,w) => ((a : ZMod (m+2)),w))).Nodup)

def H2 : Prop := ∀ m : ℕ, colourable (m+2) 4

def H3 : Prop := ∀ m : ℕ, ¬ colourable (m+2) 3

def H4 : Prop := ∀ m : ℕ, ∀ (f g : V → Bool) (rest : List (V → Bool)), rest.length = m →
      cutCondition ((rest.map block).foldl join (join (block f) (block g)))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_210183.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_210183_R1
