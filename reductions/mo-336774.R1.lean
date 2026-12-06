import OMAStatements.S_mo_336774

-- Reduction mo-336774.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_336774_R1

open OMA.S_mo_336774

def H1 : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (U : Set E), IsOpen U → (0 : E) ∈ U → Convex ℝ U → Bornology.IsBounded U →
      Continuous (gauge U)

def H2 : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (U : Set E), (∀ x : E, 0 ≤ gauge U x ∧ (gauge U x = 0 ↔ x = 0))

def H3 : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (U : Set E), (∀ (r : ℝ) (x : E), 0 ≤ r → gauge U (r • x) = r * gauge U x)

def H4 : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (U : Set E), (∀ x y : E, gauge U (x + y) ≤ gauge U x + gauge U y) ∧ {x : E | gauge U x < 1} = U

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_336774.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_336774_R1
