import OMAStatements.S_mo_304145

-- Reduction mo-304145.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_304145_R1

open OMA.S_mo_304145

def H1 : Prop := ∀ s : ℝ, 0 < s → s < 1 →
    ¬ MeasureTheory.MemLp (fun _ : ℝ => (1 : ℝ)) 2 MeasureTheory.volume

def H2 : Prop := ∀ s : ℝ, ¬ MeasureTheory.MemLp (fun _ : ℝ => (2 : ℝ)) 2 MeasureTheory.volume

def H3 : Prop := ∀ s : ℝ, MeasureTheory.Integrable (fun x => fracConst 1 s x * 2)

def H4 : Prop := ∀ s : ℝ, MeasureTheory.Integrable (fun x => fracConst 2 s x * 1) ∧ (∫ x : ℝ, fracConst 1 s x * 2) = ∫ x : ℝ, fracConst 2 s x * 1

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_304145.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_304145_R1
