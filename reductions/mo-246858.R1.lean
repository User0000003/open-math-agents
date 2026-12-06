import OMAStatements.S_mo_246858

-- Reduction mo-246858.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_246858_R1

open OMA.S_mo_246858

def H1 : Prop := (∀ (I : Type) [Fintype I] [DecidableEq I] (A B : Mat I) (T : ℝ),
      integrated A B T = flow A T * (flow (generator A B) T).toBlocks₁₂ ∧
      ((integrated A B T).det=0 ↔ (flow (generator A B) T).toBlocks₁₂.det=0) ∧
      A * integrated A B T + integrated A B T * B = flow A T * flow B T - 1)

def H2 : Prop := (∀ (I : Type) [Fintype I] [DecidableEq I] (A B : Mat I),
      (∃ ε : ℝ, 0<ε ∧ ∀ t : ℝ, 0<t → t<ε → (integrated A B t).det ≠ 0) ∧
      ((∃ t : ℝ, 0<t ∧ (integrated A B t).det=0) →
        ∃ t : ℝ, IsLeast {s : ℝ | 0<s ∧ (integrated A B s).det=0} t))

def H3 : Prop := (∀ k : ℝ, exampleA.trace=0 ∧ (exampleB k).trace=0 ∧ exampleA^2=0 ∧ (exampleB k)^2=0 ∧
      exampleA.charpoly=Polynomial.X^6 ∧ (exampleB k).charpoly=Polynomial.X^6)

def H4 : Prop := (∀ k : ℝ, k≠0 → ¬ Commute exampleA (exampleB k)) ∧ (∀ k T : ℝ, (integrated exampleA (exampleB k) T).det=T^6*(1+k*T^2)) ∧ IsLeast {t : ℝ | 0<t ∧ (integrated exampleA (exampleB (-1)) t).det=0} 1 ∧ (∀ t : ℝ, 0<t → (integrated exampleA (exampleB 1) t).det≠0)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_246858.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_246858_R1
