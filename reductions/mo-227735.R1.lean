import OMAStatements.S_mo_227735

-- Reduction mo-227735.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_227735_R1

open OMA.S_mo_227735

def H1 : Prop := ∀ a b x y t : ℝ, L a b x y 0 = a * x + b * y

def H2 : Prop := ∀ a b x y t : ℝ, HasDerivAt (fun s => L a b x y s) (max a b) t

def H3 : Prop := ∀ a b x y t : ℝ, HasDerivAt (fun s => L a b s y t) a x

def H4 : Prop := ∀ a b x y t : ℝ, HasDerivAt (fun s => L a b x s t) b y

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_227735.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_227735_R1
