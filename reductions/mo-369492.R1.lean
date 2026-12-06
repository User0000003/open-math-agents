import OMAStatements.S_mo_369492

-- Reduction mo-369492.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_369492_R1

open OMA.S_mo_369492

def H1 : Prop := (∀ a b c d : ℝ,
      killing !![a,b;b,-a] !![c,d;d,-c] =
        2 * hyperbolicAtI (orbitTangent !![a,b;b,-a]) (orbitTangent !![c,d;d,-c]))

def H2 : Prop := killing H H = 8

def H3 : Prop := (∀ f : ℝ → ℂ, ∀ t : ℝ,
      killRadial (fun x => f (2*x)) t = (1/2 : ℂ) * hypRadial f (2*t))

def H4 : Prop := (∀ l : ℝ, killEigen l = -(1+l^2)/8 ∧
      2 * killEigen l = -(1/4 + (l/2)^2)) ∧ (∀ t : ℝ, (Complex.I * ((t/2 : ℝ) : ℂ) + 1/2) *
      (Complex.I * ((t/2 : ℝ) : ℂ) - 1/2) = (2 * killEigen t : ℝ))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_369492.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_369492_R1
