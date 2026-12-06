import OMAStatements.S_mo_270518

-- Reduction mo-270518.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_270518_R1

open OMA.S_mo_270518

def H1 : Prop := (∀ i j : Fin 3, metric (basis i) (basis j) = if i = j then 1 else 0)

def H2 : Prop := (∀ A B C : M, 2 * metric (connection A B) C =
   -metric (bracket A B) C + metric (bracket B C) A - metric (bracket C A) B)

def H3 : Prop := (∀ w : ℝ, 0 < w → path w 0 = 1 ∧ path w 1 = Matrix.diagonal ![w,w⁻¹] ∧
   (∀ t, path w t = NormedSpace.exp ((t * Real.log w) • K)) ∧ Geodesic (path w))

def H4 : Prop := (∀ g h V W : M, g.det = 1 → h.det = 1 → rightMetric (g * h) (V * h) (W * h) = rightMetric g V W)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_270518.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_270518_R1
