import OMAStatements.S_mo_103413

-- Reduction mo-103413.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_103413_R1

open OMA.S_mo_103413

def H1 : Prop := (∀ x y z t : ℚ, Solutions x y z t ↔
    ((x*y*z*(y-z)*(z-x)*(x-y) = 0) ∧ t = 0) ∨
    (∃ s a u d : ℚ, s ≠ 0 ∧ a ≠ 0 ∧ a ≠ 1 ∧ u ≠ 0 ∧
      d^2 = B a u ^ 2 - 4*a ∧
      x = s*a ∧ y = s ∧ z = s*((B a u + d)/2) ∧ t = x*y*z*u))

def H2 : Prop := (∀ u x y z : ℚ, Level u x y z → x*y*z ≠ 0 →
    Level u (y*z/x) y z ∧ Level u x (z*x/y) z ∧ Level u x y (x*y/z))

def H3 : Prop := (∀ u : ℚ, u ≠ 0 → u ≠ 1 → u ≠ -1 → ∃ p : Point, p.u = u)

def H4 : Prop := (Countable Lattices ∧ Infinite Lattices) ∧ (∀ x y z t : ℚ, Solutions x y z t → t ≠ 0 →
    let v := t/(x*(y-z))
    let z' := -y*(z-x)/(y-z)
    let t' := x*(y-z')*v
    x*y*z'*t' ≠ 0 ∧ Solutions x y z' t' ∧
      t'/(x*y*z') = (t/(x*y*z)) * ((x-y)*z/((y-z)*(z-x))))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_103413.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_103413_R1
