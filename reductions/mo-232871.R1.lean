import OMAStatements.S_mo_232871

-- Reduction mo-232871.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_232871_R1

open OMA.S_mo_232871

def H1 : Prop := ∀ (G : Type) [AddCommGroup G] (u : G), u+u ≠ 0 →
    (∀ p q : G × G, shear G (p+q) = shear G p + shear G q)

def H2 : Prop := ∀ (G : Type) [AddCommGroup G] (u : G), (∀ x : G, shear G (x,x) = (x,x))

def H3 : Prop := ∀ (G : Type) [AddCommGroup G] (u : G), (∀ f : G → G, (shear G : G × G → G × G) ≠ (fun p => (f p.1, f p.2)))

def H4 : Prop := ∀ (G : Type) [AddCommGroup G] (u : G), (∀ f : G → G, (shear G : G × G → G × G) ≠ (fun p => (f p.2, f p.1)))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_232871.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_232871_R1
