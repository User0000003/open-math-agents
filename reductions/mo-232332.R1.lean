import OMAStatements.S_mo_232332

-- Reduction mo-232332.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_232332_R1

open OMA.S_mo_232332

def H1 : Prop := ∀ (k : Type) [Field k], (2 : k) ≠ 0 →
      Algebra.Etale (nodeRing k) (gluedRing k)

def H2 : Prop := ∀ (k : Type) [Field k], Module.Finite (nodeRing k) (gluedRing k)

def H3 : Prop := ∀ (k : Type) [Field k], (∀ p : PrimeSpectrum (nodeRing k),
        Module.finrank p.asIdeal.ResidueField (p.asIdeal.Fiber (gluedRing k)) = 2)

def H4 : Prop := ∀ (k : Type) [Field k], ¬ Nonempty (gluedRing k ≃ₐ[nodeRing k] (nodeRing k × nodeRing k))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_232332.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_232332_R1
