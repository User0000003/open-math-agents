import OMAStatements.S_mo_215832

-- Reduction mo-215832.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_215832_R1

open OMA.S_mo_215832

def H1 : Prop := ∀ (k L : Type*) [Field k] [LieRing L] [LieAlgebra k L] (a : L), (∃ x : L, (((LieAlgebra.ad k L x).rTensor L) + ((LieAlgebra.ad k L x).lTensor L)) (a ⊗ₜ[k] a) ≠ 0) →
    (∀ f g : Dual k L, ∀ x : L, dualBr a f g x = pairT f g (delta (a ⊗ₜ[k] a) x))

def H2 : Prop := ∀ (k L : Type*) [Field k] [LieRing L] [LieAlgebra k L] (a : L), (∀ p q r : L × Dual k L, cot p (cot q r) = cot (cot p q) r + cot q (cot p r))

def H3 : Prop := ∀ (k L : Type*) [Field k] [LieRing L] [LieAlgebra k L] (a : L), (∀ p : L × Dual k L, cot p p = 0)

def H4 : Prop := ∀ (k L : Type*) [Field k] [LieRing L] [LieAlgebra k L] (a : L), (∀ p q r : L × Dual k L, cot (p+q) r = cot p r + cot q r ∧ cot p (q+r) = cot p q + cot p r) ∧ (∀ (c : k) (p q : L × Dual k L), cot (c • p) q = c • cot p q ∧ cot p (c • q) = c • cot p q) ∧ (∀ x y : L, cot (x, (0 : Dual k L)) (y, 0) = (⁅x,y⁆,0)) ∧ (∀ f g : Dual k L, cot (graph a f) (graph a g) = graph a (dualBr a f g)) ∧ (∀ p : L × Dual k L, ∃! z : L × Dual k L, p = (z.1,0) + graph a z.2)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_215832.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_215832_R1
