import OMAStatements.S_mo_490023
import Mathlib
open OMA.S_mo_490023
variable {A : Type*} [CommRing A] [Algebra ℝ A]
private lemma nl (c : Connection A) (u v : VF A) : c.nab (-u) v = -c.nab u v := by
  simpa using c.smulLeft (-1 : A) u v
private lemma nr (c : Connection A) (u v : VF A) : c.nab u (-v) = -c.nab u v := by
  simpa using c.leib u (-1 : A) v
set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_490023.main := by
  intro A _ _ c u v w x g f
  dsimp only
  repeat' constructor
  all_goals
    simp [d2, d3, d4, torsion, curvature, sub_eq_add_neg, c.addLeft, c.addRight, c.smulLeft, c.leib,
      nl, nr, Derivation.add_apply, Derivation.map_add, Derivation.neg_apply, Derivation.smul_apply,
      Derivation.leibniz, Derivation.commutator_apply, mul_sub]
    ring
