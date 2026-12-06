import OMAReductions.R_wp_existence_of_perfect_cuboids_and_associated_cuboid_conjectures_R1
import Mathlib

/-! # wp-existence-of-perfect-cuboids-and-associated-cuboid-conjectures.R1.H1

Step `H1` of the reduction `OMA.R_wp_existence_of_perfect_cuboids_and_associated_cuboid_conjectures_R1` is discharged by that
reduction's auxiliary lemma `local_existence`.
-/

open OMA.R_wp_existence_of_perfect_cuboids_and_associated_cuboid_conjectures_R1

theorem OMA.solution : OMA.R_wp_existence_of_perfect_cuboids_and_associated_cuboid_conjectures_R1.H1 := by
  exact local_existence
