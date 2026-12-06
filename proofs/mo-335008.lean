import OMAStatements.S_mo_335008
import Mathlib

/-!
A counterexample to surjectivity of `componentAtFirst`.  Take the diagram whose stage at an
index `i` is `{false}` on the first row (`rowOf i = 0`) and `univ` on the second row.  Since the
`Bool` value of a vertex is preserved by `Transition`, the map `z ↦ z.2.val` descends to the
quotient `Quot (Transition D)`, and it is `false` on every class of `componentAtFirst D`.  But the
vertex `⟨toLex (1, 0), true⟩` has value `true`, so it is not in the image.
-/

namespace OMA.S_mo_335008

/-- The row of an index, i.e. its `Fin 2` coordinate. -/
def rowOf (i : Index) : Fin 2 := (ofLex i).1

lemma rowOf_mono : Monotone rowOf := Prod.Lex.monotone_fst_ofLex

/-- `{false}` on the first row, everything on the second row. -/
def stageOf (i : Index) : Set Bool := if rowOf i = 0 then {false} else Set.univ

lemma stageOf_mono : Monotone stageOf := by
  intro i j hij
  have h : rowOf i ≤ rowOf j := rowOf_mono hij
  by_cases h0 : rowOf j = 0
  · have hi0 : rowOf i = 0 := by
      have h' : rowOf i ≤ 0 := h0 ▸ h
      exact le_antisymm h' (Fin.zero_le _)
    simp only [stageOf, if_pos hi0, if_pos h0]
    exact fun _ hx => hx
  · simp only [stageOf, if_neg h0]
    exact Set.subset_univ _

lemma rowOf_next (i : Index) : rowOf (next i) = rowOf i := rfl

/-- The counterexample diagram. -/
def D0 : Diagram where
  stage := stageOf
  pointed := by
    intro i
    by_cases h : rowOf i = 0
    · simp only [stageOf, if_pos h]
      exact Set.mem_singleton false
    · simp only [stageOf, if_neg h]
      exact Set.mem_univ _
  inclusion := stageOf_mono
  factorsAtSuccessor := by
    intro i
    have h : stageOf (next i) = stageOf i := by
      unfold stageOf
      rw [rowOf_next]
    rw [h]

/-- The vertex whose value is `true`, on the second row. -/
def vTrue : Vertex D0 :=
  ⟨toLex (1, 0), ⟨true, by simp [D0, stageOf, rowOf]⟩⟩

lemma counterexample : ∃ D : Diagram, ¬ Function.Surjective (componentAtFirst D) := by
  refine ⟨D0, ?_⟩
  intro hsurj
  obtain ⟨x, hx⟩ := hsurj (Quot.mk (Transition D0) vTrue)
  have hval : ∀ a b : Vertex D0, Transition D0 a b → a.2.val = b.2.val :=
    fun a b hab => hab.2
  have hx' := congrArg (Quot.lift (fun z : Vertex D0 => z.2.val) hval) hx
  have hleft : Quot.lift (fun z : Vertex D0 => z.2.val) hval
      (componentAtFirst D0 x) = x.val := rfl
  have hright : Quot.lift (fun z : Vertex D0 => z.2.val) hval
      (Quot.mk (Transition D0) vTrue) = true := rfl
  rw [hleft, hright] at hx'
  have hxfalse : x.val = false := by
    have h : x.val ∈ ({false} : Set Bool) := by
      simpa [D0, stageOf, rowOf, first] using x.property
    simpa using h
  rw [hxfalse] at hx'
  exact Bool.noConfusion hx'

end OMA.S_mo_335008

theorem OMA.solution : type_of% @OMA.S_mo_335008.main := OMA.S_mo_335008.counterexample
