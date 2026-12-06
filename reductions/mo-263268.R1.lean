import OMAStatements.S_mo_263268

-- Reduction mo-263268.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_263268_R1

open OMA.S_mo_263268

def H1 : Prop := ∀ {X I B C : Type*} [TopologicalSpace X] [Group B] [TopologicalSpace B]
      [IsTopologicalGroup B] [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
      (π : B →* C), Continuous π → Function.Surjective π → π.ker ≤ Subgroup.center B →
    ∀ (U : I → Set X), (∀ i, IsOpen (U i)) → (⋃ i, U i) = Set.univ →
    ∀ (c : I → I → X → C) (b : I → I → X → B),
      (∀ i j, ContinuousOn (c i j) (overlap U i j)) →
      (∀ i j, ContinuousOn (b i j) (overlap U i j)) →
      (∀ i j x, x ∈ overlap U i j → π (b i j x) = c i j x) →
      (∀ i x, x ∈ U i → b i i x = 1) →
      (∀ i j x, x ∈ overlap U i j → b j i x = (b i j x)⁻¹) →
      (∀ i j k x, x ∈ triple U i j k → c i j x * c j k x * c k i x = 1) →
      (∀ i j k, Set.MapsTo (defect b i j k) (triple U i j k) π.ker ∧
        ContinuousOn (defect b i j k) (triple U i j k))

def H2 : Prop := ∀ {X I B C : Type*} [TopologicalSpace X] [Group B] [TopologicalSpace B]
      [IsTopologicalGroup B] [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
      (π : B →* C), (∀ i j k x, x ∈ triple U i j k →
        defect b j k i x = defect b i j k x ∧
        defect b i k j x = (defect b i j k x)⁻¹)

def H3 : Prop := ∀ {X I B C : Type*} [TopologicalSpace X] [Group B] [TopologicalSpace B]
      [IsTopologicalGroup B] [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
      (π : B →* C), (∀ i k x, x ∈ overlap U i k → defect b i i k x = 1)

def H4 : Prop := ∀ {X I B C : Type*} [TopologicalSpace X] [Group B] [TopologicalSpace B]
      [IsTopologicalGroup B] [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
      (π : B →* C), (∀ i j k l x, x ∈ U i → x ∈ U j → x ∈ U k → x ∈ U l →
        defect b i j k x * defect b i k l x = defect b l i j x * defect b l j k x)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_263268.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_263268_R1
