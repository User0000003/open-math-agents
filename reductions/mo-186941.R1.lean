import OMAStatements.S_mo_186941

-- Reduction mo-186941.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_186941_R1

open OMA.S_mo_186941

def H1 : Prop := ∀ {K : Type*} [Category K] [MonoidalCategory K] [SymmetricCategory K]
    {C A B D : K} [ComonObj C] [IsCommComonObj C]
    (f : C ⟶ A) (g : C ⟶ B) (h : C ⟶ D), cup (cup f g) h ≫ (α_ A B D).hom = cup f (cup g h)

def H2 : Prop := ∀ {K : Type*} [Category K] [MonoidalCategory K] [SymmetricCategory K]
    {C A B D : K} [ComonObj C] [IsCommComonObj C]
    (f : C ⟶ A) (g : C ⟶ B) (h : C ⟶ D), cup f g ≫ (β_ A B).hom = cup g f

def H3 : Prop := ∀ {K : Type*} [Category K] [MonoidalCategory K] [SymmetricCategory K]
    {C A B D : K} [ComonObj C] [IsCommComonObj C]
    (f : C ⟶ A) (g : C ⟶ B) (h : C ⟶ D), cap (cup f g) ≫ (α_ A B C).hom = cap f ≫ A ◁ cap g

def H4 : Prop := ∀ {K : Type*} [Category K] [MonoidalCategory K] [SymmetricCategory K]
    {C A B D : K} [ComonObj C] [IsCommComonObj C]
    (f : C ⟶ A) (g : C ⟶ B) (h : C ⟶ D), cap f ≫ A ◁ g = cup f g ∧ cap (ComonObj.counit (X := C)) ≫ (λ_ C).hom = 𝟙 C

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_186941.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_186941_R1
