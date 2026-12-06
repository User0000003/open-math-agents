import OMAStatements.S_mo_12655

-- Reduction mo-12655.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_12655_R1

open OMA.S_mo_12655

def H1 : Prop := ∀ {A : Type u₁} [Category A] {B : Type u₂} [Category B]
    (F : A ⥤ B) (L R : B ⥤ A) (adjL : L ⊣ F) (adjR : F ⊣ R)
    (D M : ∀ {X Y : A}, (X ⟶ Y) → Prop)
    (D' M' : ∀ {X Y : B}, (X ⟶ Y) → Prop), EnoughProjectives D' → EnoughInjectives M' →
    (∀ {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z), D f → D g → D (f ≫ g)) →
    (∀ {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z), M f → M g → M (f ≫ g)) →
    (∀ {X Y} (f : X ⟶ Y), D f → D' (F.map f)) →
    (∀ {X Y} (f : X ⟶ Y), M f → M' (F.map f)) →
    (∀ {X Y} (f : X ⟶ Y), D' f → D (L.map f)) →
    (∀ {X Y} (f : X ⟶ Y), M' f → M (R.map f)) →
    (∀ X, D (adjL.counit.app X)) → (∀ X, M (adjR.unit.app X)) →
    EnoughProjectives D

def H2 : Prop := ∀ {A : Type u₁} [Category A] {B : Type u₂} [Category B]
    (F : A ⥤ B) (L R : B ⥤ A) (adjL : L ⊣ F) (adjR : F ⊣ R)
    (D M : ∀ {X Y : A}, (X ⟶ Y) → Prop)
    (D' M' : ∀ {X Y : B}, (X ⟶ Y) → Prop), EnoughInjectives M

def H3 : Prop := ∀ {A : Type u₁} [Category A] {B : Type u₂} [Category B]
    (F : A ⥤ B) (L R : B ⥤ A) (adjL : L ⊣ F) (adjR : F ⊣ R)
    (D M : ∀ {X Y : A}, (X ⟶ Y) → Prop)
    (D' M' : ∀ {X Y : B}, (X ⟶ Y) → Prop), (∀ X, IsProjective D X ↔ RetractClosure L (IsProjective D') X)

def H4 : Prop := ∀ {A : Type u₁} [Category A] {B : Type u₂} [Category B]
    (F : A ⥤ B) (L R : B ⥤ A) (adjL : L ⊣ F) (adjR : F ⊣ R)
    (D M : ∀ {X Y : A}, (X ⟶ Y) → Prop)
    (D' M' : ∀ {X Y : B}, (X ⟶ Y) → Prop), (∀ X, IsInjective M X ↔ RetractClosure R (IsInjective M') X) ∧ (Frobenius D M ↔ ∀ X, RetractClosure L (IsProjective D') X ↔ RetractClosure R (IsInjective M') X)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_12655.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_12655_R1
