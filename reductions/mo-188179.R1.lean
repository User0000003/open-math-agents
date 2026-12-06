import OMAStatements.S_mo_188179

-- Reduction mo-188179.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_188179_R1

open OMA.S_mo_188179

def H1 : Prop := ∀ {C : Type u} {D : Type u₁} {E : Type u₂} {H : Type u₃}
    [Category.{v} C] [Category.{v₁} D] [Category.{v₂} E] [Category.{v₃} H]
    {G : C ⥤ D} {F : D ⥤ C} {G' : C ⥤ E} {F' : E ⥤ C}
    {G'' : C ⥤ H} {F'' : H ⥤ C}
    (a : G ⊣ F) (b : G' ⊣ F') (c : G'' ⊣ F''), (∀ (U : D ⥤ E) (T : F ⟶ U ⋙ F'), ∃! S : G' ⟶ G ⋙ U,
      IsMate a b T S ∧ ∀ X : C, S.app X =
        G'.map (a.unit.app X ≫ T.app (G.obj X)) ≫ b.counit.app (U.obj (G.obj X)))

def H2 : Prop := ∀ {C : Type u} {D : Type u₁} {E : Type u₂} {H : Type u₃}
    [Category.{v} C] [Category.{v₁} D] [Category.{v₂} E] [Category.{v₃} H]
    {G : C ⥤ D} {F : D ⥤ C} {G' : C ⥤ E} {F' : E ⥤ C}
    {G'' : C ⥤ H} {F'' : H ⥤ C}
    (a : G ⊣ F) (b : G' ⊣ F') (c : G'' ⊣ F''), IsMate a a (U := 𝟭 D) (𝟙 F) (𝟙 G)

def H3 : Prop := ∀ {C : Type u} {D : Type u₁} {E : Type u₂} {H : Type u₃}
    [Category.{v} C] [Category.{v₁} D] [Category.{v₂} E] [Category.{v₃} H]
    {G : C ⥤ D} {F : D ⥤ C} {G' : C ⥤ E} {F' : E ⥤ C}
    {G'' : C ⥤ H} {F'' : H ⥤ C}
    (a : G ⊣ F) (b : G' ⊣ F') (c : G'' ⊣ F''), (∀ {U : D ⥤ E} {V : E ⥤ H}
      {T : F ⟶ U ⋙ F'} {T' : F' ⟶ V ⋙ F''}
      {S : G' ⟶ G ⋙ U} {S' : G'' ⟶ G' ⋙ V},
      IsMate a b T S → IsMate b c T' S' →
      IsMate a c (U := U ⋙ V) (T ≫ whiskerLeft U T') (S' ≫ whiskerRight S V))

def H4 : Prop := ∀ {C : Type u} {D : Type u₁} {E : Type u₂} {H : Type u₃}
    [Category.{v} C] [Category.{v₁} D] [Category.{v₂} E] [Category.{v₃} H]
    {G : C ⥤ D} {F : D ⥤ C} {G' : C ⥤ E} {F' : E ⥤ C}
    {G'' : C ⥤ H} {F'' : H ⥤ C}
    (a : G ⊣ F) (b : G' ⊣ F') (c : G'' ⊣ F''), (∀ {U V : D ⥤ E} (θ : U ⟶ V) {T : F ⟶ U ⋙ F'} {S : G' ⟶ G ⋙ U},
      IsMate a b T S → IsMate a b (T ≫ whiskerRight θ F') (S ≫ whiskerLeft G θ))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_188179.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_188179_R1
