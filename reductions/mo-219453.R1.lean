import OMAStatements.S_mo_219453

-- Reduction mo-219453.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_219453_R1

open OMA.S_mo_219453

def H1 : Prop := (∀ (G : Type u) (H : Type v) [Group G] [Group H],
      FixedOrbitsCommute G H ↔ NoCommonQuotient G H)

def H2 : Prop := (∀ (G : Type u) (H : Type v) [Group G] [Group H] [Finite G] [Finite H],
      (Nat.card G).Coprime (Nat.card H) →
      ∀ L : Subgroup (G × H),
        L = (L.map (MonoidHom.fst G H)).prod (L.map (MonoidHom.snd G H)))

def H3 : Prop := (∀ (G : Type u) [Group G] [Finite G],
      OrbitsCommuteWithCofilteredLimits.{u,v,w,t} G)

def H4 : Prop := (∀ (G : Type u) [Group G] [Finite G] (X : Type w) [TopologicalSpace X]
      [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
      [MulAction G X] [ContinuousConstSMul G X],
      CompactSpace (orbitRel.Quotient G X) ∧ T2Space (orbitRel.Quotient G X) ∧
        TotallyDisconnectedSpace (orbitRel.Quotient G X))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_219453.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_219453_R1
