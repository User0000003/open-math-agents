import OMAStatements.S_mo_243062

-- Reduction mo-243062.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_243062_R1

open OMA.S_mo_243062

def H1 : Prop := ∀ (V : Type*) [MeasurableSpace V] [MeasurableSingletonClass V]
    (E : V → V → Prop)
    (P : Measure (Environment V E)) [IsProbabilityMeasure P]
    (Q : Kernel (Environment V E) (ℕ → V)) [IsMarkovKernel Q], Quenched Q →
    (∀ (ω : Environment V E) (v : V),
      IsProbabilityMeasure (transition ω v) ∧
      ∀ B, MeasurableSet B → transition ω v B =
        (ω v : Measure {k : V // E v k}) {k | (k : V) ∈ B})

def H2 : Prop := ∀ (V : Type*) [MeasurableSpace V] [MeasurableSingletonClass V]
    (E : V → V → Prop)
    (P : Measure (Environment V E)) [IsProbabilityMeasure P]
    (Q : Kernel (Environment V E) (ℕ → V)) [IsMarkovKernel Q], (∀ n : ℕ, Measurable (fun x : ℕ → V => x n))

def H3 : Prop := ∀ (V : Type*) [MeasurableSpace V] [MeasurableSingletonClass V]
    (E : V → V → Prop)
    (P : Measure (Environment V E)) [IsProbabilityMeasure P]
    (Q : Kernel (Environment V E) (ℕ → V)) [IsMarkovKernel Q], (∀ n : ℕ, Measurable (fun z : Environment V E × (ℕ → V) => z.2 n))

def H4 : Prop := ∀ (V : Type*) [MeasurableSpace V] [MeasurableSingletonClass V]
    (E : V → V → Prop)
    (P : Measure (Environment V E)) [IsProbabilityMeasure P]
    (Q : Kernel (Environment V E) (ℕ → V)) [IsMarkovKernel Q], (∀ ω n h k, Q ω (history n h) ≠ 0 →
      Q ω (history n h ∩ {x | x (n + 1) = k}) / Q ω (history n h) =
        (ω (h n) : Measure {k : V // E (h n) k}) {j | (j : V) = k}) ∧ (Measure.map Prod.snd (P.compProd Q) = P.bind (fun ω => Q ω)) ∧ (∀ A : Set (ℕ → V), MeasurableSet A →
      (Measure.map Prod.snd (P.compProd Q)) A = ∫⁻ ω, Q ω A ∂P)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_243062.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_243062_R1
