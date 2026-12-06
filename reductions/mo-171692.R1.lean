import OMAStatements.S_mo_171692

-- Reduction mo-171692.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_171692_R1

open OMA.S_mo_171692

def H1 : Prop := (∃ P Q R : Fin 3 → ℝ, Dist P ∧ Dist Q ∧ Dist R ∧
      Majorizes P Q ∧ Majorizes Q R ∧ kl P R < kl P Q ∧ kl R P < kl Q P)

def H2 : Prop := (∀ P Q R : Fin 2 → ℝ, Dist P → Dist Q → Dist R → Majorizes P Q → Majorizes Q R →
      kl P Q ≤ kl P R ∧ kl Q P ≤ kl R P)

def H3 : Prop := ∀ {n} (P Q R : Fin n → ℝ), Dist P → Dist Q → Dist R →
      Majorizes P Q → Majorizes Q R →
      (Antitone (fun i => Q i/R i) → kl P Q ≤ kl P R)

def H4 : Prop := (Antitone (fun i => P i/Q i) → kl Q P ≤ kl R P)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_171692.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_171692_R1
