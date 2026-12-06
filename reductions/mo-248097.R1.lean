import OMAStatements.S_mo_248097

-- Reduction mo-248097.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_248097_R1

open OMA.S_mo_248097

def H1 : Prop := (∀ lam : ZMod 3, ((traceA 3 lam : ℤ) : ZMod 3) = (-1) ^ ((3 - 1) / 2) * truncF 3 lam)

def H2 : Prop := (∀ lam : ZMod 5, ((traceA 5 lam : ℤ) : ZMod 5) = (-1) ^ ((5 - 1) / 2) * truncF 5 lam)

def H3 : Prop := (∀ lam : ZMod 7, ((traceA 7 lam : ℤ) : ZMod 7) = (-1) ^ ((7 - 1) / 2) * truncF 7 lam)

def H4 : Prop := (∀ lam : ZMod 11, ((traceA 11 lam : ℤ) : ZMod 11) = (-1) ^ ((11 - 1) / 2) * truncF 11 lam) ∧ (∀ lam : ZMod 13, ((traceA 13 lam : ℤ) : ZMod 13) = (-1) ^ ((13 - 1) / 2) * truncF 13 lam)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_248097.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_248097_R1
