import OMAStatements.S_mo_10783

-- Reduction mo-10783.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_10783_R1

open OMA.S_mo_10783

def H1 : Prop := P 0

def H2 : Prop := P 1

def H3 : Prop := (∀ x y : K, P x → P y → P (x + y))

def H4 : Prop := (∀ x y : K, P x → P y → P (x * y)) ∧ (∀ x : K, P x → P (-x) → x = 0) ∧ (∃ v1 v2 v3 : K × K,
      C = {v : K × K | ∃ r1 r2 r3 : K, P r1 ∧ P r2 ∧ P r3 ∧ v = r1 • v1 + r2 • v2 + r3 • v3}) ∧ (∀ v : K × K, v ∈ C → -v ∈ C → v = 0) ∧ w ∉ C ∧ (∀ f : (K × K) →ₗ[K] K,
      (∀ c : K × K, c ∈ C → P (f c)) → P (f w)) ∧ C ≠ {v : K × K |
      ∀ f : (K × K) →ₗ[K] K,
        (∀ c : K × K, c ∈ C → P (f c)) → P (f v)}

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_10783.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_10783_R1
