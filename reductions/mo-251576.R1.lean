import OMAStatements.S_mo_251576

-- Reduction mo-251576.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_251576_R1

open OMA.S_mo_251576

def H1 : Prop := ∀ d : ℕ, 0 < d →
    (frame d).transpose * frame d = 1

def H2 : Prop := ∀ d : ℕ, (∀ m (p : Fin m → Perm d),
      ((∑ j, permMat (p j)) - (m:ℝ) • meanMat d).charpoly =
        X * (compressed p).charpoly ∧
      ((∑ j, permMat (p j)) - meanMat d).charpoly =
        (X-C ((m:ℝ)-1)) * (compressed p).charpoly ∧
      (∀ i, ∑ j, ((∑ t, permMat (p t)) - meanMat d) i j = (m:ℝ)-1))

def H3 : Prop := ∀ d : ℕ, let G : ProbabilityMeasure (E d)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_251576.main := by
  intro h1 h2 h3
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3⟩

end OMA.R_mo_251576_R1
