import OMAStatements.S_mo_323735

-- Reduction mo-323735.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_323735_R1

open OMA.S_mo_323735

def H1 : Prop := ∀ {m n k d : ℕ} (p : LogGraph m k) (h : LogGraph n k)
    (select : (Fin m → Fin n) → Fin m → Probe m k) (pick : Picker m n d)
    (cap : Fin m → ℕ) (hc : Causal pick)
    (hj : ∀ f i, justified p i (select f i))
    (huniform : ∀ f i v, v ∈ pool p h f i (select f i) →
      (Finset.univ.filter (fun z => pick f i z = some v)).card *
        (pool p h f i (select f i)).card = d)
    (_ : ∀ f i, (pool p h f i (select f i)).card ≤ cap i), (∀ f, Embeds p h f ↔ ∀ i, stageOK p h f i)

def H2 : Prop := ∀ {m n k d : ℕ} (p : LogGraph m k) (h : LogGraph n k)
    (select : (Fin m → Fin n) → Fin m → Probe m k) (pick : Picker m n d)
    (cap : Fin m → ℕ) (hc : Causal pick)
    (hj : ∀ f i, justified p i (select f i))
    (huniform : ∀ f i v, v ∈ pool p h f i (select f i) →
      (Finset.univ.filter (fun z => pick f i z = some v)).card *
        (pool p h f i (select f i)).card = d)
    (_ : ∀ f i, (pool p h f i (select f i)).card ≤ cap i), (∀ f ∈ embeddings p h, (traces pick f).card * (∏ i, (pool p h f i (select f i)).card) = d^m)

def H3 : Prop := ∀ {m n k d : ℕ} (p : LogGraph m k) (h : LogGraph n k)
    (select : (Fin m → Fin n) → Fin m → Probe m k) (pick : Picker m n d)
    (cap : Fin m → ℕ) (hc : Causal pick)
    (hj : ∀ f i, justified p i (select f i))
    (huniform : ∀ f i v, v ∈ pool p h f i (select f i) →
      (Finset.univ.filter (fun z => pick f i z = some v)).card *
        (pool p h f i (select f i)).card = d)
    (_ : ∀ f i, (pool p h f i (select f i)).card ≤ cap i), (∑ f ∈ embeddings p h, (traces pick f).card * (∏ i, (pool p h f i (select f i)).card)) =
      (embeddings p h).card*d^m

def H4 : Prop := ∀ {m n k d : ℕ} (p : LogGraph m k) (h : LogGraph n k)
    (select : (Fin m → Fin n) → Fin m → Probe m k) (pick : Picker m n d)
    (cap : Fin m → ℕ) (hc : Causal pick)
    (hj : ∀ f i, justified p i (select f i))
    (huniform : ∀ f i v, v ∈ pool p h f i (select f i) →
      (Finset.univ.filter (fun z => pick f i z = some v)).card *
        (pool p h f i (select f i)).card = d)
    (_ : ∀ f i, (pool p h f i (select f i)).card ≤ cap i), (embeddings p h).card*d^m ≤ ((embeddings p h).biUnion (traces pick)).card * (∏ i, cap i)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_323735.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_323735_R1
