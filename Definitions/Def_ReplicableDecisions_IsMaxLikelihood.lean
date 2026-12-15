import Mathlib
import Definitions.Def_ReplicableDecisions_Experiment

namespace ReplicableDecisions

/-- **A likelihood maximizer selection.** Chen, *Replicable Decisions in Finite Experiments*, STOC
2027 submission (sha256 52d181db…), Lemma 3.5, p.13 (PDF p.15): `P̂(S)` is "a maximum-likelihood model
in P, with fixed tie-breaking".

**Formalization Note.** `mle` is any function of the sample with `Qⁿ(S) ≤ (mle S)ⁿ(S)` for every `Q`
and `S`, which covers every fixed tie-breaking. -/
def IsMaxLikelihood {ι : Type*} {Z : Type} [Fintype Z] {n : ℕ} (E : Experiment ι Z)
    (mle : (Fin n → Z) → ι) : Prop :=
  ∀ x j, productLaw (E.P j) x ≤ productLaw (E.P (mle x)) x

end ReplicableDecisions
