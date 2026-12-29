import Mathlib

namespace NKtLB.Supplement

/-- **A promise problem in a class of languages** (Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026), §1.2.2, p.10): "For a promise problem
`Π = (YES, NO)` and a complexity class `C`, we say that `Π ∈ C` if there is a language `L ∈ C` such
that `YES ⊆ L` and `NO ⊆ {0,1}^* \ L`" (p.12 states `Π ∉ C` as its negation). -/
def PromiseIn (P : Set (List Bool) × Set (List Bool)) (C : Set (Set (List Bool))) : Prop :=
  ∃ L ∈ C, P.1 ⊆ L ∧ Disjoint P.2 L

end NKtLB.Supplement
