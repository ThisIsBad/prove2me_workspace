import Mathlib

namespace StochAutoreg

/-- "Distinct equal-length strings `b₁, …, b_K`": the data from which the roots are built.
Doron-Arad–Mehalel–Mossel, *Stochastic Autoregressive Learning*, arXiv:2608.07224, Lemma 6.1 (proof), p.12, and §3, p.7. -/
def IsPlacement {ι : Type} (b : ι → List Bool) : Prop :=
  Function.Injective b ∧ ∀ i j, (b i).length = (b j).length

end StochAutoreg
