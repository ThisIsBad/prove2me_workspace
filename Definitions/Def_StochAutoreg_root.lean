import Mathlib

namespace StochAutoreg

/-- The root `r_j = b_j 1` of Lemma 6.1's proof. Doron-Arad–Mehalel–Mossel, *Stochastic Autoregressive Learning*, arXiv:2608.07224, Lemma 6.1 (proof), p.12. -/
def root {ι : Type} (b : ι → List Bool) (j : ι) : List Bool := b j ++ [true]

end StochAutoreg
