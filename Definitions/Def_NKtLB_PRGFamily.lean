import Mathlib

namespace NKtLB

/-- **A family of generator triples `(G, A, R^{(-)})`** indexed by `(n, m, k)`, the shape of
Lemma 31 (Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026), pp.26–27): `G, A : {0,1}^n × {0,1}^d → {0,1}^m` and
`R^{(-)} : {0,1}^m × {0,1}^d × {0,1}^r → {0,1}^n`, with `ε = 1/k`, seed length `d(n,m,k)` and
reconstruction randomness `r(n,m,k)`. The non-adaptive oracle procedure `R` is a query map `Rq`
(the list of queries it asks `D`) and an answer map `Ra` (the output from the answer bits).

**Formalization Note.** All maps are total on `List Bool`; their values off the stated domains are
irrelevant. `PRGFamily.R F n m k D a z w = Ra a z w (D(q₁), …, D(q_j))` with `(q₁, …, q_j) =
Rq a z w`. -/
structure PRGFamily where
  d : ℕ → ℕ → ℕ → ℕ
  r : ℕ → ℕ → ℕ → ℕ
  G : ℕ → ℕ → ℕ → List Bool → List Bool → List Bool
  A : ℕ → ℕ → ℕ → List Bool → List Bool → List Bool
  Rq : ℕ → ℕ → ℕ → List Bool → List Bool → List Bool → List (List Bool)
  Ra : ℕ → ℕ → ℕ → List Bool → List Bool → List Bool → List Bool → List Bool

/-- The reconstruction `R^D(a, z, w)` with non-adaptive oracle access to `D`. -/
def PRGFamily.R (F : PRGFamily) (n m k : ℕ) (D : List Bool → Bool) (a z w : List Bool) :
    List Bool :=
  F.Ra n m k a z w ((F.Rq n m k a z w).map D)

end NKtLB
