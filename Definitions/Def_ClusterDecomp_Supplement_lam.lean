import Mathlib
import Definitions.Def_ClusterDecomp_WGraph

open Finset

namespace ClusterDecomp.Supplement

/-!
# The induced subgraph `G[S]`, the normalized Laplacian and its `k`-th smallest eigenvalue

Sun, Zhang, Zhou, *Faster Cluster Decomposition with Stronger Bi-Criteria Guarantee*, STOC 2027
submission (manuscript sha256 ba091f54…), §1, p.1 (PDF p.3: `G[S]`, "the subgraph induced by `S`") and
§2.1, p.7 (PDF p.9: `L_G = I − D_G^{−1/2} A_G D_G^{−1/2}`, `0 = λ_1(L_G) ≤ ⋯ ≤ λ_n(L_G) ≤ 2`).

**Formalization Note.**
* `induced G S` is the ordinary induced subgraph `G[S]`: vertex type `↥S`, weights `w` restricted to
  `S × S`, no loop added. It differs from the published `degPres G S` (`G{S}`), which adds a loop of weight
  `w(v, V ∖ S)` at each `v ∈ S`; degrees in `G[S]` are those inside `S`.
* `normLap G` is the matrix `L_G(u, v) = [u = v] − w(u, v)/(√deg(u)·√deg(v))`, i.e. `I − D^{−1/2} A D^{−1/2}`
  with `A(u, v) = w(u, v)`. It is the paper's matrix whenever every degree is positive; at a vertex of degree
  `0` the division by `0` gives `0` (a junk value), so every theorem using it assumes positive degrees.
* `lam G k` is `λ_k(L_G)`, the `k`-th **smallest** eigenvalue counted with multiplicity, 1-indexed: the
  `(k−1)`-th entry (0-based) of the ascending sort of the multiset of real roots of the characteristic
  polynomial of `L_G`. Since `L_G` is real symmetric its characteristic polynomial splits over `ℝ`, so that
  multiset is exactly the spectrum with multiplicities, of size `|V|`. Mathlib's
  `Matrix.IsHermitian.eigenvalues₀` is sorted decreasingly and is not used. `lam G k` is meaningful for
  `1 ≤ k ≤ |V|`; outside that range it is a junk value (`0` for `k > |V|`, `λ_1` at `k = 0` by truncated
  subtraction), and every statement using it restricts `k` to `1 ≤ k ≤ |V|`.
* `IsUnweighted G`: every weight is `0` or `1` and there are no loops, i.e. `G` is a simple unweighted
  graph.
-/

open ClusterDecomp

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The induced subgraph `G[S]` (p.1): the weights of `G` restricted to `S × S`. -/
def induced (G : WGraph V) (S : Finset V) : WGraph ↥S where
  w u v := G.w u v
  symm u v := G.symm u v
  nonneg u v := G.nonneg u v

/-- The normalized Laplacian `L_G = I − D_G^{−1/2} A_G D_G^{−1/2}` (§2.1, p.7). -/
noncomputable def normLap (G : WGraph V) : Matrix V V ℝ :=
  fun u v => (if u = v then 1 else 0) - G.w u v / (Real.sqrt (G.deg u) * Real.sqrt (G.deg v))

/-- The eigenvalues of `L_G` with multiplicity, in ascending order: the sorted real roots of its
characteristic polynomial. -/
noncomputable def lapSpectrum (G : WGraph V) : List ℝ :=
  (normLap G).charpoly.roots.sort (· ≤ ·)

/-- `λ_k(L_G)`, the `k`-th smallest eigenvalue of `L_G` (1-indexed, with multiplicity), for
`1 ≤ k ≤ |V|`. -/
noncomputable def lam (G : WGraph V) (k : ℕ) : ℝ :=
  (lapSpectrum G).getD (k - 1) 0

/-- `G` is a simple unweighted graph: weights in `{0, 1}` and no loops. -/
def IsUnweighted (G : WGraph V) : Prop :=
  (∀ u v, G.w u v = 0 ∨ G.w u v = 1) ∧ ∀ v, G.w v v = 0

end ClusterDecomp.Supplement
