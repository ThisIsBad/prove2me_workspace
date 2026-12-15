import Mathlib
import Definitions.Def_HarmonicGames_Decomposition_Pinv

namespace EffResSparsify.ResistanceSketch

open Matrix

/-- A weighted undirected graph `G = (V, E, w)` whose edges carry an arbitrary orientation
(§2.1, p. 4): every edge `e` has a head `head e` and a tail `tail e`, distinct (no loops), and a
weight `w e > 0`. Parallel edges are allowed by the structure; `IsSimple` excludes them. -/
structure WGraph (V E : Type*) where
  /-- the head of the oriented edge `e` -/
  head : E → V
  /-- the tail of the oriented edge `e` -/
  tail : E → V
  /-- the edge weight `w_e` -/
  w : E → ℝ
  head_ne_tail : ∀ e, head e ≠ tail e
  w_pos : ∀ e, 0 < w e

namespace WGraph

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- The underlying simple graph on `V`: `a ~ b` iff some edge joins `a` and `b`. -/
def toSimpleGraph (G : WGraph V E) : SimpleGraph V :=
  SimpleGraph.fromRel (fun a b => ∃ e, G.head e = a ∧ G.tail e = b)

/-- `G` is connected (the standing assumption of §2.1, p. 4). Mathlib's `Connected` includes
nonemptiness of `V`. -/
def IsConnected (G : WGraph V E) : Prop := G.toSimpleGraph.Connected

/-- `G` is simple: no two edges join the same unordered pair of vertices. -/
def IsSimple (G : WGraph V E) : Prop :=
  ∀ e e' : E, s(G.head e, G.tail e) = s(G.head e', G.tail e') → e = e'

/-- The signed edge-vertex incidence matrix `B` (§2.1, p. 4): `B(e,v) = 1` if `v` is the head
of `e`, `-1` if `v` is the tail of `e`, and `0` otherwise. -/
def incidence (G : WGraph V E) : Matrix E V ℝ :=
  fun e v => if v = G.head e then 1 else if v = G.tail e then -1 else 0

/-- The diagonal weight matrix `W` with `W(e,e) = w_e` (§2.1, p. 4). -/
def weightMatrix (G : WGraph V E) : Matrix E E ℝ := Matrix.diagonal G.w

/-- The Laplacian `L = Bᵀ W B` (§2.1, p. 4). -/
def laplacian (G : WGraph V E) : Matrix V V ℝ :=
  G.incidenceᵀ * G.weightMatrix * G.incidence

/-- The Moore–Penrose pseudoinverse `L⁺` of the Laplacian (§2.2, p. 5), as a matrix: the
published pseudoinverse `HarmonicGames.Decomposition.pinv` of the linear map
`x ↦ L x` on the Euclidean space `ℝ^V`, converted back to a matrix. For the symmetric matrix
`L` this is `∑_{λ_i ≠ 0} λ_i⁻¹ u_i u_iᵀ`. -/
noncomputable def lapPinv (G : WGraph V E) : Matrix V V ℝ :=
  Matrix.toEuclideanLin.symm
    (HarmonicGames.Decomposition.pinv (Matrix.toEuclideanLin G.laplacian))

/-- The indicator vector `χ_u ∈ ℝ^V` of the vertex `u`. -/
def chi (u : V) : V → ℝ := Pi.single u 1

/-- The effective resistance between vertices `u` and `v` (p. 10):
`R_uv = (χ_u − χ_v)ᵀ L⁺ (χ_u − χ_v)`. The effective resistance of an edge `e` is
`R_e = R (tail e) (head e)` (p. 6). -/
noncomputable def R (G : WGraph V E) (u v : V) : ℝ :=
  (chi u - chi v) ⬝ᵥ (G.lapPinv *ᵥ (chi u - chi v))

/-- The `L`-norm `‖y‖_L = √(yᵀ L y)` of a vector `y ∈ ℝ^V` (Theorem 8, p. 10). -/
noncomputable def lNorm (G : WGraph V E) (y : V → ℝ) : ℝ :=
  Real.sqrt (y ⬝ᵥ (G.laplacian *ᵥ y))

end WGraph

/-- The squared Euclidean norm `‖y‖² = ∑_i y_i²` of a vector `y ∈ ℝ^ι`. -/
def sqNorm {ι : Type*} [Fintype ι] (y : ι → ℝ) : ℝ := ∑ i, y i ^ 2

end EffResSparsify.ResistanceSketch
