import Mathlib
import Definitions.Def_HarmonicGames_Decomposition_Pinv

namespace EffResSparsify.Sampling

open Matrix

/-- A weighted undirected graph `G = (V, E, w)` whose edges carry an arbitrary orientation
(§2.1, p. 4): every edge `e` has a head `head e` and a tail `tail e`, distinct (no loops), and a
weight `w e > 0`. Parallel edges are allowed. -/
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

/-- The signed edge-vertex incidence matrix `B` (§2.1, p. 4), an `m × n` matrix:
`B(e,v) = 1` if `v` is the head of `e`, `-1` if `v` is the tail of `e`, and `0` otherwise.
Its row `b_e` is `χ_head − χ_tail`. -/
def incidence (G : WGraph V E) : Matrix E V ℝ :=
  fun e v => if v = G.head e then 1 else if v = G.tail e then -1 else 0

/-- The diagonal weight matrix `W` with `W(e,e) = w_e` (§2.1, p. 4). -/
def weightMatrix (G : WGraph V E) : Matrix E E ℝ := Matrix.diagonal G.w

/-- The diagonal matrix `W^{1/2}` with `W^{1/2}(e,e) = √w_e`. -/
noncomputable def sqrtWeightMatrix (G : WGraph V E) : Matrix E E ℝ :=
  Matrix.diagonal (fun e => Real.sqrt (G.w e))

/-- The Laplacian `L = Bᵀ W B` (§2.1, p. 4). -/
def laplacian (G : WGraph V E) : Matrix V V ℝ :=
  G.incidenceᵀ * G.weightMatrix * G.incidence

/-- The Moore–Penrose pseudoinverse `L⁺` of the Laplacian (§2.2, p. 5), as a matrix: the
published pseudoinverse `HarmonicGames.Decomposition.pinv` of the linear map `x ↦ L x` on the
Euclidean space `ℝ^V`, converted back to a matrix. For the symmetric matrix `L` this is
`∑_{λ_i ≠ 0} λ_i⁻¹ u_i u_iᵀ`. -/
noncomputable def lapPinv (G : WGraph V E) : Matrix V V ℝ :=
  Matrix.toEuclideanLin.symm
    (HarmonicGames.Decomposition.pinv (Matrix.toEuclideanLin G.laplacian))

/-- The effective resistance of the edge `e` (§2.3, p. 6): `R_e = b_e L⁺ b_eᵀ`, the diagonal
entry `(B L⁺ Bᵀ)(e,e)`. -/
noncomputable def effRes (G : WGraph V E) (e : E) : ℝ :=
  (G.incidence * G.lapPinv * G.incidenceᵀ) e e

/-- The `m × m` matrix `Π = W^{1/2} B L⁺ Bᵀ W^{1/2}` (§3, p. 6). -/
noncomputable def projPi (G : WGraph V E) : Matrix E E ℝ :=
  G.sqrtWeightMatrix * G.incidence * G.lapPinv * G.incidenceᵀ * G.sqrtWeightMatrix

/-- The sampling probability of `Sparsify` (p. 2): `p_e` proportional to `w_e R_e`,
`p_e = w_e R_e / ∑_f w_f R_f`. -/
noncomputable def sampleProb (G : WGraph V E) (e : E) : ℝ :=
  G.w e * G.effRes e / ∑ f, G.w f * G.effRes f

/-- An outcome of `Sparsify(G, q)` is the sequence `s : Fin q → E` of the `q` edges drawn
independently with replacement; its probability is `∏_i p_{s i}`. -/
noncomputable def outcomeProb (G : WGraph V E) (q : ℕ) (s : Fin q → E) : ℝ :=
  ∏ i, G.sampleProb (s i)

/-- The number of times the edge `e` is sampled in the outcome `s`. -/
def sampleCount {q : ℕ} (s : Fin q → E) (e : E) : ℕ :=
  (Finset.univ.filter (fun i => s i = e)).card

/-- The random diagonal entry `S(e,e) = (# of times e is sampled)/(q p_e)` of eq. (3), p. 7. -/
noncomputable def sparsifyS (G : WGraph V E) (q : ℕ) (s : Fin q → E) (e : E) :
    ℝ :=
  (sampleCount s e : ℝ) / ((q : ℝ) * G.sampleProb e)

/-- The edge weights of `H = Sparsify(G, q)` on the outcome `s` (p. 2): each draw of `e` adds
weight `w_e/(q p_e)`, summed over repeated draws, i.e. `w̃_e = S(e,e) w_e` (eq. (3), p. 7). An
edge never drawn has weight `0`. -/
noncomputable def sparsifiedWeight (G : WGraph V E) (q : ℕ) (s : Fin q → E)
    (e : E) : ℝ :=
  G.sparsifyS q s e * G.w e

/-- The Laplacian `L̃ = Bᵀ W̃ B` of `H = Sparsify(G, q)` on the outcome `s` (p. 7). -/
noncomputable def sparsifiedLaplacian (G : WGraph V E) (q : ℕ) (s : Fin q → E) :
    Matrix V V ℝ :=
  G.incidenceᵀ * Matrix.diagonal (G.sparsifiedWeight q s) * G.incidence

open Classical in
/-- The probability that the outcome of `Sparsify(G, q)` satisfies the event `P`:
`∑_{s : Fin q → E} (∏_i p_{s i}) · 1[P s]`. -/
noncomputable def sparsifyProb (G : WGraph V E) (q : ℕ) (P : (Fin q → E) → Prop) : ℝ :=
  ∑ s : Fin q → E, if P s then G.outcomeProb q s else 0

end WGraph

end EffResSparsify.Sampling
