import Mathlib

set_option autoImplicit false

open scoped Classical

noncomputable section

namespace SmallSecretLWE.Classical

/-!
# Directed multigraphs: degrees, the out-degree law ν, random walks, good walks, colorings

Agrawal, Bagchi, Kumar, *Algorithms for Sparse LWE and LPN with Small Secrets*, STOC 2027
submission (manuscript sha256 8d93a268…): §4 preamble, p. 14; Definitions 4.4, 4.5, p. 15;
Definition 4.7, p. 16; Definitions 4.10, 4.12, p. 17.

* A directed multigraph is a finite vertex type `V`, a finite type `E` of edge occurrences and
  maps `src`, `tgt : E → V`. Parallel edges are allowed; a simple digraph `E ⊆ V × V` is the
  case where `e ↦ (src e, tgt e)` is injective.
* `outDeg v`, `inDeg v` count edge occurrences. `nu v = out-deg(v)/|E|` is the law `ν(v) ∝
  out-deg(v)` of Definition 4.4 (a law when `|E| > 0`). `avgDeg = |E|/|V|` is `Δ`.
* A walk of length `T` from `w₀` is a list of edges `p : Fin T → E` with `src (p i) = w_i`,
  where `w_0 = w₀` and `w_{i+1} = tgt (p i)` (`walkVtx`): walks follow edge directions.
* `walkProb w₀ p` is the probability of the edge sequence `p` under `walk^T_{w₀}` (Definition
  4.5: each step takes a uniformly random outgoing edge occurrence), i.e.
  `∏_i 1/out-deg(w_i)` for a walk and `0` otherwise. From a vertex without outgoing edges no
  step is possible and the mass is lost: `walk^T` is a sub-probability law.
* Definition 4.7: `v` is bad if `out-deg(v) < 3Δ/16`; `Bad(W) = #{0 ≤ i < T : w_i bad}`;
  `W` is good if `Bad(W) < T/4`.
* Definition 4.10: a coloring `Γ : E → [m]` (here `Fin m`) is `t`-deficient if every vertex has
  at most `t` outgoing and at most `t` incoming edge occurrences of every color.
* Definition 4.12: `Single(S)` is the set of colors occurring exactly once in the multiset `S`
  of edges; `walkEdges p` is the multiset of the edges of a walk, and `W₁ ⊔ W₂` is the sum of
  two such multisets.
-/

/-- A directed multigraph on vertices `V` with edge occurrences `E`. -/
structure MultiDigraph (V E : Type*) where
  /-- The tail of an edge. -/
  src : E → V
  /-- The head of an edge. -/
  tgt : E → V

namespace MultiDigraph

variable {V E : Type*} [Fintype V] [Fintype E]

/-- The out-degree: the number of edge occurrences leaving `v`. -/
def outDeg (G : MultiDigraph V E) (v : V) : ℕ := (Finset.univ.filter fun e => G.src e = v).card

/-- The in-degree: the number of edge occurrences entering `v`. -/
def inDeg (G : MultiDigraph V E) (v : V) : ℕ := (Finset.univ.filter fun e => G.tgt e = v).card

/-- The out-degree law `ν(v) = out-deg(v)/|E|` (Definition 4.4). -/
def nu (G : MultiDigraph V E) (v : V) : ℝ := (G.outDeg v : ℝ) / (Fintype.card E : ℝ)

/-- The average out-degree `Δ = |E|/|V|`. -/
def avgDeg (_G : MultiDigraph V E) : ℝ := (Fintype.card E : ℝ) / (Fintype.card V : ℝ)

/-- The vertices `w_0, …, w_T` visited by the edge sequence `p` started at `w₀`:
`w_0 = w₀`, `w_{i+1} = tgt (p i)`. -/
def walkVtx (G : MultiDigraph V E) (w₀ : V) {T : ℕ} (p : Fin T → E) : Fin (T + 1) → V :=
  Fin.cons w₀ fun i => G.tgt (p i)

/-- `p` is a walk of length `T` from `w₀`: each edge leaves the current vertex. -/
def IsWalk (G : MultiDigraph V E) (w₀ : V) {T : ℕ} (p : Fin T → E) : Prop :=
  ∀ i : Fin T, G.src (p i) = G.walkVtx w₀ p i.castSucc

/-- The probability of the edge sequence `p` under `walk^T_{w₀}` (Definition 4.5). -/
def walkProb (G : MultiDigraph V E) (w₀ : V) {T : ℕ} (p : Fin T → E) : ℝ :=
  if G.IsWalk w₀ p then ∏ i, 1 / (G.outDeg (G.src (p i)) : ℝ) else 0

/-- A bad vertex: `out-deg(v) < 3Δ/16` (Definition 4.7). -/
def IsBad (G : MultiDigraph V E) (v : V) : Prop := (G.outDeg v : ℝ) < 3 * G.avgDeg / 16

/-- `Bad(W) = #{0 ≤ i < T : w_i is bad}` (Definition 4.7). -/
def badCount (G : MultiDigraph V E) (w₀ : V) {T : ℕ} (p : Fin T → E) : ℕ :=
  (Finset.univ.filter fun i : Fin T => G.IsBad (G.walkVtx w₀ p i.castSucc)).card

/-- A good walk: `Bad(W) < T/4` (Definition 4.7). -/
def IsGood (G : MultiDigraph V E) (w₀ : V) {T : ℕ} (p : Fin T → E) : Prop :=
  (G.badCount w₀ p : ℝ) < (T : ℝ) / 4

/-- `Γ` is a `t`-deficient edge coloring (Definition 4.10). -/
def IsDeficient (G : MultiDigraph V E) {m : ℕ} (Γ : E → Fin m) (t : ℕ) : Prop :=
  ∀ (v : V) (a : Fin m),
    (Finset.univ.filter fun e => G.src e = v ∧ Γ e = a).card ≤ t ∧
    (Finset.univ.filter fun e => G.tgt e = v ∧ Γ e = a).card ≤ t

end MultiDigraph

/-- The multiset of the edges of an edge sequence. -/
def walkEdges {E : Type*} {T : ℕ} (p : Fin T → E) : Multiset E :=
  Multiset.map p Finset.univ.val

/-- `Single(S)`: the colors occurring exactly once in the multiset `S` of edges
(Definition 4.12). -/
def single {E : Type*} {m : ℕ} (Γ : E → Fin m) (S : Multiset E) : Finset (Fin m) :=
  Finset.univ.filter fun a => (S.map Γ).count a = 1

end SmallSecretLWE.Classical
