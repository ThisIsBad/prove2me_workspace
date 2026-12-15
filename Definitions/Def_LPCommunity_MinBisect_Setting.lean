import Mathlib

namespace LPCommunity.MinBisect

open Finset
open scoped Classical

/-- §2, p. 3: a bisection of `V = Fin n` (the paper's `{1, …, n}`, here 0-based) is a set
`V1` with `|V1| = n / 2`; the other side is `V1ᶜ`. -/
def IsBisection (n : ℕ) (S : Finset (Fin n)) : Prop := 2 * S.card = n

/-- `i` and `j` lie on the same side of the partition `V1, V1ᶜ`. -/
def sameSide {n : ℕ} (V1 : Finset (Fin n)) (i j : Fin n) : Prop := (i ∈ V1 ↔ j ∈ V1)

/-- Degree of `v` in `G[V1] ∪ G[V2]`: neighbours of `v` on the same side as `v`. -/
noncomputable def inDeg {n : ℕ} (G : SimpleGraph (Fin n)) (V1 : Finset (Fin n)) (v : Fin n) : ℕ :=
  (univ.filter fun u => G.Adj v u ∧ sameSide V1 v u).card

/-- Degree of `v` in `G0 = (V, E0)`, `E0 = E \ (E1 ∪ E2)`: neighbours on the other side. -/
noncomputable def outDeg {n : ℕ} (G : SimpleGraph (Fin n)) (V1 : Finset (Fin n)) (v : Fin n) : ℕ :=
  (univ.filter fun u => G.Adj v u ∧ ¬ sameSide V1 v u).card

/-- §2, p. 4: `d_in`, the minimum degree of the nodes of `G[V1] ∪ G[V2]` (`0` when `n = 0`). -/
noncomputable def dIn {n : ℕ} (G : SimpleGraph (Fin n)) (V1 : Finset (Fin n)) : ℕ :=
  if h : (univ : Finset (Fin n)).Nonempty then univ.inf' h (inDeg G V1) else 0

/-- §2, p. 4: `d_out`, the maximum degree of the nodes of `G0`. -/
noncomputable def dOut {n : ℕ} (G : SimpleGraph (Fin n)) (V1 : Finset (Fin n)) : ℕ :=
  univ.sup (outDeg G V1)

/-- §2, p. 3: the cost of the partition `S, Sᶜ`, the number of edges `(i, j)`, `i < j`,
connecting the two sets. -/
noncomputable def cutCost {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : ℕ :=
  (univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ G.Adj p.1 p.2 ∧ ¬ sameSide S p.1 p.2).card

/-- §2, p. 4: the minimum bisection problem recovers the planted bisection `V1, V1ᶜ`: every
bisection of cost at most that of `V1` is the same unordered partition, i.e. the unique optimal
solution corresponds to the planted bisection. -/
def MinBisectRecovers {n : ℕ} (G : SimpleGraph (Fin n)) (V1 : Finset (Fin n)) : Prop :=
  ∀ S : Finset (Fin n), IsBisection n S → cutCost G S ≤ cutCost G V1 → S = V1 ∨ S = V1ᶜ

/-- Number of edges `(i, j)`, `i < j`, with one endnode in `A` and one endnode in `B`
(for disjoint `A`, `B`). -/
noncomputable def edgesBetween {n : ℕ} (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) : ℕ :=
  (univ.filter fun p : Fin n × Fin n =>
    p.1 < p.2 ∧ G.Adj p.1 p.2 ∧ ((p.1 ∈ A ∧ p.2 ∈ B) ∨ (p.1 ∈ B ∧ p.2 ∈ A))).card

/-- §2.1, p. 4, with `W` the paper's `Ṽ1` (so `Ṽ2 = Wᶜ`): `U1 := V1 ∩ Ṽ1`. -/
def U1 {n : ℕ} (V1 W : Finset (Fin n)) : Finset (Fin n) := V1 ∩ W

/-- `U2 := V2 ∩ Ṽ2`. -/
def U2 {n : ℕ} (V1 W : Finset (Fin n)) : Finset (Fin n) := V1ᶜ \ W

/-- `W1 := V1 ∩ Ṽ2`. -/
def W1 {n : ℕ} (V1 W : Finset (Fin n)) : Finset (Fin n) := V1 \ W

/-- `W2 := V2 ∩ Ṽ1`. -/
def W2 {n : ℕ} (V1 W : Finset (Fin n)) : Finset (Fin n) := V1ᶜ ∩ W

/-- §2.1, p. 5: `|R| = |R1| + |R2|`, `R1` the edges between `U1` and `W2`, `R2` between `W1`
and `U2`. -/
noncomputable def Rcard {n : ℕ} (G : SimpleGraph (Fin n)) (V1 W : Finset (Fin n)) : ℕ :=
  edgesBetween G (U1 V1 W) (W2 V1 W) + edgesBetween G (W1 V1 W) (U2 V1 W)

/-- §2.1, p. 5: `|S| = |S1| + |S2|`, `S1` the edges between `U1` and `W1`, `S2` between `U2`
and `W2`. -/
noncomputable def Scard {n : ℕ} (G : SimpleGraph (Fin n)) (V1 W : Finset (Fin n)) : ℕ :=
  edgesBetween G (U1 V1 W) (W1 V1 W) + edgesBetween G (U2 V1 W) (W2 V1 W)

/-- §2.1, p. 5: `|T| = |T1| + |T2|`, `T1` the edges between `U1` and `U2`, `T2` between `W1`
and `W2`. -/
noncomputable def Tcard {n : ℕ} (G : SimpleGraph (Fin n)) (V1 W : Finset (Fin n)) : ℕ :=
  edgesBetween G (U1 V1 W) (U2 V1 W) + edgesBetween G (W1 V1 W) (W2 V1 W)

end LPCommunity.MinBisect
