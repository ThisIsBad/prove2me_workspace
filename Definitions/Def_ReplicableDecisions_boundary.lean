import Mathlib

namespace ReplicableDecisions

/-- **The closed neighborhood** `N_G[P]`. Chen, *Replicable Decisions in Finite Experiments*, STOC
2027 submission (sha256 52d181db…), §2 "Selectors", p.9 (PDF p.11). -/
def closedNbhd {ι : Type*} (G : SimpleGraph ι) (i : ι) : Set ι :=
  {j | j = i ∨ G.Adj i j}

/-- **The boundary of a selector,** `∂_G f = {P : there is Q ∈ N_G[P] with f(Q) ≠ f(P)}`, for a
selector `f : P → Y`. Chen, STOC 2027 submission (sha256 52d181db…), §2, p.9 (PDF p.11). -/
def boundary {ι : Type*} {Y : Type*} (G : SimpleGraph ι) (f : ι → Y) : Set ι :=
  {i | ∃ j ∈ closedNbhd G i, f j ≠ f i}

/-- **The bad set,** `B_G(f) = ∂_G f ∪ {P : f(P) ∉ Γ(P)}`. Chen, STOC 2027 submission
(sha256 52d181db…), §2, p.9 (PDF p.11). -/
def badSet {ι : Type*} {Y : Type*} (G : SimpleGraph ι) (Γ : ι → Set Y) (f : ι → Y) : Set ι :=
  boundary G f ∪ {i | f i ∉ Γ i}

/-- **Everywhere-correct selectors:** `f(P) ∈ Γ(P)` for every `P`. Chen, STOC 2027 submission
(sha256 52d181db…), §2, p.9 (PDF p.11). -/
def EverywhereCorrect {ι : Type*} {Y : Type*} (Γ : ι → Set Y) (f : ι → Y) : Prop :=
  ∀ i, f i ∈ Γ i

/-- **Neighborhood-correct selectors,** (2.1): `f(Q) ∈ Γ(P)` for `P ∈ P`, `Q ∈ N_G[P]`. Chen, STOC
2027 submission (sha256 52d181db…), §2, (2.1), p.9 (PDF p.11). -/
def NeighborhoodCorrect {ι : Type*} {Y : Type*} (G : SimpleGraph ι) (Γ : ι → Set Y) (f : ι → Y) :
    Prop :=
  ∀ i, ∀ j ∈ closedNbhd G i, f j ∈ Γ i

end ReplicableDecisions
