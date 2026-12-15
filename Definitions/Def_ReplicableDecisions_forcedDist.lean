import Mathlib

namespace ReplicableDecisions

/-- **Forced classes.** Chen, *Replicable Decisions in Finite Experiments*, STOC 2027 submission
(sha256 52d181db…), §2 "Binary decisions", p.9 (PDF p.11): `A_i = {P : Γ(P) = {i}}`.

**Formalization Note.** With `Y = Bool`, the page's `0` is `false` and `1` is `true`; the definition
is stated for any output type. -/
def forcedClass {ι : Type*} {Y : Type*} (Γ : ι → Set Y) (y : Y) : Set ι :=
  {i | Γ i = {y}}

/-- **Graph distance between forced classes,** `dist_G(A_{y₀}, A_{y₁})`. Chen, STOC 2027 submission
(sha256 52d181db…), §2, p.9 (PDF p.11): "the number of edges in a shortest path between the classes,
with value +∞ if a class is empty or no such path exists."

**Formalization Note.** `SimpleGraph.edist` is `ℕ∞`-valued and `⊤` on disconnected pairs; an empty
infimum is `⊤`. -/
noncomputable def forcedDist {ι : Type*} {Y : Type*} (G : SimpleGraph ι) (Γ : ι → Set Y)
    (y₀ y₁ : Y) : ℕ∞ :=
  ⨅ a ∈ forcedClass Γ y₀, ⨅ b ∈ forcedClass Γ y₁, G.edist a b

/-- **Breadth-first layer** `d(P) = dist_G(A₀, P)`. Chen, STOC 2027 submission (sha256 52d181db…),
proof of Theorem 3.2, p.11 (PDF p.13): "using d(P) = ∞ in components not meeting A0". -/
noncomputable def layerDist {ι : Type*} (G : SimpleGraph ι) (Γ : ι → Set Bool) (i : ι) : ℕ∞ :=
  ⨅ a ∈ forcedClass Γ false, G.edist a i

end ReplicableDecisions
