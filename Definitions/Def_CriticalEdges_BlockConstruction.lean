import Mathlib
import Definitions.Def_CriticalEdges_Setting

open Filter Topology

namespace CriticalEdges

/-!
# Block constructions and their minimum asymptotic critical density

Pongrácz, *Critical edges in labelled complete graphs*, hexagon:2611.00254v1, Section 17, pp. 52–53 and 55 (also used for the construction of Section 2, p. 6).

**Formalization Note.** A block construction is a symmetric label matrix `L` together with a vector `a`
of block masses. Its finite blow-ups have `n i` vertices in block `i`, and every edge between blocks
`i` and `j` (inside a block when `i = j`) has label `L i j`. The minimum asymptotic critical density
is the limit of the normalized minimum over perfect matchings, along every sequence of finite
blow-ups with `2M` vertices whose block proportions converge to `a`. This is the finite notion used in
the paper; it identifies the value with `1 - max Q` over the matching-flow polytope (pp. 53 and 55).
-/

/-- A symmetric matrix of labels in `{1, …, ℓ}` indexed by the blocks; diagonal entries are the labels
inside a block (p. 52). -/
structure LabelMatrix (ι : Type*) (ℓ : ℕ) where
  /-- the label between two blocks -/
  entry : ι → ι → LabelSet ℓ
  /-- the matrix is symmetric -/
  symm : ∀ i j, entry i j = entry j i

variable {ι : Type*} {ℓ : ℕ}

/-- The labeling of the finite blow-up with `n i` vertices in block `i`: the edge between a vertex of
block `i` and a vertex of block `j` has label `L i j`. -/
def blockLabeling (L : LabelMatrix ι ℓ) (n : ι → ℕ) :
    SimpleGraph.TopEdgeLabeling (Σ i, Fin (n i)) (LabelSet ℓ) :=
  SimpleGraph.EdgeLabeling.mk (fun u v _ => L.entry u.1 v.1) (fun u v _ => L.symm v.1 u.1)

/-- `d` is the minimum asymptotic critical density of the block construction with label matrix `L` and
masses `a`: `a` is a nonnegative vector of total mass one and, for every sequence of block sizes
`n M` with `2M` vertices in total and proportions `n M i / (2M) → a i`, the least number of critical
edges over perfect matchings divided by `binom(2M, 2)` tends to `d`. -/
def HasMinCriticalDensity [Fintype ι] (L : LabelMatrix ι ℓ) (a : ι → ℝ) (d : ℝ) : Prop :=
  (∀ i, 0 ≤ a i) ∧ ∑ i, a i = 1 ∧
    ∀ n : ℕ → ι → ℕ, (∀ M, ∑ i, n M i = 2 * M) →
      (∀ i, Tendsto (fun M : ℕ => (n M i : ℝ) / (2 * (M : ℝ))) atTop (𝓝 (a i))) →
      Tendsto (fun M : ℕ => (minCriticalPerfect (blockLabeling L (n M)) : ℝ) /
        ((2 * M).choose 2 : ℝ)) atTop (𝓝 d)

end CriticalEdges
