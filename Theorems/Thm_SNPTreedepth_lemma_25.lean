import Mathlib
import Definitions.Def_SNPTreedepth_Structure
import Definitions.Def_SNPTreedepth_treedepth
import Definitions.Def_SNPTreedepth_ptype

set_option autoImplicit false

namespace SNPTreedepth

/-- **Lemma 25** (Depian, Ganian, Greilhuber, Gründel, Wietheger, *A Uniform Algorithm for Strict NP on
Bounded-Treedepth Structures*, STOC 2027 submission (manuscript sha256 98e4e1a9…), p.23 (PDF p.24)): "Let R be a relational structure with treedepth
decomposition T of height h, p a positive integer, and μ = (ϱ₁, …, ϱ_z) be the p-route pattern of z
elements of R with p ≥ z · h. Then the realizing vertices of μ exist and are unique, and the p-route
pattern of the realizing vertices of μ is again μ. Moreover, every entry (t, i) in the p-route of a
realizing vertex satisfies i ≤ p."

**Formalization Note** `μ` is the `p`-route pattern of a tuple `v` of `z` elements; realizing
vertices are tuples `w` with `rt(w_m) = ϱ_m` for every `m` (Definition 24). `R` has a finite
non-empty domain with a total order. -/
theorem lemma_25 {σ : Signature} {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]
    (R : Structure σ V) (T : RootedForest V) (hT : IsTDDecomp R T) (p : ℕ) (hp : 1 ≤ p) {z : ℕ}
    (v : Fin z → V) (hz : z * T.height ≤ p) :
    (∃! w : Fin z → V, IsRealizing R T p (pattern R T p v) w) ∧
    ∀ w : Fin z → V, IsRealizing R T p (pattern R T p v) w →
      pattern R T p w = pattern R T p v ∧ ∀ m, ∀ e ∈ route R T p (w m), e.2 ≤ p := by sorry

end SNPTreedepth

