import Mathlib
import Definitions.Def_GenTuranHard_Supplement_contractEdge
import Definitions.Def_PendantContraction_SubtreeOrder
import Definitions.Def_PendantContraction_Construction

set_option autoImplicit false

namespace PendantContraction

open GenTuranHard.Supplement (contractEdge)

/-- **Theorem 1.1** (Alexander M. Kramer, *Contracting a pendant edge can increase the mean
subtree order*, hexagon:2611.00151v2, Theorem 1.1, p. 1). As `t → ∞`,
`μ(G_t) − μ(G_t/vw) = −t/45 + O(1) = −n/450 + O(1)`, where `n = 10t + 1` is the order of `G_t`. The smallest `t`
with `μ(G_t) − μ(G_t/vw) < 1/3` is `t = 48`, and the smallest `t` with `μ(G_t) < μ(G_t/vw)` is `t = 63`, where
`n = 631` and `μ(G_63) − μ(G_63/vw) = −4293783638/49101085318287`.

**Formalization Note.** `t : ℕ+` is the paper's integer `t ≥ 1`. `G_t/vw` is the contraction of the edge `vw` in the
graph `G_t`, with `v` as the merged vertex. `O(1)` is one constant `C`, chosen before `t`, that bounds the error
for every `t ≥ 1`; this is equivalent to the bound for all large `t`, because finitely many `t` only enlarge `C`.
"Smallest `t`" is `IsLeast` over all `t ≥ 1`. Means are exact rational numbers. -/
theorem theorem_1_1 :
    (∃ C : ℚ, ∀ t : ℕ+,
      |meanOrder (G t) - meanOrder (contractEdge (G t) (vG t) (wG t)) - (-((t : ℚ) / 45))| ≤ C) ∧
    (∃ C : ℚ, ∀ t : ℕ+,
      |meanOrder (G t) - meanOrder (contractEdge (G t) (vG t) (wG t)) -
        (-((Nat.card (GVertex t) : ℚ) / 450))| ≤ C) ∧
    (∀ t : ℕ+, Nat.card (GVertex t) = 10 * (t : ℕ) + 1) ∧
    IsLeast {t : ℕ+ |
      meanOrder (G t) - meanOrder (contractEdge (G t) (vG t) (wG t)) < 1 / 3} 48 ∧
    IsLeast {t : ℕ+ |
      meanOrder (G t) < meanOrder (contractEdge (G t) (vG t) (wG t))} 63 ∧
    Nat.card (GVertex 63) = 631 ∧
    meanOrder (G 63) - meanOrder (contractEdge (G 63) (vG 63) (wG 63)) =
      -4293783638 / 49101085318287 := by sorry

end PendantContraction

