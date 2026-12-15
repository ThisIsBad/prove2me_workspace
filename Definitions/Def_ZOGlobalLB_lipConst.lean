import Mathlib

open scoped ENNReal

namespace ZOGlobalLB

/-- **Global Lipschitz constant** `Lip(f)`.
Xia, Yuan, *On Global Joint Lower Bounds in Zeroth-Order Nonconvex Optimization*,
arXiv:2610.19652, Section 2, p.4: "Here Lip denotes the global Lipschitz constant", used in the
class (2) for `Lip(∇f)` and `Lip(f_ξ)`, and throughout the appendices (e.g. (36), Theorem D.1).

`lipConst f = sup_{x ≠ y} d(f x, f y) / d(x, y)`, the smallest `K` with
`d(f x, f y) ≤ K d(x, y)` for all `x, y`.

**Formalization Note.** The value lies in `ℝ≥0∞`: it is `⊤` exactly when `f` is not Lipschitz, so
a bound `lipConst f ≤ ENNReal.ofReal K` says that `f` is `K`-Lipschitz, with no junk value of a
real supremum of an unbounded set. On a one-point (or empty) domain the supremum is empty and the
value is `0`. -/
noncomputable def lipConst {α β : Type*} [EMetricSpace α] [PseudoEMetricSpace β] (f : α → β) :
    ℝ≥0∞ :=
  ⨆ (x : α) (y : α) (_ : x ≠ y), edist (f x) (f y) / edist x y

end ZOGlobalLB
