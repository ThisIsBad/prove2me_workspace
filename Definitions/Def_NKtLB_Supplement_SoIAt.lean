import Mathlib
import Definitions.Def_NKtLB_toEReal
import Definitions.Def_NKtLB_tupleEnc

namespace NKtLB.Supplement

/-- **Symmetry of information at length `n` with error `e`** (Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026), §1.1.1, p.5): "We say that SoI
holds for nKt with error `e(n)` if, for all `x, y ∈ {0,1}^n`, `nKt(x, y) ≥ nKt(x) + nKt(y | x) − e(n)`.
… We use the analogous terminology for rnKt and pnKt."

For a measure `μ` (a function of a string and a conditional string): for all `x, y` of length `n`,
`μ(x, y) ≥ μ(x) + μ(y | x) − e`, where `μ(x, y)` is `μ` of the encoded pair `tupleEnc [x, y]` with
empty conditional and `μ(y | x)` has conditional string `x`.

**Formalization Note.** Values compared in `EReal` through `toEReal` (`⊤ − e = ⊤`). The pair
`(x, y)` is encoded with the base `tupleEnc` (the paper leaves the pairing implicit, p.22: "robust
with respect to encoding choices"). -/
def SoIAt (mu : List Bool → List Bool → ℕ∞) (n : ℕ) (e : ℝ) : Prop :=
  ∀ x y : List Bool, x.length = n → y.length = n →
    toEReal (mu x []) + toEReal (mu y x) - (e : EReal) ≤ toEReal (mu (tupleEnc [x, y]) [])

end NKtLB.Supplement
