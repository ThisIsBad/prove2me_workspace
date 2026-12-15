import Mathlib
import Definitions.Def_LosslessQLTC_Link

namespace LosslessQLTC

variable {k : ℕ}

/-- One iteration of Algorithm 1 (arXiv:2610.00525, held version, sha256 d61f0ed9…, p.41) on
`f ∈ C^i(X)`, `i = q + 1`: for some `v ∈ V_0` and `h ∈ C^{i−2}(Lk(v))` with
`∥f + δ(ι_v h)∥ < ∥f∥`, replace `f` by `f + δ(ι_v h)`. Here `h` lies at link index `j = i − 1 = q`.
The algorithm is nondeterministic in the choice of `v` and `h`. -/
def GreedyStep (X : SquareComplex k) (q : ℕ) (f g : Level X (q + 1) → ZMod 2) : Prop :=
  ∃ (v : X.Vtx) (h : LinkCochain X v q), X.type v = ∅ ∧
    g = f + delta X q (iota X v h q) ∧ normC X g < normC X f

/-- `GreedyRun X q n f g`: a run of Algorithm 1 from `f` reaches `g` in exactly `n` iterations. -/
inductive GreedyRun (X : SquareComplex k) (q : ℕ) :
    ℕ → (Level X (q + 1) → ZMod 2) → (Level X (q + 1) → ZMod 2) → Prop
  | refl (f) : GreedyRun X q 0 f f
  | step {n f g g'} : GreedyRun X q n f g → GreedyStep X q g g' → GreedyRun X q (n + 1) f g'

end LosslessQLTC
