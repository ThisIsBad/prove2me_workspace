import Mathlib
import Definitions.Def_LawLocalComp_cellMean
import Definitions.Def_LawLocalComp_lawOfW

namespace LawLocalComp

/-- **Replace every cell by its conditional mean.**
Mahboub–Rahgoshay, *Optimal Law-Local Compression for Stochastic Loads*, STOC 2027
submission manuscript of Oct. 29, 2026 (sha256 5f71501c…aa873), §3, p.5; Lemma 7.2, p.13.

`cellReplace X key` moves the mass of every atom `x` to the conditional mean of its cell `key x`.
Its law is `E[X | key X]`, with one atom per cell of positive mass (coincident means merge). -/
noncomputable def cellReplace (X : Law) (key : ℝ → ℤ) : Law :=
  lawOfW (∑ x ∈ X.w.support, Finsupp.single (cellMean X key (key x)) (X.w x))

end LawLocalComp
