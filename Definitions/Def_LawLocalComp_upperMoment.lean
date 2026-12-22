import Mathlib
import Definitions.Def_LawLocalComp_Law

namespace LawLocalComp

/-- **The upper moment `E[Y 1{Y > t}]`.**
Mahboub–Rahgoshay, *Optimal Law-Local Compression for Stochastic Loads*, STOC 2027
submission manuscript of Oct. 29, 2026 (sha256 5f71501c…aa873), (6), p.4, and Lemmas 4.1–4.3, pp.6–7.

`upperMoment Y t = ∑_{y > t} y · P(Y = y)`. -/
noncomputable def upperMoment (Y : Law) (t : ℝ) : ℝ := ∑ y ∈ Y.w.support with t < y, Y.w y * y

end LawLocalComp
