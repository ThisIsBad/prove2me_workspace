import Mathlib
import Definitions.Def_NondualOpt_FinLaw

namespace LawLocalComp

/-- **A finite nonnegative law.**
Mahboub–Rahgoshay, *Optimal Law-Local Compression for Stochastic Loads*, STOC 2027
submission manuscript of Oct. 29, 2026 (sha256 5f71501c…aa873), §1, p.2 ("A law-local map sees one finite nonnegative rational law").

`Law` is the published `NondualOpt.FinLaw` on the half-line `[0, ∞)`: a finitely supported weight
function `w : ℝ →₀ ℝ`, nonnegative, with support in `[0, ∞)` and total mass `1`. `X.w x` is the
probability of the atom `x`.

**Formalization Note.** Laws are finitely supported, so every expectation is a finite sum over
`X.w.support`. Laws are real-valued; rationality of atoms and masses is the separate predicate
`IsRatLaw`, so that statements about outputs of arbitrary maps can range over real laws. -/
abbrev Law : Type := NondualOpt.FinLaw (Set.Ici (0 : ℝ))

end LawLocalComp
