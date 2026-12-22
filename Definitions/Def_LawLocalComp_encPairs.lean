import Mathlib
import Definitions.Def_OnlineCRS_Combine_Sym
import Definitions.Def_RobustToDynamics_encListRat

namespace LawLocalComp

/-- **Machine encoding of a law given as a list of (atom, mass) pairs.**
Mahboub–Rahgoshay, *Optimal Law-Local Compression for Stochastic Loads*, STOC 2027
submission manuscript of Oct. 29, 2026 (sha256 5f71501c…aa873), Theorem 1.1, p.2 ("polynomial in input bits"); Lemma 3.1, p.5 (rational cuts, splits and means).

A list `[(x₁, m₁), …, (x_k, m_k)]` of rationals is written as `x₁, m₁, …, x_k, m_k`, each in binary by
the published `RobustToDynamics.encListRat` (reduced numerator, separator `2`, denominator, item
separator `3`).

**Formalization Note.** Polynomial time is read in Mathlib's Turing-machine model
`Turing.TM2ComputableInPolyTime` over the alphabet `OnlineCRS.Combine.Sym = Fin 4`. Rationals are
binary and in lowest terms, so the encoding length is the usual bit size. -/
def encPairs (l : List (ℚ × ℚ)) : List OnlineCRS.Combine.Sym :=
  RobustToDynamics.encListRat (l.flatMap fun z => [z.1, z.2])

end LawLocalComp
