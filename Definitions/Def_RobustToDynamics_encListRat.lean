import Mathlib
import Definitions.Def_OnlineCRS_Combine_Sym
import Definitions.Def_OnlineCRS_Combine_encRat

namespace RobustToDynamics

/-- **Encoding of a finite list of rationals (an output vector).**
Ahmadi & Günlük, *Robust-to-Dynamics Optimization*, arXiv:1805.03682v2, Theorem 2.7, p.13–14
("R-LD-LPs … can be solved": the output is an optimal solution in ℚⁿ) and p.13 (rational solutions
of linear systems and linear programs).

`encListRat l` writes each entry of `l` with `encRat`, followed by the separator `3`.

**Formalization Note.** Complexity questions are read in the standard Turing model (footnote 3,
p.5) as Mathlib's `Turing.TM2ComputableInPolyTime` over the alphabet `OnlineCRS.Combine.Sym = Fin 4`
(`0`, `1` bits, `2` separates numerator and denominator, `3` separates items). Numbers are written in
binary with the published encodings `encNat`/`encRat`/`encVec` (rationals in lowest terms), so the
length of an encoding is polynomially related to the size σ of p.13. -/
def encListRat (l : List ℚ) : List OnlineCRS.Combine.Sym :=
  l.flatMap fun q => OnlineCRS.Combine.encRat q ++ [3]

end RobustToDynamics
