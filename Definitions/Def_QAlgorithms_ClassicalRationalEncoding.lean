import Definitions.Def_QAlgorithms_ClassicalBinaryEncoding

namespace QAlgorithms.LocalHamiltonian
open QAlgorithms.Complexity

/-- An integer: a sign bit, then the absolute value in self-delimiting binary. -/
def encInt (z : ℤ) : Str :=
  (if z < 0 then [true] else [false]) ++ encBin z.natAbs

/-- A rational number: numerator, then denominator. -/
def encRat (q : ℚ) : Str :=
  encInt q.num ++ encBin q.den

end QAlgorithms.LocalHamiltonian
