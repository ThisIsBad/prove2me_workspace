import Mathlib

namespace FixedPolyominoSquare.SquareCounting

abbrev Bits := List Bool

/-- Most significant bit first; the zero code is the one-bit word `0`. -/
def bin (n : ℕ) : Bits := if n = 0 then [false] else n.bits.reverse

def bitsValue (w : Bits) : ℕ :=
  w.foldl (fun n b => 2 * n + if b then 1 else 0) 0

/-- Rejects empty words and every redundant leading-zero representation. -/
def decode (w : Bits) : Option ℕ :=
  let n := bitsValue w
  if bin n = w then some n else none

/-- A self-delimiting pair code, of length `2*|x|+1+|y|`. -/
def pairBits (x y : Bits) : Bits :=
  x.flatMap (fun b => [true, b]) ++ [false] ++ y

def beta (x : Bits) : Bits :=
  [true] ++ x ++ [true] ++ List.replicate x.length false ++ [true] ++
    List.replicate (72 * x.length + 72) false

def Eside (x : Bits) : ℕ := bitsValue (beta x)

def pU (m : ℕ) : ℕ := 8 * (m + 1)

end FixedPolyominoSquare.SquareCounting
