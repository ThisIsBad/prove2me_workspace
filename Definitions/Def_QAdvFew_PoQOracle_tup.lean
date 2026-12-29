import Mathlib
import Definitions.Def_QAlgorithms_Defs_Complexity

open QAlgorithms.Complexity

namespace QAdvFew.PoQOracle

/-- Tuple encoding of a list of bit strings as one bit string (Goldin, Lombardi, Morimae,
*Quantum Advantage has Few Complexity Implications*, arXiv:2611.05303v1, §3.2.3, p. 12 (PDF p. 14):
machines with several inputs, such as the verifier `Ver^O(x, w)` of Definition 3.2 and the verifier
`V^O` of Definition 3.8, read them as one string). Each bit `b` is written as the pair `1b` and each
component is closed by the separator `00`.

**Formalization Note** The encoding is injective on lists and self-delimiting, and its length is
`2(|u₁| + ⋯ + |u_k|) + 2k`, polynomial in the component lengths; this is the standard pairing a
Turing machine uses to receive `(x, w)` or `(x, r, m₁, …, m_j)`. -/
def tup (l : List Str) : Str :=
  l.flatMap (fun u => u.flatMap (fun b => [true, b]) ++ [false, false])

end QAdvFew.PoQOracle
