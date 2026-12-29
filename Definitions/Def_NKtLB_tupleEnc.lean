import Mathlib
import Definitions.Def_NKtLB_dbl

namespace NKtLB

/-- **Encoding of a tuple of strings** as one string: each component bit-doubled and followed by the
separator `01`. Used for the inputs `(1^n, 1^m, 1^k, x, z)` of the machines of Lemma 31 and
`(1^n, u)` of Lemma 101, and for distinguishers reading `(s, y)` (Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026), Lemma 31, pp.26–27;
Lemma 101, p.68; Corollary 104, p.70).

**Formalization Note.** The paper leaves the encoding of tuples implicit ("our results are robust
with respect to encoding choices", p.22). This one is uniquely decodable and has linear length. -/
def tupleEnc (l : List (List Bool)) : List Bool := l.flatMap (fun s => dbl s ++ [false, true])

end NKtLB
