import Mathlib
import Definitions.Def_NKtLB_dbl

namespace NKtLB

/-- **The instance `(x, 1^s)` of MnKtP as a string** (Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026), p.12): `x` bit-doubled, then `01`, then
`1^s`.

**Formalization Note.** The paper does not fix the pairing; this one follows its own program format
(`s_α 01 …`, p.21), is injective and has length `2|x| + 2 + s`. -/
def pairEnc (x : List Bool) (s : ℕ) : List Bool := dbl x ++ [false, true] ++ List.replicate s true

end NKtLB
