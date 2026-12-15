import Mathlib
import Definitions.Def_StochAutoreg_Generator
import Definitions.Def_StochAutoreg_root
import Definitions.Def_StochAutoreg_clampI

namespace StochAutoreg

/-- The completion of Lemma 6.1's proof: the prescribed law `π j z` at `r_j z` for `|z| < M`, `p_g(b_j) = 0`, and
`p_g(s) = 1/2` at every other state. Doron-Arad–Mehalel–Mossel, *Stochastic Autoregressive Learning*, arXiv:2608.07224, Lemma 6.1 (proof), p.12.

**Formalization Note.** The pair `(j, z)` with `s = r_j z`, `|z| < M` is picked by choice; for an
`IsPlacement` it is unique (verification file), which is the only case used. -/
noncomputable def isolate {ι : Type} (M : ℕ) (b : ι → List Bool) (π : ι → List Bool → unitInterval) :
    Generator := by
  classical
  exact fun s =>
    if h : ∃ p : ι × List Bool, s = root b p.1 ++ p.2 ∧ p.2.length < M then
      π h.choose.1 h.choose.2
    else if ∃ j, s = b j then 0 else clampI (1 / 2)

end StochAutoreg
