import Mathlib
import Definitions.Def_MultiSelectPandora_Inst

namespace MultiSelectPandora

/-- **The reservation value `σ_i`.** Beyhaghi–Han–Luqman manuscript, §2.3, p.6 (PDF p.7): "the solution of
`E[(v_i − σ_i)_+] = c_i`".

**Formalization Note.** The solution is not unique when `c_i = 0`: every `σ` at or above the largest value of positive
probability solves the equation. This is the **least** solution, as an `sInf`. For a valid instance the solution set is
nonempty, closed and bounded below, so `sInf` is its minimum (verification file), and `sInf`'s junk value is never met.
`σ_i` can be negative: p.31 (PDF p.32) "if `c_i > E[v_i]`, then `σ_i = E[v_i] − c_i < 0`". -/
noncomputable def resv (I : Inst) (i : Fin I.n) : ℝ :=
  sInf {σ : ℝ | ∑ j, I.prob i j * max (I.val i j - σ) 0 = I.c i}

end MultiSelectPandora
