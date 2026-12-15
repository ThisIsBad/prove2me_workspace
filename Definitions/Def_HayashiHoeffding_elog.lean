import Mathlib

namespace HayashiHoeffding

/-- The natural logarithm of a real number with values in the extended reals: `log x` for
`x > 0`, and `−∞` for `x ≤ 0`.

Hayashi, arXiv:quant-ph/0611013v2, p.3: the logarithms in `B(r|ρ‖σ)` and in
`φ(s|ρ‖σ) = log Tr ρ^{1−s} σ^s`, where a vanishing error probability or trace has logarithm
`−∞`.

**Formalization Note.** Mathlib's `Real.log 0 = 0` would turn a zero error probability into a
zero exponent; `elog 0 = ⊥` keeps the paper's value `−log 0 = +∞`. Only applied to
probabilities and traces of positive operators, which are `≥ 0`. -/
noncomputable def elog (x : ℝ) : EReal :=
  if 0 < x then (Real.log x : EReal) else ⊥

end HayashiHoeffding
