import Mathlib

namespace StochAutoreg

/-- A **stochastic next-token generator** `g : Σ⋆ → Δ(Σ)` on the binary alphabet `Σ = {0,1}`.
Doron-Arad–Mehalel–Mossel, *Stochastic Autoregressive Learning*, arXiv:2608.07224, §1.1, p.2.

**Formalization Note.** A prompt or state in `Σ⋆` is a `List Bool`, oldest token first, with `true`
for the token `1`. A law on `{0,1}` is represented by its mass at `1`, so `g s` is the paper's
one-step probability `p_g(s) = g(s)(1)`. -/
abbrev Generator : Type := List Bool → unitInterval

end StochAutoreg
