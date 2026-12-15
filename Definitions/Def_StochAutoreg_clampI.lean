import Mathlib

namespace StochAutoreg

/-- The real number `r` projected into `[0,1]`.

**Formalization Note.** Used only to give the probabilities of the families of Doron-Arad–Mehalel–Mossel, *Stochastic Autoregressive Learning*, arXiv:2608.07224, §7, pp.15–16, the type
`unitInterval`. Under `StochAutoreg.AmpData` every such value lies in `[0,1]` already (verification file),
so the projection changes nothing where it is used. -/
noncomputable def clampI (r : ℝ) : unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one r

end StochAutoreg
