import Mathlib

namespace WolfAreaLaw

/-- **Von Neumann entropy in nats**, `S(ρ) = −tr[ρ log ρ]`.
Wolf–Verstraete–Hastings–Cirac, *Area laws in quantum systems: mutual information and
correlations*, arXiv:0704.3906v2, p.2: "In the quantum case the ρ's become density operators (and
their partial traces) and H has to be replaced by the von Neumann entropy S(ρ) = −tr[ρ log ρ]."

Computed as `−Re tr f(ρ)` for `f(x) = x log x`, applied to `ρ` by the continuous functional
calculus (the real function applied to the eigenvalues of a Hermitian `ρ`).

**Formalization Note** The logarithm is the natural one (`Real.log`): the paper's thermal state
`e^{−βH}/tr e^{−βH}` and free energy `F = tr[Hρ] − S/β` fix this base. `0 log 0 = 0` because
`Real.log 0 = 0`. On a non-Hermitian matrix `cfc` returns `0`, so the value is the junk `0`;
every statement applies it to a density matrix. -/
noncomputable def entropy {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) : ℝ :=
  -(cfc (fun x : ℝ => x * Real.log x) ρ).trace.re

end WolfAreaLaw
