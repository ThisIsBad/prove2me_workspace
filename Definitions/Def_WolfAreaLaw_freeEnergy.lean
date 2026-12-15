import Mathlib
import Definitions.Def_WolfAreaLaw_entropy

namespace WolfAreaLaw

/-- **Free energy** `F(ρ) = tr[Hρ] − (1/β) S(ρ)` of a state `ρ` for the Hamiltonian `H` at inverse
temperature `β`.
Wolf–Verstraete–Hastings–Cirac, arXiv:0704.3906v2, p.2: "The thermal state ρAB corresponding to
the inverse temperature β minimizes the free energy F(ρ) = tr[Hρ] − (1/β) S(ρ)."

**Formalization Note** `tr[Hρ]` is the real part of the trace of `H * ρ` (real for Hermitian `H`
and `ρ`); `S` is the natural-log `WolfAreaLaw.entropy`. The division `S(ρ)/β` is real division;
every statement that uses `freeEnergy` assumes `0 < β`. -/
noncomputable def freeEnergy {ι : Type*} [Fintype ι] [DecidableEq ι] (β : ℝ)
    (H ρ : Matrix ι ι ℂ) : ℝ :=
  (H * ρ).trace.re - entropy ρ / β

end WolfAreaLaw
