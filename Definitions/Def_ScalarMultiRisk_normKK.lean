import Mathlib
import Definitions.Def_ScalarMultiRisk_Market
import Definitions.Def_QKPSDP_e1

open MeasureTheory

namespace ScalarMultiRisk

/-- **The norm `‖e_i‖_{𝕂_T,0}`.** arXiv:1807.10694v5, (3.3), p.9:
`‖X‖_{𝕂_t,s} := ess inf{c ∈ L∞_s(ℝ) | c e₁ ≥_{𝕂_t} X ≥_{𝕂_t} −c e₁}`, used in (4.3) and in `𝒬_t`
(p.11) only for `X = e_i`, `t = T`, `s = 0`.

**Formalization Note.** `𝕂_T = L∞_T(K_T)` and `F₀` is trivial, so `c` is a real constant and
the essential infimum is the real infimum of those `c` with `c e₁ − e_i ∈ K_T` a.s. and
`e_i + c e₁ ∈ K_T` a.s. Under `StandingAssumptions` this set is nonempty (`e₁ ∈ int K̄`) and
contained in `[0, ∞)` (`−e₁ ∈ K_T` a.s. would contradict the finiteness of `ρ_T` by
`𝕂_T`-compatibility and cash invariance), so the junk values of the real `sInf` do not occur. -/
noncomputable def normKK {Ω : Type*} [MeasurableSpace Ω] {T d : ℕ} [NeZero d]
    (A : Market Ω T d) (i : Fin d) : ℝ :=
  sInf {c : ℝ | (∀ᵐ ω ∂A.P, c • QKPSDP.e1 d - Pi.single i 1 ∈ A.K (Fin.last T) ω) ∧
    ∀ᵐ ω ∂A.P, Pi.single i 1 + c • QKPSDP.e1 d ∈ A.K (Fin.last T) ω}

end ScalarMultiRisk
