import Mathlib
import Definitions.Def_ScalarMultiRisk_dualKK

open MeasureTheory

namespace ScalarMultiRisk

/-- **The set `𝒬^e(S)`.** arXiv:1807.10694v5, Definition 4.2, p.18, with `𝒬_t` (p.11) and `𝒬^e_t`
(p.13): `𝒬^e(S) := {ℚ ∈ ℳ | (ℚ, S) ∈ 𝒬^e_0}`, i.e. the probability measures `ℚ ∼ ℙ` with
`S_s = 𝔼^ℚ[S_T | F_s]` for all `s` and `dℚ/dℙ S_T ∈ 𝕂_T⁺`.

**Formalization Note.** `𝒬_0` also requires `S_s ∈ L∞_s(ℝ^d)`, `S_{s,1} ≡ 1` and the bound
`‖S_{s,i}‖_∞ ≤ max{‖e_i‖_{𝕂_T,0}, 1}`; for `S ∈ 𝒮`, the only case the paper considers, they
hold by (4.3). The paper's `𝔼^ℚ[·|F_t]` is a `ℙ`-a.s. version (p.6); since `ℚ ∼ ℙ` it agrees
a.s. with Mathlib's `ℚ[·|F t]`, used coordinatewise. -/
def Qe {Ω : Type*} [MeasurableSpace Ω] {T d : ℕ} (A : Market Ω T d)
    (S : Fin (T + 1) → Ω → Fin d → ℝ) : Set (Measure Ω) :=
  {Q | IsProbabilityMeasure Q ∧ Q ≪ A.P ∧ A.P ≪ Q ∧
    (∀ s i, (fun ω => S s ω i) =ᵐ[A.P] Q[fun ω => S (Fin.last T) ω i | A.F s]) ∧
    (fun ω => (Q.rnDeriv A.P ω).toReal • S (Fin.last T) ω) ∈ dualKK A}

end ScalarMultiRisk
