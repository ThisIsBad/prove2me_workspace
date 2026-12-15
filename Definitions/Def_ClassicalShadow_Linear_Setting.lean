import Mathlib
import Definitions.Def_WildeQIT_IsDensityOperator
import Definitions.Def_WildeQIT_FinDist

open scoped ComplexOrder Matrix
open Classical

namespace ClassicalShadow.Linear

/-- Computational-basis labels `b ∈ {0,1}ⁿ`. -/
abbrev Bits (n : ℕ) := Fin n → Fin 2

/-- Operators on `n` qubits: `2ⁿ × 2ⁿ` complex matrices indexed by `{0,1}ⁿ`. -/
abbrev Op (n : ℕ) := Matrix (Bits n) (Bits n) ℂ

/-- Definition 1 (measurement primitive): a finite ensemble `𝒰` of unitaries `U i`, drawn with
probability `w.prob i`. -/
structure Primitive (n : ℕ) (ι : Type) [Fintype ι] where
  /-- the sampling weights of the ensemble -/
  w : WildeQIT.FinDist ι
  /-- the unitaries of the ensemble -/
  U : ι → Matrix.unitaryGroup (Bits n) ℂ

variable {n : ℕ} {ι : Type} [Fintype ι]

/-- The matrix of the `i`-th unitary. -/
def Primitive.mat (E : Primitive n ι) (i : ι) : Op n := (E.U i : Op n)

/-- The projector `|b⟩⟨b|`. -/
def proj (b : Bits n) : Op n := Matrix.single b b 1

/-- The diagonal entry `⟨b|U_i X U_i†|b⟩`. -/
def diagEntry (E : Primitive n ι) (i : ι) (X : Op n) (b : Bits n) : ℂ :=
  (E.mat i * X * star (E.mat i)) b b

/-- The rotated projector `U_i†|b⟩⟨b|U_i`. -/
def rotProj (E : Primitive n ι) (i : ι) (b : Bits n) : Op n :=
  star (E.mat i) * proj b * E.mat i

/-- Definition 1, tomographic completeness: for any two distinct states `σ ≠ ρ` there are a
unitary of the ensemble (a positive-weight index `i`) and a label `b` with
`⟨b|U_i σ U_i†|b⟩ ≠ ⟨b|U_i ρ U_i†|b⟩`. -/
def TomographicallyComplete (E : Primitive n ι) : Prop :=
  ∀ σ ρ : Op n, WildeQIT.IsDensityOperator σ → WildeQIT.IsDensityOperator ρ → σ ≠ ρ →
    ∃ i, 0 < E.w.prob i ∧ ∃ b, diagEntry E i σ b ≠ diagEntry E i ρ b

/-- The linear functional `X ↦ ⟨b|U_i X U_i†|b⟩`. -/
noncomputable def diagFunctional (E : Primitive n ι) (i : ι) (b : Bits n) : Op n →ₗ[ℂ] ℂ :=
  (Matrix.entryLinearMap ℂ ℂ b b).comp
    ((LinearMap.mulRight ℂ (star (E.mat i))).comp (LinearMap.mulLeft ℂ (E.mat i)))

/-- (S2): the measurement channel
`M(X) = E_{U∼𝒰} Σ_b ⟨b|U X U†|b⟩ U†|b⟩⟨b|U = Σ_i w_i Σ_b ⟨b|U_i X U_i†|b⟩ U_i†|b⟩⟨b|U_i`,
as a `ℂ`-linear endomorphism of the operator space. -/
noncomputable def measChannel (E : Primitive n ι) : Module.End ℂ (Op n) :=
  ∑ i, ∑ b, ((E.w.prob i : ℂ) • (diagFunctional E i b).smulRight (rotProj E i b))

/-- `M⁻¹`. This is `Ring.inverse`, which is the inverse of `M` when `M` is a unit (the case under
tomographic completeness) and `0` otherwise. -/
noncomputable def measChannelInv (E : Primitive n ι) : Module.End ℂ (Op n) :=
  Ring.inverse (measChannel E)

/-- (S3): the classical shadow `ρ̂ = M⁻¹(U_i†|b⟩⟨b|U_i)` of the outcome `ω = (i, b)`. -/
noncomputable def shadow (E : Primitive n ι) (ω : ι × Bits n) : Op n :=
  measChannelInv E (rotProj E ω.1 ω.2)

/-- (S1) with `U ∼ 𝒰`: the probability `w_i ⟨b|U_i ρ U_i†|b⟩` of the outcome `ω = (i, b)`. -/
def snapProb (E : Primitive n ι) (ρ : Op n) (ω : ι × Bits n) : ℝ :=
  E.w.prob ω.1 * (diagEntry E ω.1 ρ ω.2).re

/-- The single-shadow prediction `ô = tr(O ρ̂)` of outcome `ω` (real part; real for Hermitian
`O`). -/
noncomputable def snapEstimate (E : Primitive n ι) (O : Op n) (ω : ι × Bits n) : ℝ :=
  (O * shadow E ω).trace.re

/-- `E[ô]` under the snapshot law of `ρ`. -/
noncomputable def snapMean (E : Primitive n ι) (ρ O : Op n) : ℝ :=
  ∑ ω, snapProb E ρ ω * snapEstimate E O ω

/-- `Var[ô] = E[(ô − E[ô])²]` under the snapshot law of `ρ`. -/
noncomputable def snapVar (E : Primitive n ι) (ρ O : Op n) : ℝ :=
  ∑ ω, snapProb E ρ ω * (snapEstimate E O ω - snapMean E ρ O) ^ 2

/-- The traceless part `O − (tr(O)/2ⁿ) 𝕀`. -/
noncomputable def traceless (O : Op n) : Op n :=
  O - (O.trace / (2 : ℂ) ^ n) • (1 : Op n)

/-- (S7): the shadow norm
`‖O‖_shadow = max_σ (E_{U∼𝒰} Σ_b ⟨b|UσU†|b⟩ ⟨b|U M⁻¹(O) U†|b⟩²)^{1/2}`, the maximum over
density operators `σ`. -/
noncomputable def shadowNorm (E : Primitive n ι) (O : Op n) : ℝ :=
  Real.sqrt (⨆ σ : {σ : Op n // WildeQIT.IsDensityOperator σ},
    ∑ i, E.w.prob i * ∑ b, (diagEntry E i σ.1 b).re * ((diagEntry E i (measChannelInv E O) b) ^ 2).re)

/-- The (lower) median of `K` reals: the `⌊(K−1)/2⌋`-th entry (0-based) of the sorted list. -/
noncomputable def median {K : ℕ} (x : Fin K → ℝ) : ℝ :=
  ((List.ofFn x).mergeSort (fun a b => decide (a ≤ b))).getD ((K - 1) / 2) 0

/-- (S12): the `k`-th empirical mean `ô^{(k)} = (1/N) Σ_j tr(O ρ̂_{k,j})`; batch `k` consists of the
snapshots `ω k 0, …, ω k (N−1)`. -/
noncomputable def batchMean {K N : ℕ} (E : Primitive n ι) (O : Op n)
    (ω : Fin K → Fin N → ι × Bits n) (k : Fin K) : ℝ :=
  (1 / (N : ℝ)) * ∑ j, snapEstimate E O (ω k j)

/-- (S12): the median of means `ô(N, K) = median{ô^{(1)}, …, ô^{(K)}}`. -/
noncomputable def momEstimate {K N : ℕ} (E : Primitive n ι) (O : Op n)
    (ω : Fin K → Fin N → ι × Bits n) : ℝ :=
  median (fun k => batchMean E O ω k)

/-- The probability of an event `A` under `NK` independent snapshots of `ρ`: the sum over all
outcome arrays `ω` in `A` of `∏_{k,j} Pr[ω k j]`. -/
noncomputable def sampleProb {K N : ℕ} (E : Primitive n ι) (ρ : Op n)
    (A : (Fin K → Fin N → ι × Bits n) → Prop) : ℝ :=
  ∑ ω, if A ω then ∏ k, ∏ j, snapProb E ρ (ω k j) else 0

end ClassicalShadow.Linear
