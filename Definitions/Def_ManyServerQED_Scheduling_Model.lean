import Mathlib
import Definitions.Def_BellWilliams2001_ThresholdPolicy_Paths
import Definitions.Def_ManyServerQED_Scheduling_Diffusion

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace ManyServerQED.Scheduling

open BellWilliams2001.ThresholdPolicy

/-!
Atar, Mandelbaum & Reiman (2004), §2.1 (pp. 8–10), §2.3 (pp. 12–14) and Assumption 3 (p. 20): the
sequence of `k`-class, `n`-server queueing systems with abandonment, all on one complete
probability space `(Ω, F, P)`.

Conventions. Classes are `Fin k` (paper class `i` is index `i − 1`). The system index `n` is the
number of servers; the paper's `n ∈ ℕ = {1, 2, …}`, and every statement about the `n`-th system
assumes `1 ≤ n`. Time is real and every condition quantifies over `t ≥ 0` (as in
`BellWilliams2001.ThresholdPolicy.Paths`). The interarrival sequences keep the paper's index base:
`U i j` for `j = 1, 2, …` (the value at `j = 0` is never used). Counting processes are real-valued
functions of time that take values in `ℕ`.
-/

/-- `N` is a **Poisson process of rate `a ≥ 0`** on `(Ω, P)` (time `t ≥ 0`): every path starts at
`0`, takes values in `ℕ`, is nondecreasing, right-continuous with left limits; `N(t)` is a random
variable; increments over consecutive time windows are independent; and `N(t) − N(s)` has the
Poisson law of mean `a(t − s)` for `0 ≤ s ≤ t`. For `a = 0` the last condition says
`N(t) − N(s) = 0` a.s. (Mathlib's `poissonMeasure 0` is the point mass at `0`). -/
structure IsPoissonProcess {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (N : Ω → ℝ → ℝ)
    (a : ℝ) : Prop where
  rate_nonneg : 0 ≤ a
  zero : ∀ ω, N ω 0 = 0
  nat_valued : ∀ ω t, 0 ≤ t → ∃ m : ℕ, N ω t = m
  mono : ∀ ω, MonotoneOn (N ω) (Set.Ici 0)
  cadlag : ∀ ω, IsCadlag (N ω)
  meas : ∀ t, Measurable (fun ω => N ω t)
  indep_incr : ∀ (m : ℕ) (s : Fin (m + 1) → ℝ), 0 ≤ s 0 → Monotone s →
    iIndepFun (fun j : Fin m => fun ω => N ω (s j.succ) - N ω (s j.castSucc)) P
  law : ∀ s t : ℝ, 0 ≤ s → s ≤ t → ∀ j : ℕ,
    P {ω | N ω t - N ω s = j} = poissonMeasure (a * (t - s)).toNNReal {j}

/-- The sequence of queueing systems of §2.1 and §2.3, with Assumption 1(i). Every field is a
hypothesis of the paper:
* (p. 8) a complete probability space `(Ω, F, P)` carrying the processes of every system `n`
  (p. 12);
* (p. 9) for each class `i`, strictly positive i.i.d. `Ǔᵢ(j)`, `j ≥ 1`, with `EǓᵢ(1) = 1` and
  finite squared coefficient of variation `C²_{U,i} = Var Ǔᵢ(1)`; they do not depend on `n`;
  the interarrival times of the `n`-th system are `Uⁿᵢ(j) = Ǔᵢ(j)/λⁿᵢ` (2) with `λⁿᵢ > 0`;
* (p. 9) service: Poisson processes `Sⁿᵢ` of rate `µⁿᵢ ∈ (0, ∞)`; abandonment: Poisson processes
  `Rⁿᵢ` of rate `θⁿᵢ ∈ [0, ∞)`;
* (p. 9) for each `n`, the arrival processes `Aⁿᵢ` (i.e. all `Ǔᵢ(j)`), the `Sⁿᵢ` and the `Rⁿᵢ` are
  mutually independent (paths of `S`, `R` on `t ≥ 0`);
* (p. 10) the realizations on which some `Aⁿᵢ(t)` is infinite are omitted "without loss": the
  partial sums of the `Ǔᵢ(j)` diverge for every `ω`;
* Assumption 1(i) (pp. 12–13): constants `λᵢ, µᵢ ∈ (0, ∞)`, `θᵢ ∈ [0, ∞)`, `λ̂ᵢ, µ̂ᵢ ∈ ℝ` with
  `∑ᵢ λᵢ/µᵢ = 1`, `n⁻¹λⁿᵢ → λᵢ`, `µⁿᵢ → µᵢ`, `θⁿᵢ → θᵢ`, `n^{1/2}(n⁻¹λⁿᵢ − λᵢ) → λ̂ᵢ`,
  `n^{1/2}(µⁿᵢ − µᵢ) → µ̂ᵢ`.

Assumption 1(ii) (initial conditions) is not part of the model; the statements carry their own
hypotheses on the initial data. -/
structure SystemSequence (Ω : Type*) [MeasurableSpace Ω] (k : ℕ) where
  /-- the probability measure `P` -/
  P : Measure Ω
  isProb : IsProbabilityMeasure P
  complete : P.IsComplete
  /-- `Ǔᵢ(j)`, `j ≥ 1` -/
  U : Fin k → ℕ → Ω → ℝ
  U_meas : ∀ i j, Measurable (U i j)
  U_pos : ∀ i j ω, 1 ≤ j → 0 < U i j ω
  U_ident : ∀ i j, 1 ≤ j → IdentDistrib (U i j) (U i 1) P P
  U_memLp : ∀ i, MemLp (U i 1) 2 P
  U_mean : ∀ i, ∫ ω, U i 1 ω ∂P = 1
  U_finite : ∀ i ω, Tendsto (fun m => partialSum (fun j => U i j ω) m) atTop atTop
  /-- `λⁿᵢ` -/
  lamN : ℕ → Fin k → ℝ
  /-- `µⁿᵢ` -/
  muN : ℕ → Fin k → ℝ
  /-- `θⁿᵢ` -/
  thetaN : ℕ → Fin k → ℝ
  lamN_pos : ∀ n i, 0 < lamN n i
  muN_pos : ∀ n i, 0 < muN n i
  thetaN_nonneg : ∀ n i, 0 ≤ thetaN n i
  /-- the service Poisson processes `Sⁿᵢ` -/
  S : ℕ → Fin k → Ω → ℝ → ℝ
  /-- the abandonment Poisson processes `Rⁿᵢ` -/
  R : ℕ → Fin k → Ω → ℝ → ℝ
  S_poisson : ∀ n i, IsPoissonProcess P (S n i) (muN n i)
  R_poisson : ∀ n i, IsPoissonProcess P (R n i) (thetaN n i)
  /-- for each `n`: all `Ǔᵢ(j)` (`j ≥ 1`), all `Sⁿᵢ` and all `Rⁿᵢ` are mutually independent -/
  indep : ∀ n, iIndep (fun a : (Fin k × ℕ) ⊕ (Fin k ⊕ Fin k) =>
    Sum.elim (fun q : Fin k × ℕ => MeasurableSpace.comap (U q.1 (q.2 + 1)) inferInstance)
      (Sum.elim
        (fun i : Fin k => MeasurableSpace.comap (fun ω (t : ℝ≥0) => S n i ω t) inferInstance)
        (fun i : Fin k => MeasurableSpace.comap (fun ω (t : ℝ≥0) => R n i ω t) inferInstance)) a) P
  /-- `λᵢ` -/
  lam : Fin k → ℝ
  /-- `µᵢ` -/
  mu : Fin k → ℝ
  /-- `θᵢ` -/
  theta : Fin k → ℝ
  /-- `λ̂ᵢ` -/
  lamHat : Fin k → ℝ
  /-- `µ̂ᵢ` -/
  muHat : Fin k → ℝ
  lam_pos : ∀ i, 0 < lam i
  mu_pos : ∀ i, 0 < mu i
  theta_nonneg : ∀ i, 0 ≤ theta i
  /-- Assumption 1(i): `∑ᵢ λᵢ/µᵢ = 1` -/
  sum_rho : ∑ i, lam i / mu i = 1
  /-- Assumption 1(i): `n⁻¹λⁿᵢ → λᵢ` -/
  lam_lim : ∀ i, Tendsto (fun n : ℕ => lamN n i / n) atTop (𝓝 (lam i))
  /-- Assumption 1(i): `µⁿᵢ → µᵢ` -/
  mu_lim : ∀ i, Tendsto (fun n : ℕ => muN n i) atTop (𝓝 (mu i))
  /-- Assumption 1(i): `θⁿᵢ → θᵢ` -/
  theta_lim : ∀ i, Tendsto (fun n : ℕ => thetaN n i) atTop (𝓝 (theta i))
  /-- Assumption 1(i): `n^{1/2}(n⁻¹λⁿᵢ − λᵢ) → λ̂ᵢ` -/
  lamHat_lim : ∀ i, Tendsto (fun n : ℕ => Real.sqrt n * (lamN n i / n - lam i)) atTop
    (𝓝 (lamHat i))
  /-- Assumption 1(i): `n^{1/2}(µⁿᵢ − µᵢ) → µ̂ᵢ` -/
  muHat_lim : ∀ i, Tendsto (fun n : ℕ => Real.sqrt n * (muN n i - mu i)) atTop (𝓝 (muHat i))

namespace SystemSequence

variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} (M : SystemSequence Ω k)

/-- The partial sums `∑_{j=1}^m Uⁿᵢ(j)`, `Uⁿᵢ(j) = Ǔᵢ(j)/λⁿᵢ` ((2), (3), p. 9). -/
noncomputable def arrivalEpoch (n : ℕ) (i : Fin k) (ω : Ω) (m : ℕ) : ℝ :=
  partialSum (fun j => M.U i j ω / M.lamN n i) m

/-- The arrival process (3) (p. 9): `Aⁿᵢ(t) = sup{m ≥ 0 : ∑_{j=1}^m Uⁿᵢ(j) ≤ t}`, finite for every
`ω` by `U_finite`, so `toNat` loses nothing. -/
noncomputable def A (n : ℕ) (i : Fin k) (ω : Ω) (t : ℝ) : ℝ :=
  ((renewalCount (M.arrivalEpoch n i ω) t).toNat : ℝ)

/-- `τⁿᵢ(t) = inf{u ≥ t : Aⁿᵢ(u) − Aⁿᵢ(u−) > 0}` (p. 11), the time of the first class-`i` arrival no
earlier than `t`. Since the `Ǔᵢ(j)` are strictly positive, `Aⁿᵢ` jumps exactly at the arrival
epochs `∑_{j=1}^m Uⁿᵢ(j)`, `m ≥ 1`; these diverge, so the set below is nonempty and has a least
element. -/
noncomputable def nextArrival (n : ℕ) (i : Fin k) (ω : Ω) (t : ℝ) : ℝ :=
  sInf {u : ℝ | t ≤ u ∧ ∃ m : ℕ, 1 ≤ m ∧ M.arrivalEpoch n i ω m = u}

/-- `ρᵢ = λᵢ/µᵢ` (Assumption 1(ii), p. 13). -/
noncomputable def rho (i : Fin k) : ℝ := M.lam i / M.mu i

/-- The squared coefficient of variation `C²_{U,i} = Var(Ǔᵢ(1))` (p. 9; `EǓᵢ(1) = 1`). -/
noncomputable def cU2 (i : Fin k) : ℝ := variance (M.U i 1) M.P

/-- `rᵢ = (λᵢC²_{U,i} + λᵢ)^{1/2}` (14), p. 14. -/
noncomputable def rCoef (i : Fin k) : ℝ := Real.sqrt (M.lam i * M.cU2 i + M.lam i)

/-- `ℓᵢ = λ̂ᵢ − ρᵢµ̂ᵢ` (p. 15). -/
noncomputable def ell (i : Fin k) : ℝ := M.lamHat i - M.rho i * M.muHat i

/-- The data `(ℓ, µ, θ, r)` of the limiting diffusion (16), (25)–(26). -/
noncomputable def diffData : DiffusionData k where
  ell := M.ell
  mu := M.mu
  theta := M.theta
  r := M.rCoef
  mu_pos := M.mu_pos
  theta_nonneg := M.theta_nonneg
  r_pos := fun i => Real.sqrt_pos.2 (by
    have h1 : 0 ≤ M.cU2 i := variance_nonneg _ _
    have h2 := M.lam_pos i
    positivity)

/-- `Âⁿᵢ(t) = n^{−1/2}(Aⁿᵢ(t) − λⁿᵢ t)` (p. 14). -/
noncomputable def Ahat (n : ℕ) (ω : Ω) (t : ℝ) (i : Fin k) : ℝ :=
  (M.A n i ω t - M.lamN n i * t) / Real.sqrt n

/-- `Ŝⁿᵢ(t) = n^{−1/2}(Sⁿᵢ(nt) − nµⁿᵢ t)` (p. 14). -/
noncomputable def Shat (n : ℕ) (ω : Ω) (t : ℝ) (i : Fin k) : ℝ :=
  (M.S n i ω (n * t) - n * M.muN n i * t) / Real.sqrt n

/-- `R̂ⁿᵢ(t) = n^{−1/2}(Rⁿᵢ(nt) − nθⁿᵢ t)` (p. 14). -/
noncomputable def Rhat (n : ℕ) (ω : Ω) (t : ℝ) (i : Fin k) : ℝ :=
  (M.R n i ω (n * t) - n * M.thetaN n i * t) / Real.sqrt n

/-- Assumption 3 (p. 20), with `m_L` the growth exponent of Assumption 2(iv): there is a constant
`m_U ≥ 2`, `m_U > m_L`, with `E(Ǔᵢ(1))^{m_U} < ∞` for every class `i` (a lower Lebesgue integral,
`Ǔᵢ(1) > 0`). -/
def Assumption3 (mL mU : ℝ) : Prop :=
  2 ≤ mU ∧ mL < mU ∧ ∀ i, ∫⁻ ω, ENNReal.ofReal (M.U i 1 ω) ^ mU ∂M.P < ⊤

end SystemSequence

end ManyServerQED.Scheduling
