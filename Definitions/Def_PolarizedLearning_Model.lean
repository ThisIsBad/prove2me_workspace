import Mathlib

open MeasureTheory

namespace PolarizedLearning

/-- **Parameters and standing assumptions** of the content-consumption model of Kadiyala–Shin,
*Social Learning and Content Quality under Polarization*, MSOM (2024), doi:10.1287/msom.2022.0533,
§3.2–§3.3, pp. 8–11 (PDF 8–11).

* `H`, `L` are the two possible quality levels, `H > L` (p. 9).
* `p` is the polarization level, `p > 0` (p. 8); `L − p > 0` and `H + p < 1` (p. 9).
* `u ∈ (0,1)` is the proportion of in-group consumers (p. 8).
* `eps` is the degree of uncertainty `ϵ`: consumers know only `u ∈ [u−ϵ, u+ϵ] ⊆ [0,1]` (p. 9).
* `al` is the signal accuracy `α > 0.5` of the private signal (1) (p. 11).

**Formalization Note.** `eps` stands for `ϵ` and `al` for `α`. Two conditions are readings of
the source, not printed: `eps > 0` (the paper calls `ϵ` a "degree of uncertainty" and divides by
it on p. 17; with `ϵ = 0` the uncertainty is absent) and `al < 1` (the signal "noisily reveals"
the quality, p. 11; at `α = 1` learning is complete and Theorem 2 fails). -/
structure Params where
  H : ℝ
  L : ℝ
  p : ℝ
  u : ℝ
  eps : ℝ
  al : ℝ
  hLH : L < H
  hp : 0 < p
  hLp : 0 < L - p
  hHp : H + p < 1
  hu0 : 0 < u
  hu1 : u < 1
  heps : 0 < eps
  hlo : 0 ≤ u - eps
  hhi : u + eps ≤ 1
  hal_lo : 1 / 2 < al
  hal_hi : al < 1

/-- **Quality levels and signals**, Kadiyala–Shin, MSOM (2024), pp. 9 and 11 (PDF 9, 11):
the content quality `q ∈ {H, L}` and the private signal `r ∈ {"H", "L"}` both take one of two
labels; `high` stands for `H` (resp. the signal "H") and `low` for `L` (resp. "L"). -/
inductive Quality
  | high
  | low
  deriving DecidableEq

/-- The real value of a quality label: `high ↦ H`, `low ↦ L` (p. 9). -/
def Quality.val (P : Params) : Quality → ℝ
  | .high => P.H
  | .low => P.L

/-- **Bayesian posterior after a private signal**, eq. (2), Kadiyala–Shin, MSOM (2024), p. 11
(PDF 11): for prior `π` and signal `r`,
`g(π,"H") = πα / (πα + (1−π)(1−α))`, `g(π,"L") = π(1−α) / (π(1−α) + (1−π)α)`.

**Formalization Note.** For `1/2 < α < 1` and `π ∈ [0,1]` both denominators are positive, so
Lean's convention `a / 0 = 0` is never met on `[0,1]`. Outside `[0,1]` the formula is not used. -/
noncomputable def g (al π : ℝ) : Quality → ℝ
  | .high => π * al / (π * al + (1 - π) * (1 - al))
  | .low => π * (1 - al) / (π * (1 - al) + (1 - π) * al)

/-- **Expected posterior**, eq. (3), Kadiyala–Shin, MSOM (2024), p. 11 (PDF 11):
`f(π,Q) = E[g(π, r_t) | q = Q]`, i.e. `f(π,H) = α g(π,"H") + (1−α) g(π,"L")` and
`f(π,L) = (1−α) g(π,"H") + α g(π,"L")`. -/
noncomputable def f (al π : ℝ) : Quality → ℝ
  | .high => al * g al π .high + (1 - al) * g al π .low
  | .low => (1 - al) * g al π .high + al * g al π .low

/-- **Consumption probability under a belief** `(π̃, ũ)`, Kadiyala–Shin, MSOM (2024), p. 12
(PDF 12), display before (4): `θ(π̃, ũ) = L + (H − L)π̃ + p(2ũ − 1)`.

**Formalization Note.** On `B₀` the value lies in `[L − p, H + p] ⊂ (0,1)`. `piT`, `uT` stand
for `π̃`, `ũ`. -/
def theta (P : Params) (piT uT : ℝ) : ℝ :=
  P.L + (P.H - P.L) * piT + P.p * (2 * uT - 1)

/-- **Log-likelihood**, eq. (4), Kadiyala–Shin, MSOM (2024), p. 12 (PDF 12): for consumer `t`
having observed `n` views, `ℓ_t(n; π̃, ũ) = n log θ(π̃, ũ) + (t − n) log(1 − θ(π̃, ũ))`.

**Formalization Note.** `n` is real so that `ℓ_t(tx; ·)` of the e-companion makes sense. -/
noncomputable def loglik (P : Params) (t : ℕ) (n piT uT : ℝ) : ℝ :=
  n * Real.log (theta P piT uT) + ((t : ℝ) - n) * Real.log (1 - theta P piT uT)

/-- **Normalized log-likelihood**, Kadiyala–Shin, MSOM (2024), e-companion, Proof Preliminaries,
p. ec1 (PDF 33): `ℓ̃(x; π̃, ũ) := ℓ_t(tx; π̃, ũ)`, written here without `t` as
`x log θ(π̃, ũ) + (1 − x) log(1 − θ(π̃, ũ))`.

**Formalization Note.** `ℓ_t(tx; ·) = t · ℓ̃(x; ·)`, so for `t ≥ 1` the two have the same
maximizers; this `t`-free form is what makes the ML set a function of `x = n_t / t` only. On
`B₀`, `θ ∈ [L − p, H + p] ⊂ (0,1)`, so `Real.log` never meets `0`. -/
noncomputable def normLoglik (P : Params) (x piT uT : ℝ) : ℝ :=
  x * Real.log (theta P piT uT) + (1 - x) * Real.log (1 - theta P piT uT)

/-- **Feasible beliefs** `B₀ := [0,1] × [u − ϵ, u + ϵ]`, Kadiyala–Shin, MSOM (2024), p. 12
(PDF 12). -/
def B0 (P : Params) : Set (ℝ × ℝ) :=
  Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (P.u - P.eps) (P.u + P.eps)

/-- **Set of maximum likelihood estimates** `B(x) = argmax_{(π̃,ũ) ∈ B₀} ℓ̃(x; π̃, ũ)`,
Kadiyala–Shin, MSOM (2024), p. 12 (PDF 12, `B_t`) and p. ec1 (PDF 33, `B(x)`). -/
def mlSet (P : Params) (x : ℝ) : Set (ℝ × ℝ) :=
  {b | b ∈ B0 P ∧ ∀ b' ∈ B0 P, normLoglik P x b'.1 b'.2 ≤ normLoglik P x b.1 b.2}

/-- **ML quality beliefs** `Π(x)`: the projection of `B(x)` onto the first coordinate,
Kadiyala–Shin, MSOM (2024), p. 12 (`Π_t`, PDF 12) and p. ec1 (PDF 33).

**Formalization Note.** `Π(x)` is defined as the image of the argmax set, never by the
closed form (5); that it is an interval is a theorem (`mlProjection_eq`). -/
def Pi (P : Params) (x : ℝ) : Set ℝ :=
  Prod.fst '' mlSet P x

/-- **Lower ML belief** `π⁻(x) = inf Π(x)`, (EC.1), p. ec1 (PDF 33), and Assumption 1, p. 14.

**Formalization Note.** `sInf`; on the empty set it would be `0`, but `Π(x)` is a nonempty
compact interval for `x ∈ [0,1]` (`mlProjection_eq`). -/
noncomputable def piMinus (P : Params) (x : ℝ) : ℝ :=
  sInf (Pi P x)

/-- **Upper ML belief** `π⁺(x) = sup Π(x)`, (EC.1), p. ec1 (PDF 33), and Assumption 1, p. 14.

**Formalization Note.** `sSup`; see `piMinus`. -/
noncomputable def piPlus (P : Params) (x : ℝ) : ℝ :=
  sSup (Pi P x)

/-- **Projection onto `[0,1]`**, Kadiyala–Shin, MSOM (2024), p. 12 (PDF 12), after (5):
`proj_{[0,1]}(z) := min(max(z, 0), 1)`. -/
def proj01 (z : ℝ) : ℝ :=
  min (max z 0) 1

/-- **Belief kernel carried by the ML beliefs**, Kadiyala–Shin, MSOM (2024), pp. 13–14 (PDF 13–14):
"consumer t resolves uncertainty in quality belief `π_t ∈ Π_t` according to an arbitrary
probability distribution `Ψ_t ∈ ∆(Π_t)`". Here `Ψ` is one stationary kernel evaluated at the ML
statistic `x = n_t / t`, as in (EC.4), p. ec1: every `Ψ x` is a probability measure on `ℝ`, and for
`x ∈ [0,1]` it gives mass one to `Π(x)`.

**Formalization Note.** A kernel indexed by `t` is replaced by one kernel of `x`: with a
time-varying `Ψ_t` the convergence part of Theorem 2 is false (see the goal's differences). -/
def IsBeliefKernel (P : Params) (Ψ : ℝ → Measure ℝ) : Prop :=
  (∀ x, IsProbabilityMeasure (Ψ x)) ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, Ψ x (Pi P x) = 1

/-- **Assumption 1**, Kadiyala–Shin, MSOM (2024), p. 14 (PDF 14): `Ψ` is not a Dirac distribution
on an extreme point of `Π`, i.e. `P_Ψ(π ∈ (π⁻, π⁺)) > 0`.

**Formalization Note.** Read as required only where `Π(x)` is not a singleton (`π⁻(x) < π⁺(x)`).
Literally the assumption cannot hold where `Π(x) = {1}`, which happens with positive probability;
on a singleton the Dirac is the only distribution in `∆(Π(x))`. -/
def Assumption1 (P : Params) (Ψ : ℝ → Measure ℝ) : Prop :=
  ∀ x ∈ Set.Icc (0 : ℝ) 1, piMinus P x < piPlus P x →
    0 < Ψ x (Set.Ioo (piMinus P x) (piPlus P x))

/-- **Average quality estimate** at ML statistic `x`, Kadiyala–Shin, MSOM (2024), p. 14 (PDF 14):
`q̄ = E[q_t]` with `q_t = (1 − g(π_t, r_t))L + g(π_t, r_t)H` (6), the expectation over
`π_t ∼ Ψ(x)` and `r_t` given the true quality `q`. Since `E[g(π, r_t) | q] = f(π, q)` (3), this is
`L + (H − L) ∫ f(π, q) dΨ(x)(π)`. -/
noncomputable def avgQuality (P : Params) (q : Quality) (Ψ : ℝ → Measure ℝ) (x : ℝ) : ℝ :=
  P.L + (P.H - P.L) * ∫ π, f P.al π q ∂(Ψ x)

/-- **Mean consumption probability** at ML statistic `x`, Kadiyala–Shin, MSOM (2024), e-companion
(EC.4), p. ec1 (PDF 33): `L + (H − L) E[f(π̃(x), q)] + p(2u − 1)` with `π̃(x) ∼ Ψ(x)` and the
**true** in-group proportion `u` (this is `h(x, q) + x`). -/
noncomputable def meanConsumption (P : Params) (q : Quality) (Ψ : ℝ → Measure ℝ) (x : ℝ) : ℝ :=
  avgQuality P q Ψ x + P.p * (2 * P.u - 1)

/-- **View count** `n_t := Σ_{s=1}^{t−1} v_s`, `n_1 = 0`, Kadiyala–Shin, MSOM (2024), p. 10
(PDF 10).

**Formalization Note.** Consumers are `t = 1, 2, …`; `v 0` is never used. -/
def viewCount {Ω : Type*} (v : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  ∑ s ∈ Finset.Ico 1 t, v s ω

end PolarizedLearning
