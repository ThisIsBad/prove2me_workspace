import Mathlib

namespace StationaryBwK

/-! # The best-fixed-distribution benchmark `OPT_FD`

Fikioris & Tardos, *Approximately Stationary Bandits with Knapsacks*, arXiv:2302.14686v2,
§4, display (1), p.7.

**Formalization Note.** Actions are `Fin K`, resources `Fin d`, rounds `t = 1, …, T` are natural
numbers (round `0` is unused), and a distribution of actions is a point of `stdSimplex ℝ (Fin K)`.
The benchmark is stated for deterministic sequences `r t a` and `c t i a`; the paper applies it to
the conditional expectations of one realized history (see `optFDRand`). -/

/-- `E_{a∼p}[f(a)] = Σ_a p(a) f(a)` (p.7): the expectation is over the action only. -/
def expect {K : ℕ} (p : Fin K → ℝ) (f : Fin K → ℝ) : ℝ :=
  ∑ a, p a * f a

/-- The objective of (1), p.7: `Σ_{t=1}^{T*} E_{a∼p}[r_t(a)]`. -/
def fdValue {K : ℕ} (r : ℕ → Fin K → ℝ) (Ts : ℕ) (p : Fin K → ℝ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 Ts, expect p (r t)

/-- The budget constraint of (1), p.7: `Σ_{t=1}^{T*} E_{a∼p}[c_{t,i}(a)] ≤ B` for all `i ∈ [d]`. -/
def FDFeasible {d K : ℕ} (B : ℝ) (c : ℕ → Fin d → Fin K → ℝ) (Ts : ℕ) (p : Fin K → ℝ) : Prop :=
  ∀ i : Fin d, ∑ t ∈ Finset.Icc 1 Ts, expect p (fun a => c t i a) ≤ B

/-- The values of the feasible points `(T*, A*) ∈ [T] × Δ([K])` of (1), p.7. -/
def fdValues {d K : ℕ} (T : ℕ) (B : ℝ) (r : ℕ → Fin K → ℝ) (c : ℕ → Fin d → Fin K → ℝ) :
    Set ℝ :=
  {v | ∃ Ts ∈ Finset.Icc 1 T, ∃ p ∈ stdSimplex ℝ (Fin K), FDFeasible B c Ts p ∧ v = fdValue r Ts p}

/-- `OPT_FD`, display (1), p.7: the supremum of `Σ_{t=1}^{T*} E_{a∼A*}[r_t(a)]` over `T* ∈ [T]` and
`A* ∈ Δ([K])` subject to `Σ_{t=1}^{T*} E_{a∼A*}[c_{t,i}(a)] ≤ B` for every resource `i`.

**Formalization Note.** The value set is always bounded above (finitely many `T*`, `p` in the
simplex). It is nonempty whenever the null action is available and `B ≥ 0`, which holds in every
statement of this mission; there the supremum is a maximum (`StationaryBwK.optFD_attained`). -/
noncomputable def optFD {d K : ℕ} (T : ℕ) (B : ℝ) (r : ℕ → Fin K → ℝ)
    (c : ℕ → Fin d → Fin K → ℝ) : ℝ :=
  sSup (fdValues T B r c)

/-- `(T*, A*)` is an optimal solution of (1), p.7: it is feasible, and its value is at least the
value of every feasible point. -/
def IsOptFDSolution {d K : ℕ} (T : ℕ) (B : ℝ) (r : ℕ → Fin K → ℝ) (c : ℕ → Fin d → Fin K → ℝ)
    (Ts : ℕ) (p : Fin K → ℝ) : Prop :=
  Ts ∈ Finset.Icc 1 T ∧ p ∈ stdSimplex ℝ (Fin K) ∧ FDFeasible B c Ts p ∧
    ∀ Ts' ∈ Finset.Icc 1 T, ∀ p' ∈ stdSimplex ℝ (Fin K), FDFeasible B c Ts' p' →
      fdValue r Ts' p' ≤ fdValue r Ts p

/-- The distribution that plays `p` with probability `q` and the null action `a₀` otherwise
(proof of Theorem 5.2, p.18). -/
def mixNull {K : ℕ} (q : ℝ) (p : Fin K → ℝ) (a₀ : Fin K) : Fin K → ℝ :=
  fun a => q * p a + if a = a₀ then 1 - q else 0

end StationaryBwK
