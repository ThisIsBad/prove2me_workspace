import Mathlib

open scoped BigOperators

namespace BlottoFPTAS.Main

/-!
# Codes, auxiliary marginals, the payoff `f`, the distance `d_v̂` and signed multipliers
(§5.2, pp. 35–39)

Bids are identified with integer codes in an ordered code set; the paper's code set is
`I = {0, …, 2^Λ − 1}`, here `Fin N` for a general `N`. On `m` battlefields with weights `w`:

* an **auxiliary marginal family** `p : Fin m → Fin N → ℝ` has a distribution `p_j` on codes for
  every battlefield (`IsAux`), with CDF `F_{p,j}(a) = ∑_{a′ ≤ a} p_j(a′)` (`cdfAux`);
* a **code allocation** `x : Fin m → Fin N` has CDF `F_{x,j}(a) = 1{x_j ≤ a}` (`cdfAlloc`);
* a **distribution `π` on code allocations** (`IsDist`: nonnegative weights summing to one on the
  finite type `Fin m → Fin N`) has marginals `π_j(a) = P_{x∼π}(x_j = a)` (`margOf`) and CDF
  `F_{π,j}(a) = E_{x∼π} F_{x,j}(a)`;
* the opponent's payoff `f(p, q) = ∑_j w_j ∑_{a,a′} p_j(a) q_j(a′)(1{a′ > a} + ½1{a′ = a})`
  (`fPay`), evaluated on marginals;
* the weighted CDF distance `d_w(F, G) = ∑_j w_j max_a |F_j(a) − G_j(a)|` (`dW`, on CDF
  families);
* a **signed multiplier** `λ : Fin m → Bool × Fin N → ℝ` has a distribution `λ_j` on pairs
  `(s, a)` for every battlefield (`IsMult`); the sign `s ∈ {−1, 1}` is encoded by `true ↦ 1`,
  `false ↦ −1` (`sgn`); its pairing with a CDF family is
  `λ · F = ∑_j w_j ∑_{(s,a)} λ_j(s, a) s F_j(a)` (`pair`);
* the uniform distribution on a list `x_1, …, x_T` of code allocations, counting repeats
  (`listDist`), and the average `T^{-1} ∑_t p_t` of auxiliary families (`avgAux`).
-/

/-- A family of distributions on codes, one per battlefield. -/
def IsAux {m N : ℕ} (p : Fin m → Fin N → ℝ) : Prop :=
  ∀ j, (∀ a, 0 ≤ p j a) ∧ ∑ a, p j a = 1

/-- A signed multiplier: a family of distributions on `{−1, 1} × codes`. -/
def IsMult {m N : ℕ} (l : Fin m → Bool × Fin N → ℝ) : Prop :=
  ∀ j, (∀ sa, 0 ≤ l j sa) ∧ ∑ sa, l j sa = 1

/-- A probability distribution on code allocations. -/
def IsDist {m N : ℕ} (π : (Fin m → Fin N) → ℝ) : Prop :=
  (∀ x, 0 ≤ π x) ∧ ∑ x, π x = 1

/-- The sign `s ∈ {−1, 1}` encoded by a Boolean. -/
def sgn (s : Bool) : ℝ := if s then 1 else -1

/-- `F_{p,j}(a) = ∑_{a′ ≤ a} p_j(a′)`. -/
def cdfAux {m N : ℕ} (p : Fin m → Fin N → ℝ) (j : Fin m) (a : Fin N) : ℝ :=
  ∑ a' ∈ Finset.univ.filter (fun a' => a' ≤ a), p j a'

/-- `F_{x,j}(a) = 1{x_j ≤ a}`. -/
def cdfAlloc {m N : ℕ} (x : Fin m → Fin N) (j : Fin m) (a : Fin N) : ℝ :=
  if x j ≤ a then 1 else 0

/-- The marginals `π_j(a) = P_{x∼π}(x_j = a)` of a distribution on code allocations. -/
def margOf {m N : ℕ} (π : (Fin m → Fin N) → ℝ) (j : Fin m) (a : Fin N) : ℝ :=
  ∑ x, π x * if x j = a then 1 else 0

/-- `F_{π,j}(a) = E_{x∼π}[F_{x,j}(a)]`. -/
def cdfDistr {m N : ℕ} (π : (Fin m → Fin N) → ℝ) (j : Fin m) (a : Fin N) : ℝ :=
  ∑ x, π x * cdfAlloc x j a

/-- `f(p, q) = ∑_j w_j ∑_{a,a′} p_j(a) q_j(a′)(1{a′ > a} + ½ 1{a′ = a})`: the opponent's payoff
when the player's codes follow `p` and the opponent's follow `q`. -/
noncomputable def fPay {m N : ℕ} (w : Fin m → ℝ) (p q : Fin m → Fin N → ℝ) : ℝ :=
  ∑ j, w j * ∑ a, ∑ a', p j a * q j a' * (if a < a' then 1 else if a = a' then 1 / 2 else 0)

/-- `d_w(F, G) = ∑_j w_j max_a |F_j(a) − G_j(a)|` for CDF families `F`, `G`. -/
noncomputable def dW {m N : ℕ} (w : Fin m → ℝ) (F G : Fin m → Fin N → ℝ) : ℝ :=
  ∑ j, w j * ⨆ a : Fin N, |F j a - G j a|

/-- `λ · F = ∑_j w_j ∑_{(s,a)} λ_j(s, a) s F_j(a)`. -/
def pair {m N : ℕ} (w : Fin m → ℝ) (l : Fin m → Bool × Fin N → ℝ) (F : Fin m → Fin N → ℝ) : ℝ :=
  ∑ j, w j * ∑ sa : Bool × Fin N, l j sa * sgn sa.1 * F j sa.2

/-- The uniform distribution on the list `x_0, …, x_{T−1}`, counting repeats. -/
noncomputable def listDist {m N T : ℕ} (xs : Fin T → Fin m → Fin N) (x : Fin m → Fin N) : ℝ :=
  ((Finset.univ.filter fun t => xs t = x).card : ℝ) / T

/-- The average `T^{-1} ∑_t p_t` of auxiliary families. -/
noncomputable def avgAux {m N T : ℕ} (p : Fin T → Fin m → Fin N → ℝ) (j : Fin m) (a : Fin N) :
    ℝ :=
  (∑ t, p t j a) / T

end BlottoFPTAS.Main
