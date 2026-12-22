import Mathlib
import Definitions.Def_DynamicAssortment_Separation_ChoiceModel
import Definitions.Def_DynamicAssortment_Separation_History

namespace DynamicAssortment.Separation

/-- Number of test assortments `|𝒜| = ⌈N / C⌉` (computed in `ℕ`). -/
def numTests (N C : ℕ) : ℕ := (N + C - 1) / C

/-- Test assortment `A_j` (p. 394), 0-based: the products with (0-based) index in
`[j C, (j + 1) C)`, i.e. the paper's `A_{j+1} = {jC + 1, …, min{(j+1)C, N}}`. -/
def testAssortment (N C : ℕ) (j : ℕ) : Finset (Fin N) :=
  Finset.univ.filter (fun i : Fin N => j * C ≤ i.val ∧ i.val < (j + 1) * C)

/-- Index of the unique test assortment containing product `i`. -/
def blockOf {N : ℕ} (C : ℕ) (i : Fin N) : ℕ := i.val / C

/-- `T^A(t) = ∑_{u < t} 1{S_u = A}`: how many of the customers before `t` were offered `A`. -/
def visitCount {N : ℕ} (S : ℕ → Finset (Fin N)) (A : Finset (Fin N)) (t : ℕ) : ℕ :=
  ((Finset.range t).filter (fun u => S u = A)).card

/-- Purchase indicator `Z_i^u`. -/
def purchased {N : ℕ} (h : ℕ → Option (Fin N)) (u : ℕ) (i : Fin N) : ℝ :=
  if h u = some i then 1 else 0

/-- Estimator (4) (p. 394): `p̂_{i,t}(A) = ∑_{u<t} Z_i^u 1{S_u = A} / ∑_{u<t} 1{S_u = A}` for
`i ∈ A`, and `0` otherwise (Lean's `x / 0 = 0` when `A` was never offered). -/
noncomputable def freqEstimate {N : ℕ} (S : ℕ → Finset (Fin N)) (h : ℕ → Option (Fin N))
    (A : Finset (Fin N)) (t : ℕ) : Fin N → ℝ :=
  fun i => if i ∈ A then
    (∑ u ∈ Finset.range t, purchased h u i * (if S u = A then (1 : ℝ) else 0)) /
      (visitCount S A t : ℝ)
  else 0

/-- Mean-utility estimate `μ̂_{t,i} = (η(p̂_t(A_j)))_i` with `A_j` the test assortment
containing `i` (p. 394); `eta A` is the inverse of `p(A, ·)` from Assumption 1. -/
noncomputable def muHat {N : ℕ} (C : ℕ) (eta : Finset (Fin N) → (Fin N → ℝ) → (Fin N → ℝ))
    (S : ℕ → Finset (Fin N)) (h : ℕ → Option (Fin N)) (t : ℕ) : Fin N → ℝ :=
  fun i => eta (testAssortment N C (blockOf C i))
    (freqEstimate S h (testAssortment N C (blockOf C i)) t) i

/-- Assortments chosen by Algorithm 1 along the purchase sequence `h`, with exploration length
`n₀` per test assortment. Customer `t < |𝒜| n₀` gets `A_{⌊t / n₀⌋}` (the test assortments are
offered sequentially, each to `n₀` consecutive customers); every later customer `t` gets
`S*(μ̂_t)`, with `μ̂_t` computed by (4) from all customers `u < t`. -/
noncomputable def separationAssortment {N : ℕ} (C : ℕ) (opt : (Fin N → ℝ) → Finset (Fin N))
    (eta : Finset (Fin N) → (Fin N → ℝ) → (Fin N → ℝ)) (n₀ : ℕ) (h : ℕ → Option (Fin N))
    (t : ℕ) : Finset (Fin N) :=
  if t < numTests N C * n₀ then testAssortment N C (t / n₀)
  else opt (muHat C eta
    (fun u => if _hu : u < t then separationAssortment C opt eta n₀ h u else ∅) h t)
termination_by t

/-- Algorithm 1, `π_1 = π(κ_1, T, w)` (p. 394): each test assortment is offered to
`⌈κ_1 log T⌉` customers, then `S*(μ̂_t)` to every remaining customer. -/
noncomputable def algorithm1 {N : ℕ} (C : ℕ) (opt : (Fin N → ℝ) → Finset (Fin N))
    (eta : Finset (Fin N) → (Fin N → ℝ) → (Fin N → ℝ)) (κ₁ : ℝ) (T : ℕ) : Policy N T :=
  fun t pre => separationAssortment C opt eta ⌈κ₁ * Real.log T⌉₊
    (fun u => if hu : u < t.val then pre ⟨u, hu⟩ else none) t.val

end DynamicAssortment.Separation
