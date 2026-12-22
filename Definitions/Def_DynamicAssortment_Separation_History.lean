import Mathlib
import Definitions.Def_DynamicAssortment_Separation_ChoiceModel

namespace DynamicAssortment.Separation

/-- A horizon-`T` purchase history: `h t = some i` if customer `t` (0-based) buys product `i`,
`h t = none` if customer `t` buys nothing. -/
abbrev History (N T : ℕ) := Fin T → Option (Fin N)

/-- The purchases of the customers before `t`. -/
def histPrefix {N T : ℕ} (h : History N T) (t : Fin T) : Fin t.val → Option (Fin N) :=
  fun u => h (Fin.castLE t.isLt.le u)

/-- A nonanticipating assortment policy for horizon `T`: the assortment offered to customer `t`
is a function of the purchase decisions of customers `0, …, t-1` (and hence, recursively, of the
assortments offered to them). -/
abbrev Policy (N T : ℕ) := (t : Fin T) → (Fin t.val → Option (Fin N)) → Finset (Fin N)

/-- An admissible policy offers only feasible assortments, `S_t ∈ 𝒮`, i.e. `|S_t| ≤ C`. -/
def IsAdmissible {N T : ℕ} (C : ℕ) (π : Policy N T) : Prop :=
  ∀ t pre, (π t pre).card ≤ C

/-- The assortment `S_t` offered to customer `t` along history `h`. -/
def offeredAt {N T : ℕ} (π : Policy N T) (h : History N T) (t : Fin T) : Finset (Fin N) :=
  π t (histPrefix h t)

/-- The same, indexed by `ℕ` (the empty assortment for `u ≥ T`, never used). -/
def offeredSeq {N T : ℕ} (π : Policy N T) (h : History N T) (u : ℕ) : Finset (Fin N) :=
  if hu : u < T then offeredAt π h ⟨u, hu⟩ else ∅

/-- A history indexed by `ℕ` (`none` for `u ≥ T`, never used). -/
def histSeq {N T : ℕ} (h : History N T) (u : ℕ) : Option (Fin N) :=
  if hu : u < T then h ⟨u, hu⟩ else none

/-- Probability of the purchase outcome `o` of one customer offered `S`:
`p_i(S, μ)` for `o = some i`, `p_0(S, μ)` for `o = none`. -/
noncomputable def outcomeProb {N : ℕ} (f : ℝ → ℝ) (μ : Fin N → ℝ) (S : Finset (Fin N)) :
    Option (Fin N) → ℝ
  | none => noPurchaseProb f μ S
  | some i => choiceProb f μ S i

/-- The law of the purchase history under policy `π` and mean utilities `μ`: customers choose
independently given the offered assortments, so
`ℙ_π(h) = ∏_t q(S_t, h_t)` with `S_t = π_t(h_0, …, h_{t-1})`. -/
noncomputable def histProb {N T : ℕ} (f : ℝ → ℝ) (μ : Fin N → ℝ) (π : Policy N T)
    (h : History N T) : ℝ :=
  ∏ t : Fin T, outcomeProb f μ (offeredAt π h t) (h t)

/-- `ℙ_π(E)` for an event `E` on histories (a finite sum). -/
noncomputable def prob {N T : ℕ} (f : ℝ → ℝ) (μ : Fin N → ℝ) (π : Policy N T)
    (E : History N T → Prop) : ℝ := by
  classical
  exact ∑ h : History N T, if E h then histProb f μ π h else 0

/-- Profit of one purchase outcome: `∑_i w_i Z_i^t`. -/
def outcomeProfit {N : ℕ} (w : Fin N → ℝ) : Option (Fin N) → ℝ
  | none => 0
  | some i => w i

/-- Expected cumulative revenue `J^π(T, μ) = 𝔼_π (∑_{t=1}^T ∑_{i ∈ 𝒩} w_i Z_i^t)` (p. 391). -/
noncomputable def expectedRevenue {N T : ℕ} (f : ℝ → ℝ) (w : Fin N → ℝ) (μ : Fin N → ℝ)
    (π : Policy N T) : ℝ :=
  ∑ h : History N T, histProb f μ π h * ∑ t : Fin T, outcomeProfit w (h t)

/-- Regret `ℛ^π(T, μ) = T - J^π(T, μ) / r(S*(μ), μ)` (p. 392), with `Sstar = S*(μ)`. -/
noncomputable def regret {N T : ℕ} (f : ℝ → ℝ) (w : Fin N → ℝ) (μ : Fin N → ℝ)
    (Sstar : Finset (Fin N)) (π : Policy N T) : ℝ :=
  (T : ℝ) - expectedRevenue f w μ π / profit f w μ Sstar

end DynamicAssortment.Separation
