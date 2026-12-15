import Definitions.Def_GaoCascadePricing_UCB_Cascade

open scoped BigOperators

namespace GaoCascadePricing.UCB

/-- A full public history: prices and all observed customer movements. -/
abbrev History (J K n : ℕ) := Fin n → Action J K × Observation J

/-- A history-dependent randomized rule. There is no unknown-parameter argument. -/
abbrev Policy (J K : ℕ) := ∀ n, History J K n → PMF (Action J K)

def historyPrefix {J K n : ℕ} (h : History J K n) (i : Fin n) : History J K i.val :=
  fun r => h ⟨r.val, Nat.lt_trans r.isLt i.isLt⟩

/-- Recursive finite-horizon law, written as the product of conditional step laws. -/
noncomputable def historyWeight {J K n : ℕ} (θ : Cascade J K) (π : Policy J K)
    (h : History J K n) : ℝ :=
  ∏ i, ((π i.val (historyPrefix h i)) (h i).1).toReal *
    customerWeight θ (h i).1 (h i).2

noncomputable def probability {J K n : ℕ} (θ : Cascade J K) (π : Policy J K)
    (E : History J K n → Prop) : ℝ := by
  classical
  exact ∑ h, if E h then historyWeight θ π h else 0

noncomputable def count {J K n : ℕ} (h : History J K n)
    (P : Action J K → Observation J → Prop) : ℕ := by
  classical
  exact ∑ i, if P (h i).1 (h i).2 then 1 else 0

noncomputable def ne {J K n : ℕ} (h : History J K n) (j : Fin J) (k : Fin K) : ℕ :=
  count h fun p o => p j = k ∧ examined (o j)

noncomputable def nc {J K n : ℕ} (h : History J K n) (j : Fin J) (k : Fin K) : ℕ :=
  count h fun p o => p j = k ∧ clicked (o j)

noncomputable def nb {J K n : ℕ} (h : History J K n) (j : Fin J) (k : Fin K) : ℕ :=
  count h fun p o => p j = k ∧ bought (o j)

noncomputable def ng {J K n : ℕ} (h : History J K n) (j : Fin J) : ℕ :=
  count h fun _ o => nonclick (o j)

noncomputable def ngs {J K n : ℕ} (h : History J K n) (j : Fin J) : ℕ :=
  count h fun _ o => nonclick (o j) ∧ continued (o j)

noncomputable def nz {J K n : ℕ} (h : History J K n) (j : Fin J) : ℕ :=
  count h fun _ o => declined (o j)

noncomputable def nzs {J K n : ℕ} (h : History J K n) (j : Fin J) : ℕ :=
  count h fun _ o => declined (o j) ∧ continued (o j)

/-- Tested before every decision; no terminal continuation counters are required. -/
def Initialized {J K n : ℕ} (h : History J K n) : Prop :=
  (∀ j k, 0 < ne h j k ∧ 0 < nc h j k) ∧
  (∀ j : Fin J, j.val + 1 < J → 0 < ng h j ∧ 0 < nz h j)

/-- Zero for an unavailable estimate; UCBOPT is never enabled by that convention. -/
noncomputable def estimate {J K n : ℕ} (h : History J K n) : Cascade J K where
  beta j k := (nc h j k : ℝ) / ne h j k
  alpha j k := (nb h j k : ℝ) / nc h j k
  gamma j := if j.val + 1 < J then (ngs h j : ℝ) / ng h j else 0
  zeta j := if j.val + 1 < J then (nzs h j : ℝ) / nz h j else 0

end GaoCascadePricing.UCB
