import Definitions.Def_TerracedZonal_Excess_Constants

namespace TerracedZonal.Excess

open Real

/-- Polar-cap colatitude `θ_cap = arccos (1 - 2/N)`, eq. (18), p. 19 (PDF 20). -/
noncomputable def thetaCap (N : ℕ) : ℝ := Real.arccos (1 - 2 / (N : ℝ))

/-- Ring spacing `h₀ = √(2π√3 / N)`, eq. (18), p. 19 (PDF 20). -/
noncomputable def h0 (N : ℕ) : ℝ := Real.sqrt (2 * π * Real.sqrt 3 / (N : ℝ))

/-- Ring count `K = max(1, round((π - 2θ_cap)/h₀))`, eq. (18), p. 19 (PDF 20);
Mathlib's `round` rounds half-integers up. -/
noncomputable def ringCount (N : ℕ) : ℕ :=
  max 1 (round ((π - 2 * thetaCap N) / h0 N)).toNat

/-- A population vector: one natural number per ring `k = 0, …, K-1` (north to south). -/
abbrev Pops (N : ℕ) := Fin (ringCount N) → ℕ

/-- Strip edges `ϑ_k = θ_cap + (k/K)(π - 2θ_cap)`, `k = 0, …, K`, p. 19 (PDF 20). -/
noncomputable def stripEdge (N : ℕ) (k : ℕ) : ℝ :=
  thetaCap N + ((k : ℝ) / (ringCount N : ℝ)) * (π - 2 * thetaCap N)

/-- `Δz_k^{ideal} = cos ϑ_k - cos ϑ_{k+1}`, eq. (19), p. 19 (PDF 20). -/
noncomputable def deltaZ (N : ℕ) (k : ℕ) : ℝ := Real.cos (stripEdge N k) - Real.cos (stripEdge N (k + 1))

/-- Ideal real populations `y_k = (N - 2) Δz_k / ∑_{j<K} Δz_j`, eq. (19), p. 19 (PDF 20). -/
noncomputable def idealPop (N : ℕ) (k : Fin (ringCount N)) : ℝ :=
  ((N : ℝ) - 2) * deltaZ N k / ∑ j : Fin (ringCount N), deltaZ N j

/-- Rounded baseline `y_k^{base} = max(1, round(y_k))`, p. 19 (PDF 20). -/
noncomputable def basePop (N : ℕ) (k : Fin (ringCount N)) : ℕ :=
  max 1 (round (idealPop N k)).toNat

/-- Window half-width `w = max(20, round(0.65 N^{1/3}))`, eq. (4), p. 6 (PDF 7). -/
noncomputable def halfWidth (N : ℕ) : ℕ :=
  max 20 (round ((65 / 100 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ))).toNat

/-- The Stage-1 window, eq. (4), p. 6 (PDF 7): ring `k` takes one of the candidates
`m_{k,i} = y_k^{base} + (i - w)`, `i = 0, …, 2w`, i.e. `|m_k - y_k^{base}| ≤ w`,
candidates `< 1` excluded. -/
def InWindow (N : ℕ) (m : Pops N) : Prop :=
  ∀ k, 1 ≤ m k ∧ basePop N k ≤ m k + halfWidth N ∧ m k ≤ basePop N k + halfWidth N

/-- Node stretching cost `ψ_stretch(m, y) = c_stretch (m - y)² / (y^{1/3} m^{2/3})`, eq. (5),
p. 6 (PDF 7). Used at `m ≥ 1`, `y > 0`. -/
noncomputable def psiStretch (m y : ℝ) : ℝ :=
  cStretch * (m - y) ^ 2 / (y ^ (1 / 3 : ℝ) * m ^ (2 / 3 : ℝ))

/-- Total stretching cost `Ψ(m) = ∑_k ψ_stretch(m_k, y_k)`. -/
noncomputable def stretchCost (N : ℕ) (m : Pops N) : ℝ :=
  ∑ k, psiStretch (m k : ℝ) (idealPop N k)

/-- The previous ring `k - 1` of a ring `k ≥ 1`. -/
def prevRing {K : ℕ} (k : Fin K) (hk : 0 < k.val) : Fin K := ⟨k.val - 1, by omega⟩

/-- Seam weight `S(m) = ∑_{1 ≤ k < K, m_k ≠ m_{k-1}} ½ (y_{k-1} + y_k)`, eq. (30),
p. 29 (PDF 30) (the sum in (6) and in locality (A)). -/
noncomputable def seamSum (N : ℕ) (m : Pops N) : ℝ :=
  ∑ k : Fin (ringCount N),
    if hk : 0 < k.val then
      (if m k ≠ m (prevRing k hk) then (idealPop N (prevRing k hk) + idealPop N k) / 2 else 0)
    else 0

/-- `G_λ(m) = ∑_k ψ_stretch(m_k, y_k) + λ S(m)`, eq. (30), p. 29 (PDF 30). Stage 1 minimizes
`G_{c_step}`; it is defined here for every population vector. -/
noncomputable def Gcost (lam : ℝ) (N : ℕ) (m : Pops N) : ℝ := stretchCost N m + lam * seamSum N m

/-- `min_m G_λ(m)` over all integer population vectors with every `m_k ≥ 1` (no window), the
minimum of Lemma E.5, p. 30 (PDF 31). The index set is nonempty and `G_λ ≥ 0` for `λ ≥ 0`. -/
noncomputable def minG (lam : ℝ) (N : ℕ) : ℝ :=
  ⨅ m : {m : Pops N // ∀ k, 1 ≤ m k}, Gcost lam N m.1

/-- The same minimum under the mass constraint `∑_k m_k = N - 2` (written `∑ m_k + 2 = N`),
Lemma E.5, p. 30 (PDF 31). The index set is nonempty exactly when `K ≤ N - 2`. -/
noncomputable def minGMass (lam : ℝ) (N : ℕ) : ℝ :=
  ⨅ m : {m : Pops N // (∀ k, 1 ≤ m k) ∧ ∑ k, m k + 2 = N}, Gcost lam N m.1

end TerracedZonal.Excess
