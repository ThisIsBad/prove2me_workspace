import Mathlib

open Classical

namespace SilverRateSC

/-- Admissible set for the cost: `T ⊆ {1, …, r}` selecting only entries with `B_j > 0`. -/
def IsCostAdmissible (r : ℕ) (B : ℕ → ℝ) (T : Finset ℕ) : Prop :=
  T ⊆ Finset.Icc 1 r ∧ ∀ j ∈ T, 0 < B j

/-- `s̃_j`: the sum of all entries of `g_1, B_1, …, g_r, B_r` after the previous selected `B` and
before `B_j` (from the beginning of the list for the first selected position). -/
noncomputable def sTilde (g B : ℕ → ℝ) (T : Finset ℕ) (j : ℕ) : ℝ :=
  g j + ∑ i ∈ (Finset.Ico 1 j).filter (fun i => ∀ t ∈ T, t < j → t < i), (g i + B i)

/-- `s_tail`: the sum of the entries after the last selected `B` (all entries if `T = ∅`). -/
noncomputable def costTail (r : ℕ) (g B : ℕ → ℝ) (T : Finset ℕ) : ℝ :=
  ∑ i ∈ (Finset.Icc 1 r).filter (fun i => ∀ t ∈ T, t < i), (g i + B i)

/-- The checkpoint score `P(T) = ∏_{j ∈ T} B_j / (c(a + s̃_j))`. -/
noncomputable def costP (a c : ℝ) (g B : ℕ → ℝ) (T : Finset ℕ) : ℝ :=
  ∏ j ∈ T, B j / (c * (a + sTilde g B T j))

/-- The cost `Q_Λ(T; g, B) = c(Λ + s_tail)/P(T)`. -/
noncomputable def costQ (a c Λ : ℝ) (r : ℕ) (g B : ℕ → ℝ) (T : Finset ℕ) : ℝ :=
  c * (Λ + costTail r g B T) / costP a c g B T

/-- **The minimum checkpoint cost** (Appendix B.1). Fix `1 ≤ c ≤ 2`, `a ≥ 8`. For nonnegative
`g = (g_1, …, g_r)`, `B = (B_1, …, B_r)` arranged as `g_1, B_1, …, g_r, B_r`, only entries
`B_j > 0` may be selected; `P(T) = ∏_{j∈T} B_j/(c(a + s̃_j))`, `Q_Λ(T; g, B) = c(Λ + s_tail)/P(T)`
(`Λ ≥ a`), `Q_Λ(∅; g, B) = c[Λ + ∑_j (g_j + B_j)]`, and
`V_Λ(g, B) := min_{T admissible} Q_Λ(T; g, B)`.

Liu, Ye, *Silver Rate Is (Almost) Optimal for Gradient Descent: The Strongly Convex Case*,
arXiv:2609.26873, §B.1, pp. 37–38.

**Formalization Note** Vectors are `ℕ → ℝ` read at positions `1, …, r`. The minimum is a
`Finset.inf'` over the admissible subsets of `{1, …, r}`, nonempty because `∅` is admissible;
with `T = ∅`, `P = 1` (empty product) and `s_tail` is the sum of all entries, which is the
paper's `Q_Λ(∅)`. -/
noncomputable def costV (a c Λ : ℝ) (r : ℕ) (g B : ℕ → ℝ) : ℝ :=
  ((Finset.Icc 1 r).powerset.filter (IsCostAdmissible r B)).inf'
    ⟨∅, by simp [IsCostAdmissible]⟩ (costQ a c Λ r g B)

end SilverRateSC
