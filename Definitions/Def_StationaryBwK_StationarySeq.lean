import Mathlib

namespace StationaryBwK

/-- A sequence `f` is `σ`-stationary on the rounds `[T] = {1, …, T}` if
`min_{t∈[T]} f(t) ≥ σ · max_{t∈[T]} f(t)` (Fikioris & Tardos, arXiv:2302.14686v2,
Definition 3.1, p.6).

**Formalization Note.** For a finite nonempty index set, `min_t f(t) ≥ σ max_t f(t)` is the same
as `σ f(s) ≤ f(t)` for all `s, t ∈ [T]`, which is the form used here. -/
def IsStationarySeq (σ : ℝ) (T : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ s ∈ Finset.Icc 1 T, ∀ t ∈ Finset.Icc 1 T, σ * f s ≤ f t

end StationaryBwK
