import Mathlib

open Filter Topology

namespace WeakMFG.Existence

/-- Upper hemicontinuity (Carmona–Lacker, arXiv:1307.1152v2, §7.1, p. 23): `Γ : K → 2^E` is upper
hemicontinuous at `x` if for every `ε > 0` there is a neighbourhood `U` of `x` with
`Γ(U) ⊂ B(Γ(x), ε) = {a : inf_{b ∈ Γ(x)} d(a, b) < ε}`.
Formalization Note: the page uses a ball `B(x, δ)` in a metric space `K`; a neighbourhood filter
is equivalent there and needs only a topology on `K`. `B(Γ(x), ε)` is unfolded as "some
`b ∈ Γ(x)` with `dist a b < ε`", so that `B(∅, ε) = ∅` as on the page. -/
def UHCAt {K E : Type*} [TopologicalSpace K] [PseudoMetricSpace E] (Γ : K → Set E) (x : K) :
    Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ y in 𝓝 x, ∀ a ∈ Γ y, ∃ b ∈ Γ x, dist a b < ε

end WeakMFG.Existence
