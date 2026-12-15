import Mathlib

set_option autoImplicit false

open MeasureTheory

namespace RiskDistMDP.DPP

/-- The information structure of arXiv:2203.09612v4, §2, p.4: filtrations `𝔽 = (ℱ_t)` and
`𝔾 = (𝒢_t)` of `ℋ` on the probability space `(Ω, ℋ, ℙ)` with `ℱ_t ⊆ 𝒢_t`, `ℱ₁` containing all
`ℙ`-negligible sets, and `ℱ₀ = 𝒢₀ = {∅, Ω}`.

**Formalization Note** `ℋ` is the ambient `MeasurableSpace Ω`. Time is `t : ℕ`; the paper's
`ℕ = {1, 2, …}` and index `0` carries the trivial σ-algebras. A `ℙ`-negligible set is a set of
outer measure `0`; that all of them lie in `ℱ₁ ⊆ ℋ` makes `(Ω, ℋ, ℙ)` complete, so completeness is
not a separate field. The paper's atomlessness of `(Ω, ℋ, ℙ)` is not assumed: no result of the
mission uses it. -/
structure IsInfoSetting {Ω : Type*} [mΩ : MeasurableSpace Ω] (Pr : Measure Ω)
    (ℱ 𝒢 : ℕ → MeasurableSpace Ω) : Prop where
  F_mono : Monotone ℱ
  G_mono : Monotone 𝒢
  F_le : ∀ t, ℱ t ≤ mΩ
  G_le : ∀ t, 𝒢 t ≤ mΩ
  F_le_G : ∀ t, ℱ t ≤ 𝒢 t
  F_zero : ℱ 0 = ⊥
  G_zero : 𝒢 0 = ⊥
  null_mem : ∀ s : Set Ω, Pr s = 0 → MeasurableSet[ℱ 1] s

set_option warn.classDefReducibility false in
/-- The decision information `𝒰_t := 𝒢_{t−1} ∨ ℱ_t` for `t ∈ ℕ = {1,2,…}` and `𝒰₀ := {∅, Ω}`
(arXiv:2203.09612v4, §2, p.4). -/
def decInfo {Ω : Type*} (ℱ 𝒢 : ℕ → MeasurableSpace Ω) (t : ℕ) : MeasurableSpace Ω :=
  if t = 0 then ⊥ else 𝒢 (t - 1) ⊔ ℱ t

end RiskDistMDP.DPP
