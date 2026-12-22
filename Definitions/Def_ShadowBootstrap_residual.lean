import Mathlib
import Definitions.Def_ClassicalShadow_Linear_Setting

open ClassicalShadow.Linear

namespace ShadowBootstrap

/-- The empirical frequency `f̂(z) = (1/S) Σ_a 1{b_a = z}` of the outcomes `b_1, …, b_S`
(§3.4, p.10). -/
noncomputable def empFreq {n S : ℕ} (bs : Fin S → Bits n) (z : Bits n) : ℝ :=
  ((Finset.univ.filter fun a => bs a = z).card : ℝ) / S

/-- Cho, Kim, *Shadow bootstrapping: Nearly minimal-setting pure-state tomography with shallow
Clifford measurements*, arXiv:2611.06073 (version of November 2, 2026, sha256 34fab758…),
Definition 4.1, Eq. (10), p.11: the residual estimator of the basis `U_i` with frequencies `f`
and reference state `σ`,
`∆ := Σ_z (f(z) − Tr(U_i σ U_i† |z⟩⟨z|)) M⁻¹(U_i†|z⟩⟨z|U_i)`.

**Formalization Note** `Tr(UσU†|z⟩⟨z|) = ⟨z|UσU†|z⟩` is the published `diagEntry E i σ z`, and
`M⁻¹(U_i†|z⟩⟨z|U_i)` the published `shadow E (i, z)`. The frequencies are an argument so that the
same object serves raw outcomes (`empFreq`) and histograms (`counts / S`). -/
noncomputable def residual {n : ℕ} {ι : Type} [Fintype ι] (E : Primitive n ι) (σ : Op n) (i : ι)
    (f : Bits n → ℝ) : Op n :=
  ∑ z, (((f z : ℝ) : ℂ) - diagEntry E i σ z) • shadow E (i, z)

/-- The probability `∏_a ⟨b_a|U_i ρ U_i†|b_a⟩` of `S` independent shots `b_1, …, b_S` on `ρ` in the
basis `U_i`. -/
noncomputable def shotsWeight {n S : ℕ} {ι : Type} [Fintype ι] (E : Primitive n ι) (ρ : Op n)
    (i : ι) (bs : Fin S → Bits n) : ℝ :=
  ∏ a, (diagEntry E i ρ (bs a)).re

/-- The expectation `E_{U, b_1..b_S}[F(U, b)]` over a basis `U_i ∼ E` and `S` independent shots on
the state `ρ` in that basis (Lemma 4.2, p.12): `Σ_i w_i Σ_{b ∈ ({0,1}ⁿ)^S} ∏_a p_i(b_a) F(i, b)`. -/
noncomputable def resExpect {n : ℕ} {ι : Type} [Fintype ι] (E : Primitive n ι) (ρ : Op n) (S : ℕ)
    (F : ι → (Fin S → Bits n) → Op n) : Op n :=
  ∑ i, ∑ bs : Fin S → Bits n, ((E.w.prob i * shotsWeight E ρ i bs : ℝ) : ℂ) • F i bs

end ShadowBootstrap
