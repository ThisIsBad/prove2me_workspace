import Mathlib
import Definitions.Def_AddictivePlatforms_Costly_Model

open Set Filter Topology
open scoped ENNReal

namespace AddictivePlatforms.Costly

/-- Lemma D.2 (p. 35). Fix `K ≥ 2` platforms, a cap `Ā > 0` (`Ā = ∞` allowed), the function
`A(·)` of Lemma D.1 (`AD`), and the no-cost equilibrium addictiveness `d² > 0` (`d2`), which
makes the consumer indifferent between joining `K` and `K − 1` platforms (equation (3)). Then
there is a function `κ ↦ d¹(κ)` such that, for every `κ > 0`, `d¹(κ)` is the unique solution of
(A.9); `d¹` is (weakly) decreasing on `(0, ∞)`, `d¹(κ) → ∞` as `κ → 0⁺` and `d¹(κ) → 0` as
`κ → ∞`; for every `κ > 0` the addictiveness `min{d¹(κ), d²}` is positive, the profile in which
every platform chooses it is supported by an equilibrium, and in every equilibrium every platform
chooses it; and there is `κ^E` such that, for every `κ > 0`, the equilibrium addictiveness equals
`d²` if and only if `κ ≤ κ^E`. -/
theorem lemma_D_2 (v C γ g : ℝ → ℝ) (K : ℕ) (hK : 2 ≤ K) (hS : Standing v C γ g K)
    (Abar : ℝ≥0∞) (hAbar : 0 < Abar) (AD : ℝ → ℝ) (hAD : IsAD C g K AD)
    (d2 : ℝ) (hd2 : 0 < d2 ∧ AddictivePlatforms.Compete.Eq3 (uOf v) C Abar K d2) :
    ∃ d1 : ℝ → ℝ,
      (∀ κ : ℝ, 0 < κ → IsD1 AD γ κ Abar K (d1 κ) ∧
        ∀ x : ℝ, IsD1 AD γ κ Abar K x → x = d1 κ) ∧
      AntitoneOn d1 (Ioi 0) ∧
      Tendsto d1 (𝓝[>] 0) atTop ∧
      Tendsto d1 atTop (𝓝 0) ∧
      (∀ κ : ℝ, 0 < κ →
        0 < min (d1 κ) d2 ∧
        (∃ σ : AddictivePlatforms.Compete.ConsumerStrategy K,
          IsSPE (uOf v) C γ κ Abar (fun _ : Fin K => min (d1 κ) d2) σ) ∧
        ∀ (d : Fin K → ℝ) (σ : AddictivePlatforms.Compete.ConsumerStrategy K), IsSPE (uOf v) C γ κ Abar d σ →
          ∀ k, d k = min (d1 κ) d2) ∧
      ∃ κE : ℝ, ∀ κ : ℝ, 0 < κ → (min (d1 κ) d2 = d2 ↔ κ ≤ κE) := by sorry

end AddictivePlatforms.Costly

