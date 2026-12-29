import Mathlib
import Definitions.Def_AddictivePlatforms_Costly_Model

open Set Filter Topology
open scoped ENNReal

namespace AddictivePlatforms.Costly

/-- Proposition 5 (p. 17). Under the standing hypotheses of §5 with `K ≥ 2` platforms:
(i) for every cost scale `κ > 0` and every cap `Ā > 0` (`Ā = ∞` allowed) there is a positive
addictiveness `d` such that the profile in which every platform chooses `d` is supported by an
equilibrium, and in every equilibrium every platform chooses `d`;
(ii) for every `κ > 0` and `Ā > 0` a joint-profit maximizing outcome exists;
(iii) for every cap `Ā > 0` (`Ā = ∞` allowed) there is `κ* ≥ 0` such that for every `κ > 0`:
in every joint-profit maximizing outcome and every equilibrium, each `d_k` is (weakly) lower and
consumer surplus (weakly) higher under the joint-profit maximizing outcome, if and only if
`κ ≥ κ*`. -/
theorem proposition_5 (v C γ g : ℝ → ℝ) (K : ℕ) (hK : 2 ≤ K) (hS : Standing v C γ g K) :
    (∀ κ : ℝ, 0 < κ → ∀ Abar : ℝ≥0∞, 0 < Abar →
      ∃ x : ℝ, 0 < x ∧
        (∃ σ : AddictivePlatforms.Compete.ConsumerStrategy K, IsSPE (uOf v) C γ κ Abar (fun _ : Fin K => x) σ) ∧
        ∀ (d : Fin K → ℝ) (σ : AddictivePlatforms.Compete.ConsumerStrategy K), IsSPE (uOf v) C γ κ Abar d σ →
          ∀ k, d k = x) ∧
    (∀ κ : ℝ, 0 < κ → ∀ Abar : ℝ≥0∞, 0 < Abar →
      ∃ (d : Fin K → ℝ) (σ : AddictivePlatforms.Compete.ConsumerStrategy K), IsJPM (uOf v) C γ κ Abar d σ) ∧
    ∀ Abar : ℝ≥0∞, 0 < Abar → ∃ κstar : ℝ, 0 ≤ κstar ∧ ∀ κ : ℝ, 0 < κ →
      ((∀ (dJ : Fin K → ℝ) (σJ : AddictivePlatforms.Compete.ConsumerStrategy K), IsJPM (uOf v) C γ κ Abar dJ σJ →
          ∀ (dE : Fin K → ℝ) (σE : AddictivePlatforms.Compete.ConsumerStrategy K), IsSPE (uOf v) C γ κ Abar dE σE →
            (∀ k, dJ k ≤ dE k) ∧
              AddictivePlatforms.Compete.consumerSurplus (uOf v) C dE σE ≤ AddictivePlatforms.Compete.consumerSurplus (uOf v) C dJ σJ) ↔
        κstar ≤ κ) := by sorry

end AddictivePlatforms.Costly

