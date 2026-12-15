import Mathlib
import Definitions.Def_DistMapClust_Main_Selection

namespace DistMapClust.Main

/-- Lemma 4.7 (p. 49), for `ε` sufficiently small (a universal `ε₀ > 0`). For an `ε`-nice instance
with values `u(p, ℓ)ᵢ = (1 + ε)^{v(p,ℓ)ᵢ} aᵢ`, a selection `σ` and an `ε`-nice count `c ≥ c_σ`, there
is an `ε`-nice selection `σ'` with respect to `c`. -/
theorem lemma_4_7 :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ I : SelInstance, I.Valid → I.IsNice ε →
      ∀ (a : Fin I.d → ℝ) (v : Fin I.n → Fin I.ψ → Fin I.d → ℕ), I.NiceRep ε a v →
      ∀ (σ : Fin I.n → Fin I.ψ) (c : Fin I.d → ℕ → ℕ), I.IsNiceCount ε c →
        (∀ i j, j ≤ I.bb ε → I.selCount v σ i j ≤ c i j) →
        ∃ σ' : Fin I.n → Fin I.ψ, I.IsNiceSelection ε v c σ' := by sorry

end DistMapClust.Main

