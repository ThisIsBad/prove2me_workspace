import Definitions.Def_ColemanMandula_Scattering

open Matrix
open scoped Kronecker

namespace ColemanMandula

theorem lemma3_rotated_forward_amplitude (D : ScatteringData) (hana : D.ElasticAnalytic)
    (hscat : D.ScatteringOccurs) (k l : D.Shell) (p q : FourVec) (hpq : D.GoodPair k l p q)
    (X : Matrix (Fin 4) (Fin 4) ℝ) (hX : IsLorentzGen X) (hXP : X *ᵥ (p + q) = 0) :
    ∃ θ₀ > 0, ∀ θ ∈ Set.Icc 0 θ₀, ∀ v : Fin (D.mult k) × Fin (D.mult l) → ℂ, v ≠ 0 →
      star ((D.wigner k (lorentzExp X θ) p ⊗ₖ D.wigner l (lorentzExp X θ) q) *ᵥ v) ⬝ᵥ
        (D.T k l k l p q (lorentzExp X θ *ᵥ p) (lorentzExp X θ *ᵥ q) *ᵥ v) ≠ 0 := by
  sorry

end ColemanMandula

