import Mathlib
import Definitions.Def_PrefixMixLearn_Proper_TwoPaths
set_option autoImplicit false
set_option synthInstance.maxSize 1024
open TwoPaths PrefixMixLearn.Proper Finset
open scoped Classical

theorem PrefixMixLearn.Proper.high_signal_candidate {T M B : ℕ} {α τ η w S : ℝ} {P : Cube T → ℝ} (g : Radius T M B α τ) (c : Strong α τ η w S)
    (lp : IsLaw P) (fp : FullSupport P) (ν μ : Fin T → ℝ) (hν : InBox α ν) (hμ : InBox α μ)
    (sep : S=min 1 (l2 (fun i => μ i-ν i))) (close : tv P (mixLaw w ν μ) ≤ η)
    (j : ℕ) (hj : j ≤ 2^B) (ej : w=val B j)
    (grid0 : ∀ i, ∃ x : ℕ, x ≤ 2^B ∧ ν i=val B x) (grid1 : ∀ i, ∃ x : ℕ, x ≤ 2^B ∧ μ i=val B x) :
    ∃ A : Finset (Set (Cube T)), A.card ≤ 3+2^(3*T)*2+Fintype.card (TestPair T B)*2 ∧
      ∀ (Z : Data T M) (F), clean (τ^256) F P Z → Observes B τ P F → Hits P τ Z.1 A →
        ∃ y, Allowed y ∧ α^5 * tv (mixLaw w ν μ) (mixOfCode (candidate B α Z y)) ≤ (2^72+1)*η := by sorry

