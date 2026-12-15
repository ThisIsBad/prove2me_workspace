import Mathlib
import Definitions.Def_PairwiseRealize_Model

namespace PairwiseRealize

/-- **§2.1, p.3 (PDF p.4): the coordinates `v_x = T w_x`, invertibility of `T`, and fractional
feasibility.** K. Shi, H. Sun, *Robust Exact Realization of Pairwise Boolean Statistics*, STOC 2027
submission (manuscript sha256 62090516…), §2.1, printed p.3 (PDF p.4), and §A.3, printed p.13
(PDF p.14): "The feature vectors in (2.1) satisfy v_x = Tw_x, where T is the fixed invertible
integer matrix induced by σᵢ = 2xᵢ − 1 and σᵢσⱼ = 4xᵢxⱼ − 2xᵢ − 2xⱼ + 1." "The zonotope P_U is the
image of the fractional cube [−1, 1]^U under a ↦ Σ_{x∈U} a_x v_x. Thus y_U ∈ P_U is exactly the
fractional-feasibility condition."

1. `v_x = T w_x` for every row `x`;
2. `T` is injective on `ℝ^m` (so invertible);
3. for every `U ⊆ V` and every integer target `b`, `y_U ∈ P_U` if and only if
   `b = Σ_{x∈U} p_x w_x` for some `p ∈ [0, 1]^U`. -/
theorem sec_2_1_fractional_feasibility (n : ℕ) :
    (∀ x : Row n, vvec n x = Tmap n (wvec n x)) ∧
    Function.Injective (Tmap (R := ℝ) n) ∧
    ∀ (U : Finset (Row n)) (b : Feat n → ℤ),
      centered n U b ∈ zonotope n U ↔
        ∃ p : Row n → ℝ, (∀ x ∈ U, p x ∈ Set.Icc (0 : ℝ) 1) ∧
          (fun f => (b f : ℝ)) = ∑ x ∈ U, p x • wR n x := by sorry

end PairwiseRealize

