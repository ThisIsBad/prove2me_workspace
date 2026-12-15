import Mathlib
import Definitions.Def_ParallelLpSCO_EpochDA_Basics

open MeasureTheory

namespace ParallelLpSCO.EpochDA

/-- Lemma 26 (p. 64). Under Problem 1 with `L > 0`, for `c ∈ ℝ^d` and `R > 0`, the penalized
function `F(x) = f(x) + 2L(‖x − c‖_p − R)_+` is convex and `3L`-Lipschitz for `‖·‖_p`; the radial
projection `y_{c,R}` of a point `y` with `‖y − c‖_p ≥ R` lies on the sphere and satisfies
`f(y_{c,R}) ≤ f(y) + 2L(‖y − c‖_p − R)_+ − L(‖y − c‖_p − R)`; `F` attains its minimum, and every
global minimizer `x⋆` lies in `B_p(c, R)`, has `F(x⋆) = f(x⋆)` and minimizes `f` over `B_p(c, R)`;
and adding any deterministic subgradient `v(x)` of the penalty to `g(x)` gives a Problem 1 oracle
for `F` with constant `4L`. -/
theorem lemma_26 (p : ℝ) (hp : 2 ≤ p) (d : ℕ) (f : Vec d → ℝ) (hf : ConvexOn ℝ Set.univ f)
    (L : ℝ) (hL : 0 < L) (g : Oracle d) (hg : IsGradOracle p L f g) (c : Vec d) (R : ℝ)
    (hR : 0 < R) :
    let pen : Vec d → ℝ := fun x => 2 * L * max (lpNorm p (x - c) - R) 0
    let F : Vec d → ℝ := fun x => f x + pen x
    (ConvexOn ℝ Set.univ F ∧ ∀ x y, |F x - F y| ≤ 3 * L * lpNorm p (x - y)) ∧
    (∀ y, R ≤ lpNorm p (y - c) →
      lpNorm p ((c + (R / lpNorm p (y - c)) • (y - c)) - c) = R ∧
      f (c + (R / lpNorm p (y - c)) • (y - c)) ≤ f y + pen y - L * (lpNorm p (y - c) - R)) ∧
    (∃ xstar, ∀ x, F xstar ≤ F x) ∧
    (∀ xstar, (∀ x, F xstar ≤ F x) →
      lpNorm p (xstar - c) ≤ R ∧ F xstar = f xstar ∧ ∀ x ∈ lpBall p c R, f xstar ≤ f x) ∧
    (∀ v : Vec d → Vec d, (∀ x, IsSubgrad pen x (v x)) →
      IsGradOracle p (4 * L) F (fun x u => g x u + v x)) := by sorry

end ParallelLpSCO.EpochDA

