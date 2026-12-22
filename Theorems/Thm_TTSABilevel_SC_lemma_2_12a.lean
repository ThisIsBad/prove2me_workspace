import Mathlib
import Definitions.Def_TTSABilevel_SC_Setting

namespace TTSABilevel.SC

theorem lemma_2_12a {d1 d2 : ℕ} (X : Set (E1 d1))
    (hd1 : 0 < d1) (hd2 : 0 < d2)
    (f g : E1 d1 → E2 d2 → ℝ) (ystar : E1 d1 → E2 d2)
    (Lfx Lfy Lfybar Cfy Lg μg Lgxy Lgyy Lgxybar Lgyybar Cgxy : ℝ)
    (hclosed : IsClosed X) (hconvex : Convex ℝ X)
    (hf1 : ContDiff ℝ 1 (Function.uncurry f))
    (h1 : Asm1 f X Lfx Lfy Lfybar Cfy)
    (h2 : Asm2 g X Lg μg Lgxy Lgyy Lgxybar Lgyybar Cgxy)
    (hinner : IsInnerSol g X ystar) :
    (∀ x ∈ X, ∀ y,
      ‖surr f g x y - gradEll f g ystar x‖ ≤
        Lconst Lfx Lfy Cgxy μg Cfy Lgxy Lgyy * ‖ystar x - y‖) ∧
    (∀ x1 ∈ X, ∀ x2 ∈ X,
      ‖ystar x1 - ystar x2‖ ≤ Lyconst Cgxy μg * ‖x1 - x2‖) := by sorry

end TTSABilevel.SC

