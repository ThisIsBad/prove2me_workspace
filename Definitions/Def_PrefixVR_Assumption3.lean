import Mathlib
import Definitions.Def_ConvexOptAlg_SmoothGD_Defs
import Definitions.Def_KatyushaNs_favg
import Definitions.Def_PrefixVR_Variation

namespace PrefixVR

/-- **Assumption 3.** Jiang, Wang, Yang, Li, Zhang (manuscript, sha256 ed33106a…), Assumption 3,
p.4: "The average function f is L_f-smooth, where L_f > 0. For some δ ≥ 0 and all x, y ∈ ℝᵈ,
(2) holds."

`Assumption3 fi g Lf δ` says: each component `fi i` has gradient `g i x` at every `x` (the
gradients `∇fᵢ` named in (2) exist); `Lf > 0`; the average `f = (1/n) ∑ᵢ fᵢ` is `Lf`-smooth with
gradient map `gradAvg g` (differentiable with `Lf`-Lipschitz gradient, the published
`ConvexOptAlg.SmoothGD.IsBetaSmooth`); `δ ≥ 0`; and (2) holds (`Variation g δ`).

**Formalization Note.** `ℝᵈ` is `EuclideanSpace ℝ (Fin d)`, components are `Fin n`, and
`f = KatyushaNs.favg fi`. Since each `fi i` has gradient `g i x`, the gradient of `f` is
necessarily `gradAvg g x`, so the smoothness clause adds no condition beyond "f is
`Lf`-smooth". -/
def Assumption3 {n d : ℕ} (fi : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (Lf δ : ℝ) : Prop :=
  (∀ i x, HasGradientAt (fi i) (g i x) x) ∧ 0 < Lf ∧
    ConvexOptAlg.SmoothGD.IsBetaSmooth (KatyushaNs.favg fi) (gradAvg g) Lf ∧
    0 ≤ δ ∧ Variation g δ

end PrefixVR
