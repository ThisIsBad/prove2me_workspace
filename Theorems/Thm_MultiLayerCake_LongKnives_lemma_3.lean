import Mathlib
import Definitions.Def_MultiLayerCake_LongKnives_Model

namespace MultiLayerCake.LongKnives

/-- Lemma 3, p. 8: the encoding is continuous — if points `x⁽ᵗ⁾` of `‖Δ_{2q−1,q}‖` converge to
`x⁽∞⁾ ∈ ‖Δ_{2q−1,q}‖`, then the multi-divisions `A(x⁽ᵗ⁾)` converge to `A(x⁽∞⁾)` for the
pseudo-metric `d`. -/
theorem lemma_3 {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {m : ℕ}
    (𝔓 : Procedure G) (h : Fin m → G) (hh : Function.Injective h)
    (x : ℕ → V G → ℝ) (xInf : V G → ℝ) (hx : ∀ t, x t ∈ chessboard G)
    (hxInf : xInf ∈ chessboard G) (hlim : Filter.Tendsto x Filter.atTop (nhds xInf)) :
    Converges (fun t => encode 𝔓 h (x t)) (encode 𝔓 h xInf) := by sorry

end MultiLayerCake.LongKnives

