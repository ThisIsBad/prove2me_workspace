import Mathlib
import Definitions.Def_QuadExt_Main_Sources
import Definitions.Def_NMAffExt_LBP_Basic
import Definitions.Def_NMAffExt_LBP_NonMalleable

open Matrix

namespace NMAffExt.LBP

/-- **Lemma A.3.** Let `F` be `(k, ε)` non-malleable against globally fixed-point-free affine
involutions, `u ≠ 0`, `h(x) = (−1)^{⟨u, F(x)⟩}`. If affine `B, B' : 𝔽₂ᵈ → 𝔽₂ⁿ` satisfy
`Q₀B = Q₀B' = J` for linear maps `Q₀`, `J` of rank `q ≥ k + 1`, and
`c = Pr_{a∼U_d}[B(a) = B'(a)]`, then `|E_a h(B(a)) h(B'(a)) − c| ≤ 2ε(1 − c)`. -/
theorem lemma_A_3 (n m k d q r : ℕ) (ε : ℝ) (F : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (hF : IsNMAffExtInv k ε F) (u : Fin m → ZMod 2) (hu : u ≠ 0)
    (B B' : (Fin d → ZMod 2) → (Fin n → ZMod 2))
    (hB : QuadExt.Main.IsAffineMap B) (hB' : QuadExt.Main.IsAffineMap B')
    (Q₀ : Matrix (Fin r) (Fin n) (ZMod 2)) (J : Matrix (Fin r) (Fin d) (ZMod 2))
    (hQ₀ : Q₀.rank = q) (hJ : J.rank = q) (hq : k + 1 ≤ q)
    (hQB : ∀ a, Q₀ *ᵥ B a = J *ᵥ a) (hQB' : ∀ a, Q₀ *ᵥ B' a = J *ᵥ a) :
    |avg (fun a : Fin d → ZMod 2 => sgn (ip u (F (B a))) * sgn (ip u (F (B' a)))) -
        avg (fun a : Fin d → ZMod 2 => if B a = B' a then (1 : ℝ) else 0)| ≤
      2 * ε * (1 - avg (fun a : Fin d → ZMod 2 => if B a = B' a then (1 : ℝ) else 0)) := by sorry

end NMAffExt.LBP

