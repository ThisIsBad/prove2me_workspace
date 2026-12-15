import Mathlib
import Definitions.Def_PinningSync_Tree_Setting

open Matrix Kronecker Filter Topology

namespace PinningSync.Tree

theorem display_4_10 {N n M : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (K Γ : Matrix (Fin n) (Fin n) ℝ) (hA1 : PinningSync.Strong.Assumption1 f K Γ) (hΓ : Γ.PosDef)
    (hKΓ : K * Γ = Γ * K) (θ : ℝ) (hθ : PinningSync.Strong.IsLamMax ((1 / 2 : ℝ) • (K + Kᵀ)) θ) (c : ℝ)
    (G : Matrix (Fin N) (Fin N) ℝ) (hG : PinningSync.Strong.IsCouplingMatrix G) (d : Fin N → ℝ)
    (blk : Fin N → Fin M) (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i)
    (Δ : Fin M → ℝ) (hΔ : ∀ j, 0 < Δ j)
    (s : ℝ → Fin n → ℝ) (x : ℝ → Fin N → Fin n → ℝ)
    (hs : PinningSync.Strong.IsIsolatedSolution f s) (hx : PinningSync.Strong.IsControlledSolution f c G Γ d s x) :
    let e : ℝ → Fin N → Fin n → ℝ := fun t i => x t i - s t
    let w : Fin N → ℝ := fun i => Δ (blk i) * π i
    let V : ℝ → ℝ := fun t => ∑ i, w i * (e t i ⬝ᵥ e t i)
    let Gbar : Matrix (Fin N) (Fin N) ℝ := G - diagonal d
    let A : Matrix (Fin N) (Fin N) ℝ := c • Gbar + θ • (1 : Matrix (Fin N) (Fin N) ℝ)
    let Mq : Matrix (Fin N) (Fin N) ℝ := diagonal w * A + Aᵀ * diagonal w
    ∀ t : ℝ, 0 ≤ t → ∃ v : ℝ, HasDerivWithinAt V v (Set.Ici 0) t ∧
      v ≤ (fun p : Fin N × Fin n => e t p.1 p.2) ⬝ᵥ
        ((Mq ⊗ₖ Γ) *ᵥ fun p : Fin N × Fin n => e t p.1 p.2) := by sorry

end PinningSync.Tree

