import Definitions.Def_ClonableQMASep_Main_QueryModel

set_option autoImplicit false

namespace ClonableQMASep.Main

/-- Lemma 1 (Hybrid Lemma [BBBV97], p. 11). Let `f, g : X → {0,1}^r` agree outside `S`, and let
`A` be a `T`-query algorithm started from a unit vector `ψ₀`. With `p_t(S)` the query weight on `S`
of the state immediately before the `t`-th query in the `f`-execution,
`D(ρ^f, ρ^g) ≤ 2 ∑_t √p_t(S) ≤ 2 (T ∑_t p_t(S))^{1/2}`, and the same bound holds for the
difference of the probabilities of every projective acceptance event. -/
theorem lemma_1 {X W : Type} [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W] {r : ℕ}
    (f g : X → (Fin r → ZMod 2)) (S : Set X) (hfg : ∀ x, x ∉ S → f x = g x)
    (A : QueryAlgo X (Fin r → ZMod 2) W) (ψ₀ : X × (Fin r → ZMod 2) × W → ℂ)
    (hψ₀ : ∑ q, Complex.normSq (ψ₀ q) = 1) :
    traceDist (pureDM (stepState A f ψ₀ A.T)) (pureDM (stepState A g ψ₀ A.T)) ≤
        2 * ∑ t : Fin A.T, Real.sqrt (queryWeight S (stepState A f ψ₀ t.val)) ∧
      2 * ∑ t : Fin A.T, Real.sqrt (queryWeight S (stepState A f ψ₀ t.val)) ≤
        2 * Real.sqrt ((A.T : ℝ) * ∑ t : Fin A.T, queryWeight S (stepState A f ψ₀ t.val)) ∧
      ∀ P : Matrix (X × (Fin r → ZMod 2) × W) (X × (Fin r → ZMod 2) × W) ℂ, IsProjector P →
        |projProb P (stepState A f ψ₀ A.T) - projProb P (stepState A g ψ₀ A.T)| ≤
          2 * ∑ t : Fin A.T, Real.sqrt (queryWeight S (stepState A f ψ₀ t.val)) := by sorry

end ClonableQMASep.Main

