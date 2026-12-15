import Definitions.Def_QuantumLeash_RepeatedTest

set_option autoImplicit false

open scoped ComplexOrder

namespace QuantumLeash

open QAlgorithms TightPQRepetition.Main

/-- **Theorem 3 (Repeated history-state test)**, Kalai–Khurana–Raizes, arXiv:2610.31775 (version
of 2026-11-03, sha256 fee8507d…), pp. 28–29 (PDF pp. 31–32).

Part 1: for projectors `Π_0, …, Π_{M−1}` with `H = Σ_j Π_j ⪰ γ(I − G)`, `G` the projector onto
`ker H` and `0 < γ ≤ M`, and a unit vector `ψ`, the `r`-fold repeated test satisfies
`p_acc − ‖Gψ‖² ≤ (1 − γ/M)^r ≤ e^{−γr/M}` and, if `Gψ ≠ 0`, with `h = Gψ/‖Gψ‖`,
`½‖ρ_acc − |h⟩⟨h|‖₁ ≤ √(e^{−γr/M}/p_acc)`.

Part 2 ("Consequently"): for families with `γ = c/(T+1)²` and `r = M(T+1)²λ`, if
`p_acc ≥ 1/poly(λ)` (for all sufficiently large `λ`) then `ρ_acc` is negligibly close to a unit
vector of `ker H`.

**Formalization Note.** Generalized from the Feynman–Kitaev projectors of a `𝒢_XZ` circuit to any
projector family satisfying the spectral bound that Theorem 2 [KSV02, CLN18] provides for them;
the conditions `γ ≤ M` and `ker H ≠ 0` hold automatically in the source's instance. -/
theorem theorem_3 :
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (M : ℕ) (Pj : Fin M → Mat ι) (G : Mat ι) (γ : ℝ)
        (r : ℕ) (ψ : EuclideanSpace ℂ ι),
        1 ≤ M → (∀ j, (Pj j).IsHermitian ∧ Pj j * Pj j = Pj j) → IsKerProj (∑ j, Pj j) G →
        0 < γ → γ ≤ M → ((∑ j, Pj j) - (γ : ℂ) • (1 - G)).PosSemidef → IsState ψ →
        pAcc Pj r ψ - ‖act G ψ‖ ^ 2 ≤ (1 - γ / M) ^ r ∧
        (1 - γ / M) ^ r ≤ Real.exp (-(γ * r / M)) ∧
        (act G ψ ≠ 0 →
          (1 / 2 : ℝ) * WildeQIT.traceNorm (rhoAcc Pj r ψ - proj (‖act G ψ‖⁻¹ • act G ψ)) ≤
            Real.sqrt (Real.exp (-(γ * r / M)) / pAcc Pj r ψ))) ∧
    (∀ (ι : ℕ → Type) [∀ l, Fintype (ι l)] [∀ l, DecidableEq (ι l)] (M T : ℕ → ℕ)
        (Pj : (l : ℕ) → Fin (M l) → Mat (ι l)) (G : (l : ℕ) → Mat (ι l)) (c : ℝ)
        (ψ : (l : ℕ) → EuclideanSpace ℂ (ι l)) (p : ℕ → ℕ),
        0 < c → (∀ l, 1 ≤ M l) → (∀ l j, (Pj l j).IsHermitian ∧ Pj l j * Pj l j = Pj l j) →
        (∀ l, IsKerProj (∑ j, Pj l j) (G l)) → (∀ l, G l ≠ 0) →
        (∀ l, c / ((T l : ℝ) + 1) ^ 2 ≤ M l) →
        (∀ l, ((∑ j, Pj l j) - ((c / ((T l : ℝ) + 1) ^ 2 : ℝ) : ℂ) • (1 - G l)).PosSemidef) →
        (∀ l, IsState (ψ l)) → PolyBound p → (∀ l, 0 < p l) →
        (∃ l0 : ℕ, ∀ l, l0 ≤ l → 1 / (p l : ℝ) ≤ pAcc (Pj l) (M l * (T l + 1) ^ 2 * l) (ψ l)) →
        ∃ h : (l : ℕ) → EuclideanSpace ℂ (ι l), (∀ l, IsState (h l) ∧ act (G l) (h l) = h l) ∧
          Negligible fun l => (1 / 2 : ℝ) *
            WildeQIT.traceNorm (rhoAcc (Pj l) (M l * (T l + 1) ^ 2 * l) (ψ l) - proj (h l))) := by sorry

end QuantumLeash

