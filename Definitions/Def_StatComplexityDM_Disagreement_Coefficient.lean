import Mathlib
import Definitions.Def_StatComplexityDM_LowerBound_Core

namespace StatComplexityDM.Disagreement

/-- Expectation `E_{π∼ρ}[φ(π)]` under a finitely supported distribution on the decision space
`Act`, given as a weighted family `ρ = Σ_k ρw k · δ_{ρpt k}` (footnote 5, p. 11). -/
def distExp {κ Act : Type*} [Fintype κ] (ρw : κ → ℝ) (ρpt : κ → Act) (φ : Act → ℝ) : ℝ :=
  ∑ k, ρw k * φ (ρpt k)

open Classical in
/-- Probability `P_{π∼ρ}(A)` of an event `A ⊆ Act` under the weighted family `ρ = Σ_k ρw k · δ_{ρpt k}`. -/
noncomputable def distProb {κ Act : Type*} [Fintype κ] (ρw : κ → ℝ) (ρpt : κ → Act)
    (A : Act → Prop) : ℝ :=
  ∑ k, ρw k * (if A (ρpt k) then 1 else 0)

/-- The disagreement event of Definition 6.3, (71), p. 45, at scales `Δ, ε`:
`∃ f ∈ F, |f(π)| > Δ ∧ E_{π′∼ρ}[f²(π′)] ≤ ε²`. The inner expectation is over an independent copy
`π′ ∼ ρ` of the decision (the page reuses the letter `π`). -/
def disagreeEvent {κ Act : Type*} [Fintype κ] (F : Set (Act → ℝ)) (Δ ε : ℝ)
    (ρw : κ → ℝ) (ρpt : κ → Act) (π : Act) : Prop :=
  ∃ f ∈ F, Δ < |f π| ∧ distExp ρw ρpt (fun π' => f π' ^ 2) ≤ ε ^ 2

/-- The (scale-sensitive) disagreement coefficient, Definition 6.3, (71), p. 45:
`θ(F, Δ₀, ε₀; ρ) = sup_{Δ ≥ Δ₀, ε ≥ ε₀} {(Δ²/ε²) · P_{π∼ρ}(∃ f ∈ F : |f(π)| > Δ, E_{π′∼ρ}[f²(π′)] ≤ ε²)} ∨ 1`.
The supremum is the real `sSup`; it is a genuine supremum (the set is nonempty and bounded above)
whenever `Δ₀ > 0`, `ε₀ > 0` and `F` is uniformly bounded. -/
noncomputable def disagreementCoeff {κ Act : Type*} [Fintype κ] (F : Set (Act → ℝ)) (Δ₀ ε₀ : ℝ)
    (ρw : κ → ℝ) (ρpt : κ → Act) : ℝ :=
  max (sSup {x : ℝ | ∃ Δ ε : ℝ, Δ₀ ≤ Δ ∧ ε₀ ≤ ε ∧
    x = Δ ^ 2 / ε ^ 2 * distProb ρw ρpt (disagreeEvent F Δ ε ρw ρpt)}) 1

/-- The shifted class `F − g = {π ↦ f(π) − g(π) : f ∈ F}` (as in `F_M − f^M`, (72), p. 45). -/
def shiftClass {Act : Type*} (F : Set (Act → ℝ)) (g : Act → ℝ) : Set (Act → ℝ) :=
  (fun f π => f π - g π) '' F

/-- The objective of the prior-dependent square-loss DEC (70), p. 45, with `D = D_Sq`
(`D_Sq(M(π), M̄(π)) = (f^M(π) − f^{M̄}(π))²`, p. 28), for a finitely supported prior
`µ = Σ_i w i · δ_{M_i}` (models entering only through their mean rewards `fM i = f^{M_i}` and
decisions `piM i = π_{M_i}`), a reference mean reward `fbar = f^{M̄}`, and a finitely supported
decision distribution `p = Σ_k pw k · δ_{ppt k}`:
`E_{M∼µ} E_{π∼p}[f^M(π_M) − f^M(π) − γ · (f^M(π) − f^{M̄}(π))²]`. -/
def sqDecObjective {ι κ Act : Type*} [Fintype ι] [Fintype κ] (w : ι → ℝ) (fM : ι → Act → ℝ)
    (piM : ι → Act) (fbar : Act → ℝ) (γ : ℝ) (pw : κ → ℝ) (ppt : κ → Act) : ℝ :=
  ∑ i, w i * ∑ k, pw k * (fM i (piM i) - fM i (ppt k) - γ * (fM i (ppt k) - fbar (ppt k)) ^ 2)

end StatComplexityDM.Disagreement
