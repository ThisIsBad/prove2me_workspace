import Mathlib
import Definitions.Def_ExtFSMFG_Existence_Model

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace ExtFSMFG.Existence

noncomputable section

variable {m : ℕ} {T : ℝ≥0}

/-- The pathwise stochastic integral `∫ₜᵀ Z*_s · d𝓜_s` against the martingale of (1),
`𝓜_t = X_t − X_0 − ∫₀ᵗ Q⁰ · X_{s−} ds` (states as basis vectors of `ℝᵐ`):
`Σ_{t<s≤T, X_s≠X_{s−}} Z*_s (X_s − X_{s−}) − ∫ₜᵀ Z*_s · Q⁰ · X_{s−} ds`. -/
def stochIntM (T : ℝ≥0) (Z : ℝ≥0 → Omega m T → (Fin m → ℝ)) (t : ℝ≥0) (ω : Omega m T) : ℝ :=
  (∑ᶠ (s : ℝ≥0) (_ : s ∈ jumpSet ω ∧ t < s), (Z s ω (Xc s ω) - Z s ω (Xm s ω))) -
    ∫ s in Set.Ioc (t : ℝ) T, ∑ j, Z s.toNNReal ω j * Q0 m j (Xm s.toNNReal ω)

/-- `(Y, Z)` solves the BSDE (17) (p. 7) with terminal condition `ξ` and driver `F(ω, t, y, z)`:
`Y` is adapted and càdlàg on `[0, T]`, `Z` is predictable, `E∫₀ᵀ |Y_t|² dt < ∞`,
`E∫₀ᵀ ‖Z_t‖²_{X_{t−}} dt < ∞`, and `P`-a.s., for every `t ∈ [0, T]`,
`Y_t = ξ + ∫ₜᵀ F(ω, s, Y_s, Z_s) ds − ∫ₜᵀ Z*_s · d𝓜_s`. -/
def SolvesBSDE (P : Measure (Omega m T)) (ξ : Omega m T → ℝ)
    (F : Omega m T → ℝ≥0 → ℝ → (Fin m → ℝ) → ℝ)
    (Y : ℝ≥0 → Omega m T → ℝ) (Z : ℝ≥0 → Omega m T → (Fin m → ℝ)) : Prop :=
  StronglyAdapted (filt m T) Y ∧
  (∀ ω, (∀ t < T, ContinuousWithinAt (fun s => Y s ω) (Set.Ici t) t) ∧
    ∀ t ≤ T, 0 < t → ∃ y, Tendsto (fun s => Y s ω) (𝓝[<] t) (𝓝 y)) ∧
  IsStronglyPredictable (filt m T) Z ∧
  (∫⁻ ω, (∫⁻ t in Set.Icc (0 : ℝ) T, ENNReal.ofReal (|Y t.toNNReal ω| ^ 2)) ∂P) < ∞ ∧
  (∫⁻ ω, (∫⁻ t in Set.Icc (0 : ℝ) T,
      ENNReal.ofReal (seminormE (Xm t.toNNReal ω) (Z t.toNNReal ω) ^ 2)) ∂P) < ∞ ∧
  ∀ᵐ ω ∂P, ∀ t ≤ T,
    Y t ω = ξ ω + (∫ s in Set.Ioc (t : ℝ) T, F ω s.toNNReal (Y s.toNNReal ω) (Z s.toNNReal ω)) -
      stochIntM T Z t ω

/-- Uniqueness of BSDE solutions in the sense of Lemma 3.1 (p. 8): any two solutions have
indistinguishable `Y` and `E∫₀ᵀ ‖Z¹_t − Z²_t‖²_{X_{t−}} dt = 0`. -/
def BSDEUnique (P : Measure (Omega m T)) (ξ : Omega m T → ℝ)
    (F : Omega m T → ℝ≥0 → ℝ → (Fin m → ℝ) → ℝ) : Prop :=
  ∀ Y₁ Z₁ Y₂ Z₂, SolvesBSDE P ξ F Y₁ Z₁ → SolvesBSDE P ξ F Y₂ Z₂ →
    (∀ᵐ ω ∂P, ∀ t ≤ T, Y₁ t ω = Y₂ t ω) ∧
    (∫⁻ ω, (∫⁻ t in Set.Icc (0 : ℝ) T,
      ENNReal.ofReal (seminormE (Xm t.toNNReal ω) (Z₁ t.toNNReal ω - Z₂ t.toNNReal ω) ^ 2)) ∂P) = 0

/-- The feedback control `α̂_t := â(t, X_{t−}, Z_t, p_t)` of (30) on `[0, T]` (set to `0` after `T`,
where it plays no role). -/
def ahatProc {l : ℕ}
    (ahat : ℝ≥0 → Fin m → (Fin m → ℝ) → (Fin m → ℝ) → EuclideanSpace ℝ (Fin l))
    (Z : ℝ≥0 → Omega m T → (Fin m → ℝ)) (p : ℝ≥0 → Fin m → ℝ) :
    ℝ≥0 → Omega m T → EuclideanSpace ℝ (Fin l) :=
  fun t ω => if t ≤ T then ahat t (Xm t ω) (Z t ω) (p t) else 0

end

end ExtFSMFG.Existence
