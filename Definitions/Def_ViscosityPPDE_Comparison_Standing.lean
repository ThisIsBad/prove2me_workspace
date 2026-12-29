import Mathlib
import Definitions.Def_Peng1990_SMP_Stochastic
import Definitions.Def_ViscosityPPDE_Comparison_Calculus

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace ViscosityPPDE.Comparison

variable {d : ℕ} {T : ℝ≥0}

/-- Assumption 4.2. (i) `f` is bounded, `𝔽`-progressively measurable, continuous in `t`, uniformly
continuous in `ω` (one modulus, uniform in `(t, y, z)`, for `‖·‖_T`), and uniformly Lipschitz in
`(y, z)` with constant `L₀ > 0`: `|f(t,ω,y,z) − f(t,ω,y',z')| ≤ L₀ (|y − y'| + |z − z'|)`.
(ii) `g` is bounded and uniformly continuous in `ω` for `‖·‖_T`. -/
structure Assumption42 (f : ℝ≥0 → Omega d T 0 → ℝ → Rd d → ℝ) (g : Omega d T 0 → ℝ)
    (L0 : ℝ) : Prop where
  f_bdd : ∃ C, ∀ t ω y z, t ≤ T → |f t ω y z| ≤ C
  f_prog : ∀ y z, IsProg T 0 (fun s ω => f s ω y z)
  f_cont_t : ∀ ω y z, ContinuousOn (fun s => f s ω y z) (Set.Icc 0 T)
  f_unif_ω : ∀ ε > 0, ∃ δ > 0, ∀ t (ω ω' : Omega d T 0) y z, t ≤ T →
    SupNormLt T (ω.1 - ω'.1) δ → |f t ω y z - f t ω' y z| < ε
  L0_pos : 0 < L0
  f_lip : ∀ t ω y y' z z', t ≤ T → |f t ω y z - f t ω y' z'| ≤ L0 * (|y - y'| + ‖z - z'‖)
  g_bdd : ∃ C, ∀ ω, |g ω| ≤ C
  g_unif : ∀ ε > 0, ∃ δ > 0, ∀ ω ω' : Omega d T 0, SupNormLt T (ω.1 - ω'.1) δ → |g ω - g ω'| < ε

/-- Assumption 4.4: `f̂ : Λ̂ × ℝ × ℝ^d → ℝ` with (i) `f̂ = f` on `Λ × ℝ × ℝ^d`; (ii) `f̂` bounded,
`f̂(·, y, z) ∈ C^0(Λ̂)` for each fixed `(y, z)`, and `f̂` uniformly Lipschitz in `(y, z)`. -/
structure Assumption44 (f : ℝ≥0 → Omega d T 0 → ℝ → Rd d → ℝ)
    (fhat : ℝ≥0 → (ℝ≥0 → Rd d) → ℝ → Rd d → ℝ) : Prop where
  ext : ∀ t (ω : Omega d T 0) y z, t ≤ T → fhat t ω.1 y z = f t ω y z
  bdd : ∃ C, ∀ t ω y z, t ≤ T → ω ∈ OmegaHatSet d T 0 → |fhat t ω y z| ≤ C
  cont : ∀ y z, IsC0Hat T 0 (fun s ω => fhat s ω y z)
  lip : ∃ L, ∀ t ω y y' z z', t ≤ T → ω ∈ OmegaHatSet d T 0 →
    |fhat t ω y z - fhat t ω y' z'| ≤ L * (|y - y'| + ‖z - z'‖)

/-- `u` is `u⁰` of (4.2)–(4.3): for every `(t, ω) ∈ Λ` there is a solution `(Y, Z)` of the BSDE
`Y_s = g^{t,ω}(B^t) + ∫_s^T f^{t,ω}(r, B^t, Y_r, Z_r) dr − ∫_s^T Z_r dB^t_r` under `P^t_0` for the
filtration `𝔽^t` (Peng's `SolvesBSDE`, scalar `Y`, generator `0` before `t`), with
`Y_t = u(t, ω)` `P^t_0`-a.s. (`Y_t` is `𝓕^t_t`-measurable, hence constant). -/
def IsU0 (P0 : Measure (Omega d T 0)) (f : ℝ≥0 → Omega d T 0 → ℝ → Rd d → ℝ)
    (g : Omega d T 0 → ℝ) (u : ℝ≥0 → Omega d T 0 → ℝ) : Prop :=
  ∀ t (ω : Omega d T 0), t ≤ T →
    ∃ (Y : ℝ≥0 → Omega d T t → Unit → ℝ) (Z : Fin d → ℝ≥0 → Omega d T t → Unit → ℝ),
      Peng1990.SMP.SolvesBSDE (filt d T t) (Pt P0 t) T (fun s ω' j => ω'.1 s j)
        (fun ω' _ => g (concat ω t ω'))
        (fun s ω' y z _ => if t ≤ s then
          f s (concat ω t ω') (y ()) (WithLp.toLp 2 (fun j => z j ())) else 0)
        Y Z ∧
      ∀ᵐ ω' ∂(Pt P0 t), Y t ω' () = u t ω

end ViscosityPPDE.Comparison
