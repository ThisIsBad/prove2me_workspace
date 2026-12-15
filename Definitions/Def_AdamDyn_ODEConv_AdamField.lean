import Mathlib
import Definitions.Def_AdamDyn_WellPosed_adamField

open scoped NNReal ENNReal

namespace AdamDyn.ODEConv

/-- The closed set `𝒵₊ = ℝ^d × ℝ^d × [0,+∞)^d` (p. 3), as a subtype of `𝒵` with the induced
metric. -/
abbrev Zplus (d : ℕ) : Type := {z : AdamDyn.WellPosed.State d // ∀ i, 0 ≤ z.2.2 i}

/-- Membership in `𝒵₊* = ℝ^d × ℝ^d × (0,+∞)^d` (p. 3). -/
def InZplusStar {d : ℕ} (z : AdamDyn.WellPosed.State d) : Prop := ∀ i, 0 < z.2.2 i

/-- The Adam vector field `h(t, z)` of (3.3) (p. 5), for `t > 0`, extended from `𝒵₊` to `𝒵` by
`h(t, (x, m, v)) := h(t, (x, m, |v|))` (p. 12):
`h(t, z) = ( −(1 − e^{−at})^{−1} m / (ε + √((1 − e^{−bt})^{−1} |v|)), a(∇F(x) − m), b(S(x) − |v|) )`,
the first block coordinatewise. It is only ever evaluated at `t > 0`. -/
noncomputable def adamField {d : ℕ} (a b ε : ℝ) (F : AdamDyn.WellPosed.Vec d → ℝ) (S : AdamDyn.WellPosed.Vec d → AdamDyn.WellPosed.Vec d) (t : ℝ)
    (z : AdamDyn.WellPosed.State d) : AdamDyn.WellPosed.State d :=
  (WithLp.toLp 2 (fun i => -((1 - Real.exp (-a * t))⁻¹ * z.2.1 i /
      (ε + Real.sqrt ((1 - Real.exp (-b * t))⁻¹ * |z.2.2 i|)))),
    a • (gradient F z.1 - z.2.1),
    b • (S z.1 - WithLp.toLp 2 (fun i => |z.2.2 i|)))

/-- The autonomous field `h∞(z) = lim_{t→∞} h(t, z)` of (7.1) (p. 12), with the same `|v|`
extension: `h∞(x, m, v) = ( −m/(ε + √|v|), a(∇F(x) − m), b(S(x) − |v|) )`. -/
noncomputable def adamFieldInf {d : ℕ} (a b ε : ℝ) (F : AdamDyn.WellPosed.Vec d → ℝ) (S : AdamDyn.WellPosed.Vec d → AdamDyn.WellPosed.Vec d)
    (z : AdamDyn.WellPosed.State d) : AdamDyn.WellPosed.State d :=
  (WithLp.toLp 2 (fun i => -(z.2.1 i / (ε + Real.sqrt |z.2.2 i|))),
    a • (gradient F z.1 - z.2.1),
    b • (S z.1 - WithLp.toLp 2 (fun i => |z.2.2 i|)))

/-- The time interval `[0, T)` for `T ∈ (0, +∞]` (`T = ⊤` gives `[0, +∞)`). -/
def timeIco (T : ℝ≥0∞) : Set ℝ := {t | 0 ≤ t ∧ ENNReal.ofReal t < T}

/-- The open time interval `(0, T)` for `T ∈ (0, +∞]`. -/
def timeIoo (T : ℝ≥0∞) : Set ℝ := {t | 0 < t ∧ ENNReal.ofReal t < T}

/-- `z` is a solution on `[0, T)` of `ż(t) = g(t, z(t))` with initial condition `z0` (p. 12):
`z` is continuous on `[0, T)`, continuously differentiable on `(0, T)`, the equation holds at
every `t ∈ (0, T)`, and `z(0) = z0`. Values of `z` at times outside `[0, T)` are irrelevant. -/
def IsSolutionOn {d : ℕ} (g : ℝ → AdamDyn.WellPosed.State d → AdamDyn.WellPosed.State d) (T : ℝ≥0∞) (z0 : AdamDyn.WellPosed.State d)
    (z : ℝ → AdamDyn.WellPosed.State d) : Prop :=
  ContinuousOn z (timeIco T) ∧ ContDiffOn ℝ 1 z (timeIoo T) ∧
    (∀ t ∈ timeIoo T, HasDerivAt z (g t (z t)) t) ∧ z 0 = z0

/-- `z ∈ Z^η_T(z0)` for `η ∈ [0, +∞)` (p. 12): a solution on `[0, T)` of
`(ODE_η) ż(t) = h(t + η, z(t))` with initial condition `z0`. -/
def IsSolutionEta {d : ℕ} (a b ε : ℝ) (F : AdamDyn.WellPosed.Vec d → ℝ) (S : AdamDyn.WellPosed.Vec d → AdamDyn.WellPosed.Vec d) (η : ℝ)
    (T : ℝ≥0∞) (z0 : AdamDyn.WellPosed.State d) (z : ℝ → AdamDyn.WellPosed.State d) : Prop :=
  IsSolutionOn (fun t => adamField a b ε F S (t + η)) T z0 z

/-- `z ∈ Z^∞_T(z0)` (p. 12): a solution on `[0, T)` of `(ODE_∞) ż(t) = h∞(z(t))` with initial
condition `z0`. -/
def IsSolutionInf {d : ℕ} (a b ε : ℝ) (F : AdamDyn.WellPosed.Vec d → ℝ) (S : AdamDyn.WellPosed.Vec d → AdamDyn.WellPosed.Vec d) (T : ℝ≥0∞)
    (z0 : AdamDyn.WellPosed.State d) (z : ℝ → AdamDyn.WellPosed.State d) : Prop :=
  IsSolutionOn (fun _ => adamFieldInf a b ε F S) T z0 z

/-- A *global solution to (ODE) with initial condition `(x0, 0, 0)`* (p. 5): `z` is continuous
on `[0, +∞)` with values in `𝒵₊`, continuously differentiable on `(0, +∞)`,
`ż(t) = h(t, z(t))` for all `t > 0`, and `z(0) = (x0, 0, 0)`. -/
def IsGlobalSolution {d : ℕ} (a b ε : ℝ) (F : AdamDyn.WellPosed.Vec d → ℝ) (S : AdamDyn.WellPosed.Vec d → AdamDyn.WellPosed.Vec d) (x0 : AdamDyn.WellPosed.Vec d)
    (z : ℝ → AdamDyn.WellPosed.State d) : Prop :=
  ContinuousOn z (Set.Ici 0) ∧ (∀ t, 0 ≤ t → ∀ i, 0 ≤ (z t).2.2 i) ∧
    ContDiffOn ℝ 1 z (Set.Ioi 0) ∧
    (∀ t, 0 < t → HasDerivAt z (adamField a b ε F S t (z t)) t) ∧ z 0 = (x0, 0, 0)

/-- The map `(x, m, v) ↦ (x, m, |v|)` from `𝒵` to `𝒵₊`; the identity on `𝒵₊`. Used to view a
path with values in `𝒵₊` as a path in the subtype. -/
def toZplus {d : ℕ} (z : AdamDyn.WellPosed.State d) : Zplus d :=
  ⟨(z.1, z.2.1, WithLp.toLp 2 (fun i => |z.2.2 i|)), fun i => by simp⟩

/-- `Φ` is the semiflow `(t, z) ↦ Z^∞_∞(z)(t)` of (7.8) (p. 17): for every `z0 ∈ 𝒵₊`, the path
`t ↦ Φ_t(z0)` (read at `max t 0`) is a global solution of `(ODE_∞)` with initial condition `z0`. -/
def IsODEInfSemiflow {d : ℕ} (a b ε : ℝ) (F : AdamDyn.WellPosed.Vec d → ℝ) (S : AdamDyn.WellPosed.Vec d → AdamDyn.WellPosed.Vec d)
    (Φ : Flow ℝ≥0 (Zplus d)) : Prop :=
  ∀ z0 : Zplus d, IsSolutionInf a b ε F S ⊤ z0.1 (fun t => (Φ (Real.toNNReal t) z0).1)

/-- The debiasing map `ē(t, z) = (x, m/(1 − e^{−at}), v/(1 − e^{−bt}))` (p. 13), for `t > 0`. -/
noncomputable def ebar {d : ℕ} (a b t : ℝ) (z : AdamDyn.WellPosed.State d) : AdamDyn.WellPosed.State d :=
  (z.1, (1 - Real.exp (-a * t))⁻¹ • z.2.1, (1 - Real.exp (-b * t))⁻¹ • z.2.2)

/-- `v_min(K) = inf{vᵢ : (x, m, v) ∈ K, i ∈ {1, …, d}}` (p. 14), for `K ⊆ 𝒵₊`. -/
noncomputable def vmin {d : ℕ} (K : Set (AdamDyn.WellPosed.State d)) : ℝ :=
  sInf {r : ℝ | ∃ z ∈ K, ∃ i, z.2.2 i = r}

end AdamDyn.ODEConv
