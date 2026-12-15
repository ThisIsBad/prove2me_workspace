import Mathlib

open scoped NNReal

namespace AdamDyn.WellPosed

/-- The parameter space `ℝ^d`, with its Euclidean structure. -/
abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The state space `𝒵 = ℝ^d × ℝ^d × ℝ^d`; a point is `z = (x, m, v)`. -/
abbrev State (d : ℕ) := Vec d × Vec d × Vec d

variable {d : ℕ}

/-- `𝒵₊ = ℝ^d × ℝ^d × [0, +∞)^d` (p. 3). -/
def Zplus : Set (State d) := {z | ∀ i, 0 ≤ z.2.2 i}

/-- `𝒵₊* = ℝ^d × ℝ^d × (0, +∞)^d` (p. 3). -/
def ZplusStar : Set (State d) := {z | ∀ i, 0 < z.2.2 i}

/-- `𝒵₀ = {(x, 0, 0) : x ∈ ℝ^d}` (p. 13). -/
def Zzero : Set (State d) := {z | z.2.1 = 0 ∧ z.2.2 = 0}

/-- The continuous-time Adam vector field `h(t, z)` of (3.3), for `t > 0`, extended to all of `𝒵`
by `h(t, (x, m, v)) := h(t, (x, m, |v|))` (p. 12):
`h(t, z) = ( −(1 − e^{−at})⁻¹ m / (ε + √((1 − e^{−bt})⁻¹ |v|)), a(∇F(x) − m), b(S(x) − |v|) )`,
the first and the absolute values coordinatewise. It is only ever evaluated at `t > 0`. -/
noncomputable def adamField (a b ε : ℝ) (F : Vec d → ℝ) (S : Vec d → Vec d) (t : ℝ)
    (z : State d) : State d :=
  ( WithLp.toLp 2 (fun i => -((1 - Real.exp (-(a * t)))⁻¹ * z.2.1 i) /
        (ε + Real.sqrt ((1 - Real.exp (-(b * t)))⁻¹ * |z.2.2 i|))),
    a • (gradient F z.1 - z.2.1),
    b • (S z.1 - WithLp.toLp 2 (fun i => |z.2.2 i|)) )

/-- The limit field `h∞(z) = lim_{t→∞} h(t, z)` of (7.1), extended by `h∞(x, m, v) := h∞(x, m, |v|)`
(p. 12): `h∞(x, m, v) = ( −m / (ε + √|v|), a(∇F(x) − m), b(S(x) − |v|) )`. -/
noncomputable def adamFieldInf (a b ε : ℝ) (F : Vec d → ℝ) (S : Vec d → Vec d)
    (z : State d) : State d :=
  ( WithLp.toLp 2 (fun i => -z.2.1 i / (ε + Real.sqrt |z.2.2 i|)),
    a • (gradient F z.1 - z.2.1),
    b • (S z.1 - WithLp.toLp 2 (fun i => |z.2.2 i|)) )

/-- The field of `(ODE_η)`, `η ∈ [0, +∞]` (p. 11): `ż(t) = h(t + η, z(t))` for finite `η`, and
`ż(t) = h∞(z(t))` for `η = +∞`. -/
noncomputable def fieldEta (a b ε : ℝ) (F : Vec d → ℝ) (S : Vec d → Vec d)
    (η : WithTop ℝ≥0) (t : ℝ) (z : State d) : State d :=
  match η with
  | ⊤ => adamFieldInf a b ε F S z
  | (e : ℝ≥0) => adamField a b ε F S (t + (e : ℝ)) z

/-- The time interval `[0, T)` for `T ∈ (0, +∞]` (`T = ⊤` gives `[0, +∞)`). -/
def timeIco (T : WithTop ℝ) : Set ℝ := {t | 0 ≤ t ∧ (t : WithTop ℝ) < T}

/-- The time interval `(0, T)` for `T ∈ (0, +∞]` (`T = ⊤` gives `(0, +∞)`). -/
def timeIoo (T : WithTop ℝ) : Set ℝ := {t | 0 < t ∧ (t : WithTop ℝ) < T}

/-- `z ∈ Z^η_T(z0)` (p. 12): `z` is a solution of `(ODE_η)` on `[0, T)` with initial condition `z0`,
i.e. `z` is continuous on `[0, T)`, continuously differentiable on `(0, T)`, satisfies
`ż(t) = h(t + η, z(t))` (resp. `h∞(z(t))` if `η = +∞`) for every `t ∈ (0, T)`, and `z(0) = z0`.
Solutions are `𝒵`-valued; the values of `z` outside `[0, T)` play no role. -/
structure IsSolutionOn (a b ε : ℝ) (F : Vec d → ℝ) (S : Vec d → Vec d)
    (η : WithTop ℝ≥0) (T : WithTop ℝ) (z0 : State d) (z : ℝ → State d) : Prop where
  continuousOn : ContinuousOn z (timeIco T)
  contDiffOn : ContDiffOn ℝ 1 z (timeIoo T)
  hasDerivAt : ∀ t ∈ timeIoo T, HasDerivAt z (fieldEta a b ε F S η t (z t)) t
  init : z 0 = z0

/-- Global solution of `(ODE)` with initial condition `(x0, 0, 0)` (p. 5): a map `z` continuous on
`[0, +∞)` with values in `𝒵₊` there, continuously differentiable on `(0, +∞)`, with
`ż(t) = h(t, z(t))` for all `t > 0`, and `z(0) = (x0, 0, 0)`. -/
structure IsGlobalSolution (a b ε : ℝ) (F : Vec d → ℝ) (S : Vec d → Vec d) (x0 : Vec d)
    (z : ℝ → State d) : Prop where
  continuousOn : ContinuousOn z (Set.Ici 0)
  mem_Zplus : ∀ t, 0 ≤ t → z t ∈ Zplus
  contDiffOn : ContDiffOn ℝ 1 z (Set.Ioi 0)
  hasDerivAt : ∀ t, 0 < t → HasDerivAt z (adamField a b ε F S t (z t)) t
  init : z 0 = (x0, 0, 0)

end AdamDyn.WellPosed
