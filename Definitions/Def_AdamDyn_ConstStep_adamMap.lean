import Mathlib
import Definitions.Def_AdamDyn_ConstStep_adamField

open scoped ENNReal

namespace AdamDyn.ConstStep

/-- The Adam map `T_{γ,α,β}(n, z, ξ)` of (2.1), p. 3, for `z = (x, m, v) ∈ 𝒵₊`, `n ≥ 1`, where
`gf x ξ` is the stochastic gradient `∇f(x, ξ)`:
`x − γ(1−αⁿ)⁻¹(αm + (1−α)∇f) / (ε + (1−βⁿ)^{−1/2}(βv + (1−β)∇f^{⊙2})^{1/2})`,
`αm + (1−α)∇f`, `βv + (1−β)∇f^{⊙2}`, all operations coordinatewise. -/
noncomputable def adamMap {d : ℕ} {Ξ : Type*} (gf : E d → Ξ → E d) (γ α β ε : ℝ) (n : ℕ)
    (z : Z d) (ξ : Ξ) : Z d :=
  (WithLp.toLp 2 (fun i => z.1 i - γ * (1 - α ^ n)⁻¹ * (α * z.2.1 i + (1 - α) * gf z.1 ξ i) /
      (ε + (1 - β ^ n) ^ (-(1 / 2 : ℝ)) * Real.sqrt (β * z.2.2 i + (1 - β) * gf z.1 ξ i ^ 2))),
   WithLp.toLp 2 (fun i => α * z.2.1 i + (1 - α) * gf z.1 ξ i),
   WithLp.toLp 2 (fun i => β * z.2.2 i + (1 - β) * gf z.1 ξ i ^ 2))

/-- `H_γ(n, z, ξ) := γ⁻¹ (T_{γ,ᾱ(γ),β̄(γ)}(n, z, ξ) − z)`, §8.1, p. 21. -/
noncomputable def HGamma {d : ℕ} {Ξ : Type*} (gf : E d → Ξ → E d) (αbar βbar : ℝ → ℝ) (ε γ : ℝ)
    (n : ℕ) (z : Z d) (ξ : Ξ) : Z d :=
  γ⁻¹ • (adamMap gf γ (αbar γ) (βbar γ) ε n z ξ - z)

/-- `e_γ(n, z) := (x, (1 − ᾱ(γ)ⁿ)⁻¹ m, (1 − β̄(γ)ⁿ)⁻¹ v)` for `n ≥ 1` and `e_γ(0, z) := z`,
§8.1, p. 21. -/
noncomputable def eGamma {d : ℕ} (αbar βbar : ℝ → ℝ) (γ : ℝ) (n : ℕ) (z : Z d) : Z d :=
  if n = 0 then z else (z.1, (1 - αbar γ ^ n)⁻¹ • z.2.1, (1 - βbar γ ^ n)⁻¹ • z.2.2)

/-- The constant-step Adam iterates (2.5), p. 4, along a realisation `ξs : ℕ → Ξ` of the
sample sequence (`ξs n` is `ξ_n`; `ξs 0` is unused): `z^γ_0 = (x0, 0, 0)` and
`z^γ_n = T_{γ,ᾱ(γ),β̄(γ)}(n, z^γ_{n−1}, ξ_n)` for `n ≥ 1`. -/
noncomputable def adamIter {d : ℕ} {Ξ : Type*} (gf : E d → Ξ → E d) (αbar βbar : ℝ → ℝ)
    (ε γ : ℝ) (x0 : E d) (ξs : ℕ → Ξ) : ℕ → Z d
  | 0 => (x0, 0, 0)
  | n + 1 => adamMap gf γ (αbar γ) (βbar γ) ε (n + 1) (adamIter gf αbar βbar ε γ x0 ξs n)
      (ξs (n + 1))

/-- The interpolation map `X_γ` (p. 22) / interpolated process (2.3), p. 4:
`X_γ(u)(t) = u_{⌊t/γ⌋} + (t/γ − ⌊t/γ⌋)(u_{⌊t/γ⌋+1} − u_{⌊t/γ⌋})`, used for `t ≥ 0`. -/
noncomputable def interp {d : ℕ} (γ : ℝ) (u : ℕ → Z d) (t : ℝ) : Z d :=
  u ⌊t / γ⌋₊ + (t / γ - (⌊t / γ⌋₊ : ℝ)) • (u (⌊t / γ⌋₊ + 1) - u ⌊t / γ⌋₊)

/-- `τ_R(u) := inf {n ∈ ℕ : ‖e_γ(n, u_n)‖ > R}`, with `τ_R(u) = +∞` when the set is empty,
§8.1, p. 21 (the infimum in `ℕ∞`, whose empty infimum is `⊤`). -/
noncomputable def stopTime {d : ℕ} (αbar βbar : ℝ → ℝ) (γ R : ℝ) (u : ℕ → Z d) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : R < zNorm (eGamma αbar βbar γ n (u n))), (n : ℕ∞)

/-- The stopped sequence `B_R(u)(n) = u_n 1_{n < τ_R(u)} + u_{τ_R(u)} 1_{n ≥ τ_R(u)}`, p. 22. -/
noncomputable def stopSeq {d : ℕ} (αbar βbar : ℝ → ℝ) (γ R : ℝ) (u : ℕ → Z d) (n : ℕ) : Z d :=
  if (n : ℕ∞) < stopTime αbar βbar γ R u then u n else u (stopTime αbar βbar γ R u).toNat

/-- The truncated iterates `z^{γ,R} := B_R(z^γ)`, p. 22, along a realisation `ξs`. -/
noncomputable def truncIter {d : ℕ} {Ξ : Type*} (gf : E d → Ξ → E d) (αbar βbar : ℝ → ℝ)
    (ε γ R : ℝ) (x0 : E d) (ξs : ℕ → Ξ) : ℕ → Z d :=
  stopSeq αbar βbar γ R (adamIter gf αbar βbar ε γ x0 ξs)

/-- The normalised increment `γ⁻¹ (z^{γ,R}_{n+1} − z^{γ,R}_n)`, p. 22. -/
noncomputable def truncIncr {d : ℕ} {Ξ : Type*} (gf : E d → Ξ → E d) (αbar βbar : ℝ → ℝ)
    (ε γ R : ℝ) (x0 : E d) (ξs : ℕ → Ξ) (n : ℕ) : Z d :=
  γ⁻¹ • (truncIter gf αbar βbar ε γ R x0 ξs (n + 1) - truncIter gf αbar βbar ε γ R x0 ξs n)

end AdamDyn.ConstStep
