import Mathlib

open MeasureTheory Set

namespace PersuadeEarly.Private

/-- The primitives of the model of Drakopoulos, Jain, Randhawa, *Persuading Customers to Buy
Early: The Value of Personalized Information Provisioning*, SSRN 3191629 (version of April 17,
2020), p. 5, §3.1: valuations are distributed on the support `V = [0, b]` with density `f`; the
inventory is high (`qH = 1`) with probability `pH = P(H)` and low (`qL`) with probability
`P(L) = 1 - pH`. The customer mass is normalized to `d = 1`.

**Formalization Note** The paper says only that `F` has "support `V`" and a non-decreasing hazard
rate. The mission fixes `V = [0, b]` with `b > 0` and a density `f` (see `Model.Standing`);
`qH = 1` and `d = 1` are the paper's normalizations (p. 5) and are built in. -/
structure Model where
  /-- the top of the support `V = [0, b]` of the valuation distribution -/
  b : ℝ
  /-- the density of the valuation distribution `F` -/
  f : ℝ → ℝ
  /-- the prior probability `P(H)` of high inventory `qH = 1` -/
  pH : ℝ
  /-- the low inventory level `qL` -/
  qL : ℝ

namespace Model

variable (M : Model)

/-- The valuation distribution `F` as a measure: the density `f` restricted to `[0, b]`. -/
noncomputable def mu : Measure ℝ :=
  (volume.restrict (Icc 0 M.b)).withDensity (fun v => ENNReal.ofReal (M.f v))

/-- The complementary distribution function `F̄(y) = 1 - F(y)`, the mass of valuations strictly
above `y` (p. 5). It equals `1` below `0` and `0` above `b`. -/
noncomputable def Fbar (y : ℝ) : ℝ :=
  (M.mu (Ioi y)).toReal

/-- The standing assumptions of the paper (p. 5), made explicit:
1. `b > 0`, `f` continuous on `[0, b]`, positive on `[0, b)`, integrating to `1` over `[0, b]`;
2. the hazard rate `f / F̄` is non-decreasing on `[0, b)` ("F has a non-decreasing hazard rate");
3. `0 < P(H) < 1` and `0 < qL ≤ 1`.

**Formalization Note** The bounded support, the continuous positive density and the bounds on
`P(H)` and `qL` are disclosed additions: the proofs divide by `P(H)`, `P(L)` and by the density,
and the paper's examples are uniform on `[0, 1]`. -/
structure Standing : Prop where
  b_pos : 0 < M.b
  f_cont : ContinuousOn M.f (Icc 0 M.b)
  f_pos : ∀ v ∈ Ico 0 M.b, 0 < M.f v
  f_int : ∫ v in (0)..M.b, M.f v = 1
  hazard_mono : MonotoneOn (fun v => M.f v / M.Fbar v) (Ico 0 M.b)
  pH_pos : 0 < M.pH
  pH_lt_one : M.pH < 1
  qL_pos : 0 < M.qL
  qL_le_one : M.qL ≤ 1

/-- `P(L) = 1 - P(H)`. -/
def pL : ℝ := 1 - M.pH

/-- The monopoly price `p^m = arg max_p p F̄(p)` (6), p. 9: the largest maximizer of `p F̄(p)` over
the support `[0, b]` (the maximizer is unique under `Standing`). -/
noncomputable def pm : ℝ :=
  sSup {p ∈ Icc 0 M.b | ∀ q ∈ Icc 0 M.b, q * M.Fbar q ≤ p * M.Fbar p}

/-- The inverse `F̄^{-1}(q)`: the smallest valuation `v ∈ [0, b]` with `F̄(v) ≤ q`. For
`q ∈ (0, 1)` it is the unique `v` with `F̄(v) = q`. -/
noncomputable def FbarInv (q : ℝ) : ℝ :=
  sInf {v ∈ Icc 0 M.b | M.Fbar v ≤ q}

end Model

end PersuadeEarly.Private
