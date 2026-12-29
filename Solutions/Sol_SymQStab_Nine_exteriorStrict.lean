import Definitions.Def_SymQStabSpec
import Definitions.Def_SymQStabStructure
import Theorems.Thm_SymQStab_Half_fullBounded
import Theorems.Thm_SymQStab_Half_fullBoundedEq
import Theorems.Thm_SymQStab_Nine_exteriorLow

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

namespace Md4

open SymQStab.Spec

noncomputable def cM (s z : ℝ) : ℝ := 36 + 126*((1-s^2)+(1-z^2)) + 84*((1-s^2)^2+(1-s^2)*(1-z^2)+(1-z^2)^2)
    + 9*((1-s^2)^3+(1-s^2)^2*(1-z^2)+(1-s^2)*(1-z^2)^2+(1-z^2)^3)
noncomputable def cN (s z : ℝ) : ℝ := 126 + 84*((1-s^2)+2*(1-z^2)) + 9*((1-s^2)^2+2*(1-s^2)*(1-z^2)+3*(1-z^2)^2)
noncomputable def cA (s z : ℝ) : ℝ := 5*(1-s^2) + 5/4*(1-z^2)
noncomputable def cPoly (s z : ℝ) : ℝ := cM s z - 60 - 2*z*(s+z)*cN s z + 120*z
    + 60*(2*(4/5)*(s+z) - (4/5)^2*cA s z)

set_option maxHeartbeats 4000000 in
/-- Bernstein-positive bivariate certificate. -/
theorem polyPos {s y : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ cPoly s (87/250*y) := by
  have e : cPoly s (87/250*y) =
      (276/1) * (s^0 * (1-s)^6 * (y^0 * (1-y)^6))
      + (216396/125) * (s^0 * (1-s)^6 * (y^1 * (1-y)^5))
      + (68198472/15625) * (s^0 * (1-s)^6 * (y^2 * (1-y)^4))
      + (88548888/15625) * (s^0 * (1-s)^6 * (y^3 * (1-y)^3))
      + (78001034283/19531250) * (s^0 * (1-s)^6 * (y^4 * (1-y)^2))
      + (14110236783/9765625) * (s^0 * (1-s)^6 * (y^5 * (1-y)^1))
      + (50956547586836433/244140625000000) * (s^0 * (1-s)^6 * (y^6 * (1-y)^0))
      + (1752/1) * (s^1 * (1-s)^5 * (y^0 * (1-y)^6))
      + (1332792/125) * (s^1 * (1-s)^5 * (y^1 * (1-y)^5))
      + (408200832/15625) * (s^1 * (1-s)^5 * (y^2 * (1-y)^4))
      + (12865735236/390625) * (s^1 * (1-s)^5 * (y^3 * (1-y)^3))
      + (219295755549/9765625) * (s^1 * (1-s)^5 * (y^4 * (1-y)^2))
      + (3809756596251411/488281250000) * (s^1 * (1-s)^5 * (y^5 * (1-y)^1))
      + (130321010598362049/122070312500000) * (s^1 * (1-s)^5 * (y^6 * (1-y)^0))
      + (4380/1) * (s^2 * (1-s)^4 * (y^0 * (1-y)^6))
      + (647604/25) * (s^2 * (1-s)^4 * (y^1 * (1-y)^5))
      + (192491658/3125) * (s^2 * (1-s)^4 * (y^2 * (1-y)^4))
      + (5863192836/78125) * (s^2 * (1-s)^4 * (y^3 * (1-y)^3))
      + (38309029041951/781250000) * (s^2 * (1-s)^4 * (y^4 * (1-y)^2))
      + (1569497426839161/97656250000) * (s^2 * (1-s)^4 * (y^5 * (1-y)^1))
      + (98150184195652299/48828125000000) * (s^2 * (1-s)^4 * (y^6 * (1-y)^0))
      + (5520/1) * (s^3 * (1-s)^3 * (y^0 * (1-y)^6))
      + (792504/25) * (s^3 * (1-s)^3 * (y^1 * (1-y)^5))
      + (227663856/3125) * (s^3 * (1-s)^3 * (y^2 * (1-y)^4))
      + (332066057073/3906250) * (s^3 * (1-s)^3 * (y^3 * (1-y)^3))
      + (10212320809701/195312500) * (s^3 * (1-s)^3 * (y^4 * (1-y)^2))
      + (760430315964411/48828125000) * (s^3 * (1-s)^3 * (y^5 * (1-y)^1))
      + (19786732037251683/12207031250000) * (s^3 * (1-s)^3 * (y^6 * (1-y)^0))
      + (3780/1) * (s^4 * (1-s)^2 * (y^0 * (1-y)^6))
      + (526284/25) * (s^4 * (1-s)^2 * (y^1 * (1-y)^5))
      + (2909252997/62500) * (s^4 * (1-s)^2 * (y^2 * (1-y)^4))
      + (201079423269/3906250) * (s^4 * (1-s)^2 * (y^3 * (1-y)^3))
      + (11360291054553/390625000) * (s^4 * (1-s)^2 * (y^4 * (1-y)^2))
      + (358805120527161/48828125000) * (s^4 * (1-s)^2 * (y^5 * (1-y)^1))
      + (22653795312295299/48828125000000) * (s^4 * (1-s)^2 * (y^6 * (1-y)^0))
      + (1416/1) * (s^5 * (1-s)^1 * (y^0 * (1-y)^6))
      + (960993/125) * (s^5 * (1-s)^1 * (y^1 * (1-y)^5))
      + (514398231/31250) * (s^5 * (1-s)^1 * (y^2 * (1-y)^4))
      + (67891125219/3906250) * (s^5 * (1-s)^1 * (y^3 * (1-y)^3))
      + (1770609794481/195312500) * (s^5 * (1-s)^1 * (y^4 * (1-y)^2))
      + (184427310657411/97656250000) * (s^5 * (1-s)^1 * (y^5 * (1-y)^1))
      + (1668798731648049/122070312500000) * (s^5 * (1-s)^1 * (y^6 * (1-y)^0))
      + (243/1) * (s^6 * (1-s)^0 * (y^0 * (1-y)^6))
      + (163719/125) * (s^6 * (1-s)^0 * (y^1 * (1-y)^5))
      + (34911873/12500) * (s^6 * (1-s)^0 * (y^2 * (1-y)^4))
      + (11535122583/3906250) * (s^6 * (1-s)^0 * (y^3 * (1-y)^3))
      + (1220261588271/781250000) * (s^6 * (1-s)^0 * (y^4 * (1-y)^2))
      + (168778943065161/488281250000) * (s^6 * (1-s)^0 * (y^5 * (1-y)^1))
      + (2540548653479433/244140625000000) * (s^6 * (1-s)^0 * (y^6 * (1-y)^0)) := by
    unfold cPoly cM cN cA; ring
  have h1 : 0 ≤ 1 - s := by linarith
  have h2 : 0 ≤ 1 - y := by linarith
  rw [e]; positivity

/-- derivative of `F9` with respect to `t = u²`, at `t = 1 - z²`. -/
noncomputable def cF (z : ℝ) : ℝ := 36 + 252*(1-z^2) + 252*(1-z^2)^2 + 36*(1-z^2)^3

theorem cF_ge {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 87/250) : 410 ≤ cF z - 60 := by
  have h : z^2 ≤ 122/1000 := by nlinarith
  have h0 : 0 ≤ z^2 := sq_nonneg z
  unfold cF
  generalize hw : 1 - z^2 = w
  have hw1 : 439/500 ≤ w := by linarith
  have a2 : (439/500:ℝ)^2 ≤ w^2 := by gcongr
  have a3 : (439/500:ℝ)^3 ≤ w^3 := by gcongr
  norm_num at a2 a3
  linarith

theorem keyId (s z : ℝ) :
    (36*(1-z^2) + 126*(1-z^2)^2 + 84*(1-z^2)^3 + 9*(1-z^2)^4)
      - (36*(1-s^2) + 126*(1-s^2)^2 + 84*(1-s^2)^3 + 9*(1-s^2)^4)
      + 60*((1-s^2)-(1-z^2)) - 2*z*(cF z - 60)*(s-z)
      = (s-z)^2 * (cM s z - 60 - 2*z*(s+z)*cN s z) := by
  unfold cM cN cF; ring

theorem splitId (s z A M N : ℝ) :
    (s-z)^2 * (M - 60 - 2*z*(s+z)*N + 120*z + 60*(2*(4/5)*(s+z) - (4/5)^2*A))
      = (s-z)^2 * (M - 60 - 2*z*(s+z)*N) + z*(120*(s-z)^2)
      + 60*((s-z)^2 * (2*(4/5)*(s+z) - (4/5)^2*A)) := by ring

set_option maxHeartbeats 1000000 in
/-- The pointwise inequality. -/
theorem pointwise {ρ v : ℝ} (hρ : 15/16 < ρ) (hρ1 : ρ < 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    F9 v ≤ F9 ρ + 120 * (v^2 - ρ*v)
      - 4 * (cF (Real.sqrt (1-ρ^2)) - 60) * D ρ * Real.sqrt (1-ρ^2) * (D v - D ρ) := by
  have hs2 : 0 ≤ 1 - v^2 := by nlinarith
  have hz2 : 0 ≤ 1 - ρ^2 := by nlinarith
  unfold D
  set s := Real.sqrt (1-v^2) with hs
  set z := Real.sqrt (1-ρ^2) with hz
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have z0 : 0 ≤ z := Real.sqrt_nonneg _
  have ss : s^2 = 1 - v^2 := Real.sq_sqrt hs2
  have zz : z^2 = 1 - ρ^2 := Real.sq_sqrt hz2
  have s1 : s ≤ 1 := by nlinarith [sq_nonneg v]
  have z1 : z ≤ 87/250 := by
    apply Real.sqrt_le_iff.mpr; constructor <;> nlinarith
  set w := Real.sqrt (1+s) with hw
  set w0 := Real.sqrt (1+z) with hw0
  have w1 : 0 ≤ w := Real.sqrt_nonneg _
  have w01 : 0 ≤ w0 := Real.sqrt_nonneg _
  have ww : w^2 = 1 + s := Real.sq_sqrt (by linarith)
  have ww0 : w0^2 = 1 + z := Real.sq_sqrt (by linarith)
  have hF := cF_ge z0 z1
  -- lower bound for (v-ρ)²
  have hA : 0 < cA s z := by unfold cA; nlinarith [sq_nonneg v]
  have b1 : (s-z)^2 * (2*(4/5)*(s+z) - (4/5)^2*cA s z) ≤ (v-ρ)^2 := by
    have e1 : ((s-z)*(s+z))^2 = (v-ρ)^2*(v+ρ)^2 := by
      have : (s-z)*(s+z) = -(v-ρ)*(v+ρ) := by nlinarith
      rw [this]; ring
    have e2 : (v+ρ)^2 ≤ cA s z := by
      unfold cA; rw [ss, zz]; nlinarith [sq_nonneg (4*v-ρ)]
    have e3 : ((s-z)*(s+z))^2 ≤ (v-ρ)^2 * cA s z := by
      rw [e1]; exact mul_le_mul_of_nonneg_left e2 (sq_nonneg _)
    have e4 : (s-z)^2 * (2*(4/5)*(s+z) - (4/5)^2*cA s z) * cA s z ≤ (v-ρ)^2 * cA s z := by
      refine le_trans ?_ e3
      have : 0 ≤ (s-z)^2 * ((s+z) - (4/5)*cA s z)^2 := by positivity
      nlinarith
    exact le_of_mul_le_mul_right e4 hA
  -- lower bound for (w-w0)²
  have b2 : (s-z)^2 ≤ (w-w0)^2 * (2*(2+s+z)) := by
    have e1 : (s-z)^2 = (w-w0)^2*(w+w0)^2 := by
      have : s - z = (w-w0)*(w+w0) := by nlinarith
      rw [this]; ring
    have e2 : (w+w0)^2 ≤ 2*(2+s+z) := by nlinarith [sq_nonneg (w-w0)]
    rw [e1]; exact mul_le_mul_of_nonneg_left e2 (sq_nonneg _)
  have b3 : 120 * (s-z)^2 ≤ 2*(cF z - 60)*(w-w0)^2 := by
    have q : 0 ≤ (w-w0)^2 := sq_nonneg _
    have : (w-w0)^2 * (2*(2+s+z)) ≤ (w-w0)^2 * (6.7) := by
      apply mul_le_mul_of_nonneg_left _ q; linarith
    nlinarith
  have hpos : 0 ≤ cPoly s z := by
    have := polyPos (s := s) (y := z*(250/87)) s0 s1 (by positivity) (by linarith)
    rwa [show 87/250*(z*(250/87)) = z by ring] at this
  have key : F9 ρ - F9 v + 60*((1-s^2)-(1-z^2)) - 2*z*(cF z - 60)*(s-z)
      = (s-z)^2 * (cM s z - 60 - 2*z*(s+z)*cN s z) := by
    have hv2 : v^2 = 1 - s^2 := by linarith
    have hr2 : ρ^2 = 1 - z^2 := by linarith
    have f1 : F9 v = 36*(1-s^2) + 126*(1-s^2)^2 + 84*(1-s^2)^3 + 9*(1-s^2)^4 := by
      rw [← hv2]; unfold F9; ring
    have f2 : F9 ρ = 36*(1-z^2) + 126*(1-z^2)^2 + 84*(1-z^2)^3 + 9*(1-z^2)^4 := by
      rw [← hr2]; unfold F9; ring
    rw [f1, f2]; exact keyId s z
  have t1 : 120*(v^2 - ρ*v) = 60*((1-s^2)-(1-z^2)) + 60*(v-ρ)^2 := by
    rw [ss, zz]; ring
  have t2 : 4 * (cF z - 60) * w0 * z * (w - w0)
      = 2*z*(cF z - 60)*(s-z) - z*(2*(cF z - 60)*(w-w0)^2) := by
    have : 4*w0*(w-w0) = 2*(s-z) - 2*(w-w0)^2 := by nlinarith
    linear_combination (cF z - 60)*z*this
  have t3 : z*(120*(s-z)^2) ≤ z*(2*(cF z - 60)*(w-w0)^2) := mul_le_mul_of_nonneg_left b3 z0
  have t4 : 0 ≤ (s-z)^2 * cPoly s z := mul_nonneg (sq_nonneg _) hpos
  have t5 : (s-z)^2 * cPoly s z = (s-z)^2 * (cM s z - 60 - 2*z*(s+z)*cN s z) + z*(120*(s-z)^2)
      + 60*((s-z)^2 * (2*(4/5)*(s+z) - (4/5)^2*cA s z)) := splitId s z _ _ _
  rw [t2]
  linarith

/-! ### The Parseval-type inequality `E (T f)² ≤ ρ E f·T f` for balanced `f` -/

theorem sum_cons {N : ℕ} (F : (Fin (N+1) → Bool) → ℝ) :
    ∑ x, F x = ∑ y : Fin N → Bool, (F (Fin.cons false y) + F (Fin.cons true y)) := by
  rw [← (Fin.consEquiv (fun _ : Fin (N+1) => Bool)).sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp [Fin.consEquiv, add_comm]

theorem kern_cons {N : ℕ} (ρ : ℝ) (a b : Bool) (x y : Fin N → Bool) :
    noiseKernel ρ (Fin.cons a x : Fin (N+1) → Bool) (Fin.cons b y)
      = (if a = b then (1+ρ)/2 else (1-ρ)/2) * noiseKernel ρ x y := by
  unfold noiseKernel
  rw [Fin.prod_univ_succ]; simp

theorem noise_cons {N : ℕ} (ρ : ℝ) (f : (Fin (N+1) → Bool) → ℝ) (a : Bool) (x : Fin N → Bool) :
    noiseOp ρ f (Fin.cons a x) =
      (if a = false then (1+ρ)/2 else (1-ρ)/2) * noiseOp ρ (fun y => f (Fin.cons false y)) x
      + (if a = true then (1+ρ)/2 else (1-ρ)/2) * noiseOp ρ (fun y => f (Fin.cons true y)) x := by
  unfold noiseOp
  rw [sum_cons, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [kern_cons, kern_cons]; ring

theorem noise_add {N : ℕ} (ρ : ℝ) (f g : (Fin N → Bool) → ℝ) (x) :
    noiseOp ρ (fun y => f y + g y) x = noiseOp ρ f x + noiseOp ρ g x := by
  unfold noiseOp; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

theorem noise_sub {N : ℕ} (ρ : ℝ) (f g : (Fin N → Bool) → ℝ) (x) :
    noiseOp ρ (fun y => f y - g y) x = noiseOp ρ f x - noiseOp ρ g x := by
  unfold noiseOp; rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

noncomputable def S1 {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) : ℝ := ∑ x, f x * noiseOp ρ f x
noncomputable def S2 {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) : ℝ := ∑ x, noiseOp ρ f x ^ 2

theorem S1_cons {N : ℕ} (ρ : ℝ) (f : (Fin (N+1) → Bool) → ℝ) :
    S1 ρ f = (S1 ρ (fun y => f (Fin.cons false y) + f (Fin.cons true y))
      + ρ * S1 ρ (fun y => f (Fin.cons true y) - f (Fin.cons false y))) / 2 := by
  unfold S1
  rw [sum_cons, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [noise_cons, noise_cons, noise_add, noise_sub]; simp; ring

theorem S2_cons {N : ℕ} (ρ : ℝ) (f : (Fin (N+1) → Bool) → ℝ) :
    S2 ρ f = (S2 ρ (fun y => f (Fin.cons false y) + f (Fin.cons true y))
      + ρ^2 * S2 ρ (fun y => f (Fin.cons true y) - f (Fin.cons false y))) / 2 := by
  unfold S2
  rw [sum_cons, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [noise_cons, noise_cons, noise_add, noise_sub]; simp; ring

theorem S2_nonneg {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) : 0 ≤ S2 ρ f :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem S2_le_S1 {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    ∀ {N : ℕ} (f : (Fin N → Bool) → ℝ), S2 ρ f ≤ S1 ρ f
  | 0, f => by simp [S1, S2, noiseOp, noiseKernel, sq]
  | N+1, f => by
    rw [S1_cons, S2_cons]
    have a := S2_le_S1 h0 h1 (fun y => f (Fin.cons false y) + f (Fin.cons true y))
    have b := S2_le_S1 h0 h1 (fun y => f (Fin.cons true y) - f (Fin.cons false y))
    have c := S2_nonneg ρ (fun y => f (Fin.cons true y) - f (Fin.cons false y))
    have d := mul_le_mul_of_nonneg_left b h0
    have e : ρ^2 * S2 ρ (fun y => f (Fin.cons true y) - f (Fin.cons false y))
        ≤ ρ * S2 ρ (fun y => f (Fin.cons true y) - f (Fin.cons false y)) :=
      mul_le_mul_of_nonneg_right (by nlinarith) c
    linarith

theorem S2_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    ∀ {N : ℕ} (f : (Fin N → Bool) → ℝ),
      S2 ρ f ≤ ρ * S1 ρ f + (1-ρ) * (∑ x, f x)^2 / 2^N
  | 0, f => by simp [S1, S2, noiseOp, noiseKernel, sq]; linarith
  | N+1, f => by
    rw [S1_cons, S2_cons]
    have a := S2_le h0 h1 (fun y => f (Fin.cons false y) + f (Fin.cons true y))
    have b := S2_le_S1 h0 h1 (fun y => f (Fin.cons true y) - f (Fin.cons false y))
    have e := mul_le_mul_of_nonneg_left b (sq_nonneg ρ)
    rw [← sum_cons] at a
    have : (1-ρ) * (∑ x, f x)^2 / 2^(N+1) = ((1-ρ) * (∑ x, f x)^2 / 2^N) / 2 := by
      rw [pow_succ (2:ℝ) N, ← div_div]
    rw [this]
    linarith

theorem kern_sum (ρ : ℝ) : ∀ {N : ℕ} (x : Fin N → Bool), ∑ y, noiseKernel ρ x y = 1
  | 0, x => by simp [noiseKernel]
  | N+1, x => by
    rw [← Fin.cons_self_tail x, sum_cons]
    simp only [kern_cons, ← add_mul]
    rw [← Finset.mul_sum, kern_sum ρ (Fin.tail x)]
    cases x 0 <;> simp <;> ring

theorem noise_abs_le {N : ℕ} {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {f : (Fin N → Bool) → ℝ}
    (hf : IsBounded f) (x : Fin N → Bool) : |noiseOp ρ f x| ≤ 1 := by
  have hk : ∀ y, 0 ≤ noiseKernel ρ x y := fun y => by
    unfold noiseKernel
    exact Finset.prod_nonneg fun i _ => by split_ifs <;> linarith
  unfold noiseOp
  calc |∑ y, noiseKernel ρ x y * f y| ≤ ∑ y, |noiseKernel ρ x y * f y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y, noiseKernel ρ x y := Finset.sum_le_sum fun y _ => by
        rw [abs_mul, abs_of_nonneg (hk y)]
        exact mul_le_of_le_one_right (hk y) (hf y)
    _ = 1 := kern_sum ρ x

theorem D_abs (t : ℝ) : D |t| = D t := by unfold D; rw [sq_abs]
theorem F9_abs (t : ℝ) : F9 |t| = F9 t := by
  unfold F9
  rw [show |t|^4 = (|t|^2)^2 by ring, show |t|^6 = (|t|^2)^3 by ring,
    show |t|^8 = (|t|^2)^4 by ring, sq_abs]; ring

theorem high (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ)
    (hbal : IsBalanced f) (hf : IsBounded f) (hnd : ¬ IsDictator f)
    (hρ : 15/16 < ρ) (hρ1 : ρ < 1) :
    expect (fun x => F9 (noiseOp ρ f x)) < F9 ρ := by
  have h0 : 0 ≤ ρ := by linarith
  have habs : |ρ| = ρ := abs_of_nonneg h0
  have hdef : 0 < deficit ρ f := by
    have a := SymQStab.Half.fullBounded N f ρ hbal hf (by rw [habs]; exact hρ1.le)
    have b := SymQStab.Half.fullBoundedEq N f ρ hbal hf (by rw [habs]; linarith) (by rw [habs]; exact hρ1)
    exact lt_of_le_of_ne a fun h => hnd (b.mp h.symm)
  have hP : (0:ℝ) < 2^N := by positivity
  have hD : 2^N * D ρ < ∑ x, D (noiseOp ρ f x) := by
    unfold deficit expect at hdef
    rw [habs, sub_pos, lt_div_iff₀ hP] at hdef
    linarith
  have hpar : S2 ρ f ≤ ρ * S1 ρ f := by
    have := S2_le h0 hρ1.le f
    have hb : ∑ x, f x = 0 := hbal
    rw [hb] at this; simpa using this
  have hS1 : S1 ρ f ≤ ∑ x, |noiseOp ρ f x| := by
    unfold S1
    refine Finset.sum_le_sum fun x _ => ?_
    calc f x * noiseOp ρ f x ≤ |f x * noiseOp ρ f x| := le_abs_self _
      _ = |f x| * |noiseOp ρ f x| := abs_mul _ _
      _ ≤ |noiseOp ρ f x| := mul_le_of_le_one_left (abs_nonneg _) (hf x)
  set z := Real.sqrt (1-ρ^2) with hz
  have z0 : 0 < z := Real.sqrt_pos.mpr (by nlinarith)
  have z1 : z ≤ 87/250 := by
    apply Real.sqrt_le_iff.mpr; constructor <;> nlinarith
  have hDρ : 0 < D ρ := by unfold D; positivity
  set L := 4 * (cF z - 60) * D ρ * z with hL
  have hLpos : 0 < L := by
    have := cF_ge z0.le z1
    have h : 0 < cF z - 60 := by linarith
    positivity
  have hsum : ∑ x, F9 (noiseOp ρ f x) ≤
      ∑ x : Fin N → Bool, (F9 ρ + 120 * (noiseOp ρ f x ^2 - ρ*|noiseOp ρ f x|)
        - L * (D (noiseOp ρ f x) - D ρ)) := by
    refine Finset.sum_le_sum fun x _ => ?_
    have := pointwise hρ hρ1 (abs_nonneg (noiseOp ρ f x)) (noise_abs_le h0 hρ1.le hf x)
    rwa [F9_abs, D_abs, sq_abs] at this
  have heq : ∑ x : Fin N → Bool, (F9 ρ + 120 * (noiseOp ρ f x ^2 - ρ*|noiseOp ρ f x|)
        - L * (D (noiseOp ρ f x) - D ρ))
      = 2^N * F9 ρ + 120 * (S2 ρ f - ρ * ∑ x, |noiseOp ρ f x|)
        - L * (∑ x, D (noiseOp ρ f x) - 2^N * D ρ) := by
    unfold S2
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  unfold expect
  rw [div_lt_iff₀ hP]
  have m1 : ρ * S1 ρ f ≤ ρ * ∑ x, |noiseOp ρ f x| := mul_le_mul_of_nonneg_left hS1 h0
  have m2 : 0 < L * (∑ x, D (noiseOp ρ f x) - 2^N * D ρ) := mul_pos hLpos (by linarith)
  rw [heq] at hsum
  linarith

theorem bool_bdd {N : ℕ} {f : (Fin N → Bool) → ℝ} (h : IsBoolean f) : IsBounded f := fun x => by
  rcases h x with h | h <;> simp [h]

end Md4

theorem solution :
    ExteriorStrict := by
  intro N g ρ hb hB hm hnd h0 h1 h
  rcases h with h | h
  · exact SymQStab.Nine.exteriorLow N g ρ hb hB hm hnd h0 h
  · exact Md4.high N g ρ hb (Md4.bool_bdd hB) hnd h h1
