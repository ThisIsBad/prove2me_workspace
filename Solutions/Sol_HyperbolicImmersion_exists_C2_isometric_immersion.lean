import Mathlib
import Definitions.Def_HyperbolicImmersion_Defs
import Definitions.Def_SurfaceImmersion
import Theorems.Thm_OAI_ClosedSurfaceR4_FiniteOrderSmoothing_smooth_isometric_immersion

namespace HypR4
open Matrix UpperHalfPlane Topology
open scoped MatrixGroups

/-- `g` is the matrix of the quaternion `a + b i + c j + d ij`, `i² = 2`, `j² = 3`. -/
def Q (g : SL(2, ℝ)) (a b c d : ℤ) : Prop :=
  g 0 0 = a + b * √2 ∧ g 0 1 = c + d * √2 ∧ g 1 0 = 3 * (c - d * √2) ∧ g 1 1 = a - b * √2

lemma s2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)

lemma irr {a b : ℤ} (h : (a : ℝ) + b * √2 = 0) : a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra hb
    have h1 : √2 = ((-a / b : ℚ) : ℝ) := by
      push_cast; field_simp; linarith
    exact irrational_sqrt_two ⟨_, h1.symm⟩
  subst hb; simp at h; exact ⟨h, rfl⟩

lemma Q.norm {g : SL(2, ℝ)} {a b c d : ℤ} (h : Q g a b c d) :
    a ^ 2 - 2 * b ^ 2 - 3 * c ^ 2 + 6 * d ^ 2 = 1 := by
  have hd := g.det_coe
  rw [Matrix.det_fin_two] at hd
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [h1, h2, h3, h4] at hd
  have : (a : ℝ) ^ 2 - 2 * b ^ 2 - 3 * c ^ 2 + 6 * d ^ 2 = 1 := by
    linear_combination hd + (b ^ 2 - 3 * d ^ 2 : ℝ) * s2
  exact_mod_cast this

lemma Q.mul {g h : SL(2, ℝ)} {a b c d a' b' c' d' : ℤ} (hg : Q g a b c d) (hh : Q h a' b' c' d') :
    Q (g * h) (a * a' + 2 * b * b' + 3 * c * c' - 6 * d * d')
      (a * b' + b * a' - 3 * c * d' + 3 * d * c')
      (a * c' + c * a' + 2 * b * d' - 2 * d * b')
      (a * d' + d * a' + b * c' - c * b') := by
  obtain ⟨h1, h2, h3, h4⟩ := hg
  obtain ⟨k1, k2, k3, k4⟩ := hh
  have e : ∀ i j, (g * h) i j = g i 0 * h 0 j + g i 1 * h 1 j := fun i j => by
    rw [← Fin.sum_univ_two (f := fun k => g i k * h k j), ← Matrix.mul_apply]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [e, h1, h2, h3, h4, k1, k2, k3, k4] <;> push_cast
  · linear_combination (b * b' - 3 * d * d' : ℝ) * s2
  · linear_combination (b * d' - d * b' : ℝ) * s2
  · linear_combination (3 * (b * d' - d * b') : ℝ) * s2
  · linear_combination (b * b' - 3 * d * d' : ℝ) * s2

lemma Q.inv {g : SL(2, ℝ)} {a b c d : ℤ} (hg : Q g a b c d) : Q g⁻¹ a (-b) (-c) (-d) := by
  obtain ⟨h1, h2, h3, h4⟩ := hg
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [Matrix.adjugate_fin_two, h1, h2, h3, h4] <;> ring

lemma Q.one : Q 1 1 0 0 0 := by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp

/-- Norm one units of `ℤ⟨i,j⟩`. -/
def Gam : Subgroup SL(2, ℝ) where
  carrier := {g | ∃ a b c d, Q g a b c d}
  one_mem' := ⟨_, _, _, _, Q.one⟩
  mul_mem' := by rintro g h ⟨_, _, _, _, hg⟩ ⟨_, _, _, _, hh⟩; exact ⟨_, _, _, _, hg.mul hh⟩
  inv_mem' := by rintro g ⟨_, _, _, _, hg⟩; exact ⟨_, _, _, _, hg.inv⟩

/-- Principal congruence subgroup of level three. -/
def Gam3 : Subgroup SL(2, ℝ) where
  carrier := {g | ∃ a b c d, Q g (1 + 3 * a) (3 * b) (3 * c) (3 * d)}
  one_mem' := ⟨0, 0, 0, 0, by simpa using Q.one⟩
  mul_mem' := by
    rintro g h ⟨a, b, c, d, hg⟩ ⟨a', b', c', d', hh⟩
    refine ⟨a + a' + 3 * a * a' + 6 * b * b' + 9 * c * c' - 18 * d * d',
      b' + b + 3 * a * b' + 3 * b * a' - 9 * c * d' + 9 * d * c',
      c' + c + 3 * a * c' + 3 * c * a' + 6 * b * d' - 6 * d * b',
      d' + d + 3 * a * d' + 3 * d * a' + 3 * b * c' - 3 * c * b', ?_⟩
    convert hg.mul hh using 1 <;> ring
  inv_mem' := by
    rintro g ⟨a, b, c, d, hg⟩
    refine ⟨a, -b, -c, -d, ?_⟩
    convert hg.inv using 1 <;> ring

lemma Gam3_le : Gam3 ≤ Gam := by rintro g ⟨_, _, _, _, h⟩; exact ⟨_, _, _, _, h⟩

instance : DiscreteTopology Gam := by
  have hc : ∀ i j : Fin 2, Continuous fun g : Gam => (g : SL(2, ℝ)) i j := fun i j => by
    have : Continuous fun g : SL(2, ℝ) => (g : Matrix (Fin 2) (Fin 2) ℝ) i j := by fun_prop
    exact this.comp continuous_subtype_val
  rw [discreteTopology_iff_isOpen_singleton_one]
  have hU : IsOpen {g : Gam | (|(g : SL(2, ℝ)) 0 0 - 1| < 1/2 ∧ |(g : SL(2, ℝ)) 1 1 - 1| < 1/2) ∧
      (|(g : SL(2, ℝ)) 0 1| < 1/4 ∧ |(g : SL(2, ℝ)) 1 0| < 1/4)} := by
    refine IsOpen.inter (IsOpen.inter ?_ ?_) (IsOpen.inter ?_ ?_)
    · exact isOpen_lt ((hc 0 0).sub continuous_const).abs continuous_const
    · exact isOpen_lt ((hc 1 1).sub continuous_const).abs continuous_const
    · exact isOpen_lt (hc 0 1).abs continuous_const
    · exact isOpen_lt (hc 1 0).abs continuous_const
  convert hU
  ext ⟨g, hg⟩
  constructor
  · intro hg
    have : g = 1 := congrArg Subtype.val hg
    subst this; norm_num
  · obtain ⟨a, b, c, d, h1, h2, h3, h4⟩ := hg
    intro hh
    change ((|g 0 0 - 1| < 1/2 ∧ |g 1 1 - 1| < 1/2) ∧ (|g 0 1| < 1/4 ∧ |g 1 0| < 1/4)) at hh
    rw [h1, h2, h3, h4] at hh
    revert hh
    simp only [abs_lt]
    rintro ⟨⟨⟨p1, p2⟩, p3, p4⟩, ⟨p5, p6⟩, p7, p8⟩
    have e1 : a = 1 := by
      have u : (a : ℝ) < 2 := by linarith
      have v : (0 : ℝ) < a := by linarith
      have u' : a < 2 := by exact_mod_cast u
      have v' : 0 < a := by exact_mod_cast v
      omega
    have e2 : c = 0 := by
      have u : (c : ℝ) < 1 := by linarith
      have v : (-1 : ℝ) < c := by linarith
      have u' : c < 1 := by exact_mod_cast u
      have v' : -1 < c := by exact_mod_cast v
      omega
    have hs : 1 < √2 := by rw [Real.lt_sqrt] <;> norm_num
    subst e1 e2
    push_cast at *
    have key : ∀ n : ℤ, |(n : ℝ) * √2| < 1 → n = 0 := by
      intro n hn
      rw [abs_mul, abs_of_pos (by linarith : 0 < √2)] at hn
      have : |(n : ℝ)| < 1 := by nlinarith [abs_nonneg (n : ℝ)]
      have : |n| < 1 := by exact_mod_cast this
      exact Int.abs_lt_one_iff.mp this
    have e3 := key b (by rw [abs_lt]; constructor <;> linarith)
    have e4 := key d (by rw [abs_lt]; constructor <;> linarith)
    subst e3 e4
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h1, h2, h3, h4]

instance : ProperlyDiscontinuousSMul Gam3 ℍ :=
  Subgroup.properlyDiscontinuousSMul_of_le (G := Gam) inferInstance Gam3_le

/-! ### Reduction -/
noncomputable def T (z : ℍ) : ℝ := (3 * (z.re ^ 2 + z.im ^ 2) + 1) / z.im

lemma T_smul' (g : SL(2, ℝ)) (z : ℍ) :
    T (g • z) = (3 * ((g 0 0 * z.re + g 0 1) ^ 2 + (g 0 0 * z.im) ^ 2)
      + ((g 1 0 * z.re + g 1 1) ^ 2 + (g 1 0 * z.im) ^ 2)) / z.im := by
  have hz := z.im_pos
  have hD : 0 < (g 1 0 * z.re + g 1 1) ^ 2 + (g 1 0 * z.im) ^ 2 := by
    have := normSq_denom_pos (g : GL (Fin 2) ℝ) z.im_ne_zero
    rw [Complex.normSq_apply] at this
    simp [denom] at this
    nlinarith
  have him : (g • z).im = z.im / ((g 1 0 * z.re + g 1 1) ^ 2 + (g 1 0 * z.im) ^ 2) := by
    have := UpperHalfPlane.im_smul_eq_div_normSq (g : GL (Fin 2) ℝ) z
    rw [Complex.normSq_apply] at this
    simp [denom] at this
    rw [show g • z = (g : GL (Fin 2) ℝ) • z from rfl, this]
    congr 1; ring
  have hns : (g • z).re ^ 2 + (g • z).im ^ 2 =
      ((g 0 0 * z.re + g 0 1) ^ 2 + (g 0 0 * z.im) ^ 2) /
      ((g 1 0 * z.re + g 1 1) ^ 2 + (g 1 0 * z.im) ^ 2) := by
    have h1 : (g • z).re ^ 2 + (g • z).im ^ 2 = Complex.normSq ((g • z : ℍ) : ℂ) := by
      rw [Complex.normSq_apply]; simp; ring
    rw [h1, coe_specialLinearGroup_apply, Complex.normSq_div, Complex.normSq_apply,
      Complex.normSq_apply]
    simp; congr 1 <;> ring
  rw [T, hns, him]
  generalize (g 0 0 * z.re + g 0 1) ^ 2 + (g 0 0 * z.im) ^ 2 = N
  generalize (g 1 0 * z.re + g 1 1) ^ 2 + (g 1 0 * z.im) ^ 2 = D at *
  field_simp

lemma T_smul {g : SL(2, ℝ)} {a b c d : ℤ} (h : Q g a b c d) (z : ℍ) :
    T (g • z) = T z + 2 * ((2 * b ^ 2 + 3 * c ^ 2) * T z
      + (a * b - 3 * c * d) * (√2 * ((3 * (z.re ^ 2 + z.im ^ 2) - 1) / z.im))
      + 3 * (a * c + 2 * b * d) * (2 * z.re / z.im)) := by
  have hn : (a : ℝ) ^ 2 - 2 * b ^ 2 - 3 * c ^ 2 + 6 * d ^ 2 = 1 := by exact_mod_cast h.norm
  have hz := z.im_pos
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [T_smul', h1, h2, h3, h4, T]
  field_simp
  generalize z.re = x
  generalize z.im = y
  have hs := s2
  generalize √2 = s at *
  linear_combination (3 * (x ^ 2 + y ^ 2) + 1) * hn + (3 * (x ^ 2 + y ^ 2) * (b ^ 2 + 3 * d ^ 2)
    + (3 * d ^ 2 + b ^ 2) + 12 * b * d * x) * hs

/-- explicit elements -/
lemma exQ (a b c d : ℤ) (h : a ^ 2 - 2 * b ^ 2 - 3 * c ^ 2 + 6 * d ^ 2 = 1) :
    ∃ g : SL(2, ℝ), Q g a b c d := by
  refine ⟨⟨!![a + b * √2, c + d * √2; 3 * (c - d * √2), a - b * √2], ?_⟩, ?_⟩
  · have : (a : ℝ) ^ 2 - 2 * b ^ 2 - 3 * c ^ 2 + 6 * d ^ 2 = 1 := by exact_mod_cast h
    rw [Matrix.det_fin_two_of]
    linear_combination this - (b ^ 2 - 3 * d ^ 2 : ℝ) * s2
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp

lemma step (z : ℍ) (h : 21 < T z) : ∃ g ∈ Gam, T (g • z) < T z := by
  by_contra! hc
  have key : ∀ a b c d : ℤ, a ^ 2 - 2 * b ^ 2 - 3 * c ^ 2 + 6 * d ^ 2 = 1 →
      0 ≤ ((2 * b ^ 2 + 3 * c ^ 2) * T z
      + (a * b - 3 * c * d) * (√2 * ((3 * (z.re ^ 2 + z.im ^ 2) - 1) / z.im))
      + 3 * (a * c + 2 * b * d) * (2 * z.re / z.im) : ℝ) := by
    intro a b c d hn
    obtain ⟨g, hg⟩ := exQ a b c d hn
    have h1 := hc g ⟨_, _, _, _, hg⟩
    rw [T_smul hg] at h1
    linarith
  have hz := z.im_pos
  have hrel : T z ^ 2 - (√2 * ((3 * (z.re ^ 2 + z.im ^ 2) - 1) / z.im)) ^ 2 / 2
      - 3 * (2 * z.re / z.im) ^ 2 = 12 := by
    rw [T, mul_pow, sq √2, s2]; field_simp; ring
  generalize √2 * ((3 * (z.re ^ 2 + z.im ^ 2) - 1) / z.im) = X at *
  generalize 2 * z.re / z.im = W at *
  generalize T z = t at *
  have k1 := key 2 0 (-1) 0 (by norm_num)
  have k2 := key (-2) 0 (-1) 0 (by norm_num)
  have k3 := key 3 (-2) 0 0 (by norm_num)
  have k4 := key (-3) (-2) 0 0 (by norm_num)
  have k5 := key 0 (-1) (-1) 1 (by norm_num)
  have k6 := key 0 (-1) 1 (-1) (by norm_num)
  have k7 := key 0 (-1) (-1) (-1) (by norm_num)
  have k8 := key 0 (-1) 1 1 (by norm_num)
  norm_num at k1 k2 k3 k4 k5 k6 k7 k8
  have a1 : 2 * |W| ≤ t := by cases abs_cases W <;> linarith
  have a2 : 3 * |X| ≤ 4 * t := by cases abs_cases X <;> linarith
  have a3 : 3 * |X| + 6 * |W| ≤ 5 * t := by
    cases abs_cases X <;> cases abs_cases W <;> linarith
  rw [← sq_abs X, ← sq_abs W] at hrel
  have p1 := abs_nonneg X
  have p2 := abs_nonneg W
  generalize |X| = x at *
  generalize |W| = w at *
  have : 36 * (x ^ 2 / 2 + 3 * w ^ 2) ≤ 35 * t ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 a2), mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 a3), mul_nonneg (sub_nonneg.2 a2) (sub_nonneg.2 a3), mul_nonneg p1 (sub_nonneg.2 a2), mul_nonneg p2 (sub_nonneg.2 a1), mul_nonneg p1 (sub_nonneg.2 a3), mul_nonneg p2 (sub_nonneg.2 a3), mul_nonneg p1 p2]
  nlinarith


lemma fix_one {g : SL(2, ℝ)} (hg : g ∈ Gam3) {z : ℍ} (h : g • z = z) : g = 1 := by
  obtain ⟨a, b, c, d, hq⟩ := hg
  have hn := hq.norm
  have hdet := g.det_coe
  rw [Matrix.det_fin_two] at hdet
  have hz := z.im_pos
  have hne : ((g 1 0 : ℝ) : ℂ) * z + ((g 1 1 : ℝ) : ℂ) ≠ 0 := by
    simpa [denom] using denom_ne_zero (g : GL (Fin 2) ℝ) z
  have h1 : ((g • z : ℍ) : ℂ) = z := by rw [h]
  rw [coe_specialLinearGroup_apply] at h1
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at h1
  rw [div_eq_iff hne] at h1
  have hre := congrArg Complex.re h1
  have him := congrArg Complex.im h1
  simp at hre him
  obtain ⟨q1, q2, q3, q4⟩ := hq
  have e1 : g 0 0 - g 1 1 = 2 * g 1 0 * z.re := by
    have : z.im * (g 0 0 - g 1 1 - 2 * g 1 0 * z.re) = 0 := by linear_combination him
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hz.ne'
    · linarith
  have e2 : g 0 1 = - g 1 0 * (z.re ^ 2 + z.im ^ 2) := by
    linear_combination hre - z.re * e1
  have e3 : (1 + 3 * a : ℝ) ^ 2 = 1 - (g 1 0 * z.im) ^ 2 := by
    have : g 0 0 + g 1 1 = 2 * (1 + 3 * a) := by rw [q1, q4]; push_cast; ring
    have h4 : (g 0 0 + g 1 1) ^ 2 = 4 - 4 * (g 1 0 * z.im) ^ 2 := by
      linear_combination 4 * hdet + (g 0 0 - g 1 1 + 2 * g 1 0 * z.re) * e1 + 4 * g 1 0 * e2
    rw [this] at h4; linarith
  have e4 : (1 + 3 * a) ^ 2 ≤ 1 := by
    have : (1 + 3 * a : ℝ) ^ 2 ≤ 1 := by rw [e3]; linarith [sq_nonneg (g 1 0 * z.im)]
    exact_mod_cast this
  have e5 : a = 0 := by nlinarith [abs_le.1 ((sq_le_one_iff_abs_le_one _).1 e4)]
  subst e5
  have e6 : g 1 0 = 0 := by
    have : (g 1 0 * z.im) ^ 2 = 0 := by push_cast at e3; linarith
    rcases mul_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 this) with h | h
    · exact h
    · exact absurd h hz.ne'
  rw [e6] at e1 e2
  have e7 : g 0 1 = 0 := by rw [e2]; ring
  have e8 : g 0 0 + g 1 1 = 2 := by rw [q1, q4]; push_cast; ring
  ext i j
  fin_cases i <;> fin_cases j <;> simp [e6, e7] <;> linarith

instance : IsCancelSMul Gam3 ℍ where
  right_cancel' g h z e := by
    have : (h⁻¹ * g : Gam3) • z = z := by rw [mul_smul, e, inv_smul_smul]
    have h2 := fix_one (h⁻¹ * g : Gam3).2 (z := z) this
    have h3 : h⁻¹ * g = 1 := Subtype.ext h2
    exact (inv_mul_eq_one.1 h3).symm

lemma T_pos (z : ℍ) : 0 < T z := by have := z.im_pos; unfold T; positivity

lemma isCompact_T (c : ℝ) : IsCompact {z : ℍ | T z ≤ c} := by
  rw [isOpenEmbedding_coe.isInducing.isCompact_iff]
  have : ((↑) : ℍ → ℂ) '' {z : ℍ | T z ≤ c} =
      {w : ℂ | (3 * (w.re ^ 2 + w.im ^ 2) + 1 ≤ c * w.im) ∧ 0 ≤ w.im} := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      have h := z.im_pos
      rw [Set.mem_ofPred_eq, T, div_le_iff₀ h] at hz
      exact ⟨hz, h.le⟩
    · rintro ⟨h1, h2⟩
      have h : 0 < w.im := by
        rcases h2.eq_or_lt with h | h
        · rw [← h] at h1; nlinarith [sq_nonneg w.re]
        · exact h
      refine ⟨⟨w, h⟩, ?_, rfl⟩
      rw [Set.mem_ofPred_eq, T, div_le_iff₀ (UpperHalfPlane.im_pos _)]
      exact h1
  rw [this]
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have c1 : IsClosed {w : ℂ | 3 * (w.re ^ 2 + w.im ^ 2) + 1 ≤ c * w.im} :=
      isClosed_le (by fun_prop) (by fun_prop)
    have c2 : IsClosed {w : ℂ | 0 ≤ w.im} := isClosed_le (by fun_prop) (by fun_prop)
    exact c1.inter c2
  · refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := |c|)).subset ?_
    rintro w ⟨h1, h2⟩
    rw [mem_closedBall_zero_iff]
    have h3 : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have h4 : w.im ≤ ‖w‖ := (le_abs_self _).trans (Complex.abs_im_le_norm w)
    have h5 : c * w.im ≤ |c| * ‖w‖ := mul_le_mul (le_abs_self c) h4 h2 (abs_nonneg c)
    by_contra! h
    nlinarith [norm_nonneg w, abs_nonneg c]

open Pointwise in
lemma reduce (z : ℍ) : ∃ g ∈ Gam, T (g • z) ≤ 21 := by
  have hf : {g : SL(2, ℝ) | g ∈ Gam ∧ T (g • z) ≤ T z}.Finite := by
    have h := (Subgroup.properlyDiscontinuousSMul_iff Gam).1
      (inferInstance : ProperlyDiscontinuousSMul Gam ℍ) (isCompact_singleton (x := z))
      (isCompact_T (T z))
    refine h.subset ?_
    rintro g ⟨h1, h2⟩
    exact ⟨h1, g • z, Set.smul_mem_smul_set rfl, h2⟩
  obtain ⟨g, ⟨hg, hgz⟩, hmin⟩ := Set.exists_min_image _ (fun g : SL(2, ℝ) => T (g • z)) hf
    ⟨1, Gam.one_mem, by rw [one_smul]⟩
  refine ⟨g, hg, ?_⟩
  by_contra! h
  obtain ⟨g', hg', hlt⟩ := step (g • z) h
  rw [← mul_smul] at hlt
  exact absurd (hmin (g' * g) ⟨Gam.mul_mem hg' hg, hlt.le.trans hgz⟩) (not_le.2 hlt)

lemma cong {g h : SL(2, ℝ)} {a b c d a' b' c' d' : ℤ} (hg : Q g a b c d) (hh : Q h a' b' c' d')
    (ha : (a : ZMod 3) = a') (hb : (b : ZMod 3) = b') (hc : (c : ZMod 3) = c')
    (hd : (d : ZMod 3) = d') : g * h⁻¹ ∈ Gam3 := by
  have hn := hh.norm
  have k : ∀ x y : ℤ, (x : ZMod 3) = y → ∃ t, x = y + 3 * t := by
    intro x y h
    obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub y x 3).1 h.symm
    exact ⟨t, by push_cast at ht; linarith⟩
  obtain ⟨p, rfl⟩ := k _ _ ha
  obtain ⟨q, rfl⟩ := k _ _ hb
  obtain ⟨r, rfl⟩ := k _ _ hc
  obtain ⟨s, rfl⟩ := k _ _ hd
  refine ⟨p * a' - 2 * q * b' - 3 * r * c' + 6 * s * d',
    q * a' - p * b' + 3 * r * d' - 3 * s * c',
    r * a' - p * c' - 2 * q * d' + 2 * s * b',
    s * a' - p * d' - q * c' + r * b', ?_⟩
  convert hg.mul hh.inv using 1
  · linear_combination -hn
  all_goals ring

lemma cocompact : ∃ K : Set ℍ, IsCompact K ∧ ∀ z : ℍ, ∃ g ∈ Gam3, g • z ∈ K := by
  classical
  let P (v : Fin 4 → ZMod 3) (g : SL(2, ℝ)) : Prop :=
    ∃ a b c d : ℤ, Q g a b c d ∧ ![(a : ZMod 3), b, c, d] = v
  let r (v : Fin 4 → ZMod 3) : SL(2, ℝ) := if h : ∃ g, P v g then h.choose else 1
  refine ⟨⋃ v, (r v • ·) '' {z : ℍ | T z ≤ 21},
    isCompact_iUnion fun v => (isCompact_T _).image (continuous_const_smul _), fun z => ?_⟩
  obtain ⟨g, hg, hT⟩ := reduce z
  obtain ⟨a, b, c, d, hq⟩ := Gam.inv_mem hg
  let v : Fin 4 → ZMod 3 := ![a, b, c, d]
  have hv : ∃ g, P v g := ⟨g⁻¹, a, b, c, d, hq, rfl⟩
  have hr : P v (r v) := by simp only [r, dif_pos hv]; exact hv.choose_spec
  obtain ⟨a', b', c', d', hq', hv'⟩ := hr
  have h0 := congrFun hv' 0
  have h1 := congrFun hv' 1
  have h2 := congrFun hv' 2
  have h3 := congrFun hv' 3
  simp [v] at h0 h1 h2 h3
  have hm := cong hq' hq h0 h1 h2 h3
  rw [inv_inv] at hm
  refine ⟨_, hm, Set.mem_iUnion.2 ⟨v, g • z, hT, ?_⟩⟩
  simp [mul_smul]

/-- The closed hyperbolic surface. -/
abbrev M := MulAction.orbitRel.Quotient Gam3 ℍ

/-- The projection. -/
noncomputable def pr : ℍ → M := Quotient.mk _

lemma pr_surj : Function.Surjective pr := Quotient.mk_surjective

instance : CompactSpace M := by
  obtain ⟨K, hK, h⟩ := cocompact
  have : pr '' K = Set.univ := by
    refine Set.eq_univ_of_forall fun m => ?_
    obtain ⟨z, rfl⟩ := pr_surj m
    obtain ⟨g, hg, hz⟩ := h z
    refine ⟨g • z, hz, Quotient.sound ?_⟩
    exact ⟨⟨g, hg⟩, rfl⟩
  refine ⟨this ▸ hK.image continuous_quotient_mk'⟩

instance : SecondCountableTopology M := ContinuousConstSMul.secondCountableTopology
example : T2Space M := inferInstance

lemma pr_cov : IsQuotientCoveringMap pr Gam3 :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

lemma pr_eq {z w : ℍ} (h : pr z = pr w) : ∃ g ∈ Gam3, g • w = z := by
  obtain ⟨g, hg⟩ := pr_cov.apply_eq_iff_mem_orbit.1 h
  exact ⟨g, g.2, hg⟩
open scoped Manifold ContDiff
open Module

abbrev E2 := EuclideanSpace ℝ (Fin 2)

noncomputable def L : ℂ ≃ₗᵢ[ℝ] E2 := Complex.orthonormalBasisOneI.repr

noncomputable def phi (z : ℍ) : E2 := L z

lemma phi_open : IsOpenEmbedding phi := L.toHomeomorph.isOpenEmbedding.comp isOpenEmbedding_coe

noncomputable def ht (p : E2) : ℝ := (L.symm p).im

lemma ht_phi (z : ℍ) : ht (phi z) = z.im := by simp [ht, phi]

lemma contDiff_ht : ContDiff ℝ ∞ ht :=
  Complex.imCLM.contDiff.comp L.symm.contDiff

noncomputable def psi (p : E2) : ℍ := ofComplex (L.symm p)

lemma psi_phi (z : ℍ) : psi (phi z) = z := by simp [psi, phi, ofComplex_apply]

lemma phi_psi {p : E2} (h : 0 < ht p) : phi (psi p) = p := by
  simp only [phi, psi]
  rw [ofComplex_apply_of_im_pos h]
  exact L.apply_symm_apply p

/-- The action in the coordinates `E2`. -/
noncomputable def G (g : SL(2, ℝ)) (p : E2) : E2 := phi (g • psi p)

lemma det_pos (g : SL(2, ℝ)) : 0 < (g : GL (Fin 2) ℝ).val.det := by simp

lemma G_eq (g : SL(2, ℝ)) : G g = L ∘ (fun z : ℂ => (((g : GL (Fin 2) ℝ) • ofComplex z : ℍ) : ℂ))
    ∘ L.symm := rfl

lemma G_contDiffAt (g : SL(2, ℝ)) (z : ℍ) : ContDiffAt ℝ ∞ (G g) (phi z) := by
  have h := (analyticAt_smul (det_pos g) z).contDiffAt (n := ∞) |>.restrict_scalars ℝ
  rw [G_eq]
  refine L.contDiff.contDiffAt.comp _ (ContDiffAt.comp _ ?_ L.symm.contDiff.contDiffAt)
  simpa [phi] using h

lemma G_deriv (g : SL(2, ℝ)) (z : ℍ) : ∃ D : E2 →L[ℝ] E2, HasFDerivAt (G g) D (phi z) ∧
    ∀ v w, inner ℝ (D v) (D w) = ((g • z).im / z.im) ^ 2 * inner ℝ v w := by
  have h := (hasStrictDerivAt_smul (det_pos g) z).hasDerivAt
  set c : ℂ := ((g : GL (Fin 2) ℝ).val.det : ℂ) / denom g z ^ 2 with hc
  have hn : Complex.normSq c = ((g • z).im / z.im) ^ 2 := by
    have h1 := UpperHalfPlane.im_smul_eq_div_normSq (g : GL (Fin 2) ℝ) z
    have h2 := z.im_pos
    rw [show g • z = (g : GL (Fin 2) ℝ) • z from rfl, h1, hc]
    simp
    field_simp
  have h' := h.hasFDerivAt.restrictScalars ℝ
  refine ⟨(L.toContinuousLinearEquiv : ℂ →L[ℝ] E2) ∘L
    (((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ) ∘L
      (L.symm.toContinuousLinearEquiv : E2 →L[ℝ] ℂ)), ?_, ?_⟩
  · rw [G_eq]
    refine L.toContinuousLinearEquiv.hasFDerivAt.comp _
      (HasFDerivAt.comp _ ?_ L.symm.toContinuousLinearEquiv.hasFDerivAt)
    simpa [phi] using h'
  · intro v w
    simp only [ContinuousLinearMap.comp_apply]
    change inner ℝ (L (L.symm v • c)) (L (L.symm w • c)) = _
    rw [L.inner_map_map, ← L.symm.inner_map_map v w, ← hn]
    generalize L.symm v = a
    generalize L.symm w = b
    simp [Complex.inner, Complex.normSq_apply]
    ring

/-! ### Charts -/
noncomputable def sec (m : M) : ℍ := (pr_surj m).choose
lemma pr_sec (m : M) : pr (sec m) = m := (pr_surj m).choose_spec

lemma pr_loc : IsLocalHomeomorph pr := pr_cov.isCoveringMap.isLocalHomeomorph

noncomputable def ee (m : M) : OpenPartialHomeomorph ℍ M := (pr_loc (sec m)).choose
lemma sec_mem (m : M) : sec m ∈ (ee m).source := (pr_loc (sec m)).choose_spec.1
lemma ee_eq (m : M) : (ee m : ℍ → M) = pr := (pr_loc (sec m)).choose_spec.2.symm

noncomputable def ch (m : M) : OpenPartialHomeomorph M E2 :=
  (ee m).symm.trans (phi_open.toOpenPartialHomeomorph phi)

lemma ch_apply (m x : M) : ch m x = phi ((ee m).symm x) := rfl
lemma ch_source (m : M) : (ch m).source = (ee m).target := by
  simp [ch]
lemma ch_target {m : M} {p : E2} (hp : p ∈ (ch m).target) :
    ∃ z ∈ (ee m).source, phi z = p ∧ (ch m).symm p = pr z := by
  have h1 := (ch m).right_inv hp
  have h2 := (ch m).map_target hp
  rw [ch_source] at h2
  refine ⟨(ee m).symm ((ch m).symm p), (ee m).map_target h2, h1, ?_⟩
  rw [← ee_eq m, (ee m).right_inv h2]
lemma mem_ch (m : M) : m ∈ (ch m).source := by
  rw [ch_source]
  have := (ee m).map_source (sec_mem m)
  rwa [ee_eq, pr_sec] at this
lemma ch_self (m : M) : ch m m = phi (sec m) := by
  rw [ch_apply]
  congr 1
  have := (ee m).left_inv (sec_mem m)
  rwa [ee_eq, pr_sec] at this

noncomputable instance : ChartedSpace E2 M where
  atlas := Set.range ch
  chartAt := ch
  mem_chart_source := mem_ch
  chart_mem_atlas m := ⟨m, rfl⟩

lemma chartAt_eq (m : M) : chartAt E2 m = ch m := rfl

/-- Local lifts differ by group elements. -/
lemma loc (m : M) (z : ℍ) (h : pr z ∈ (ee m).target) :
    ∃ g ∈ Gam3, (ee m).symm (pr z) = g • z ∧ ∀ᶠ w in 𝓝 z, (ee m).symm (pr w) = g • w := by
  have h1 : pr ((ee m).symm (pr z)) = pr z := by
    have := (ee m).right_inv h
    rwa [ee_eq] at this
  obtain ⟨g, hg, hgz⟩ := pr_eq h1
  refine ⟨g, hg, hgz.symm, ?_⟩
  have hpc : Continuous pr := pr_loc.continuous
  have c1 : ∀ᶠ w in 𝓝 z, pr w ∈ (ee m).target :=
    hpc.continuousAt.eventually ((ee m).open_target.mem_nhds h)
  have c2 : ∀ᶠ w in 𝓝 z, g • w ∈ (ee m).source := by
    refine (continuous_const_smul g).continuousAt.eventually ((ee m).open_source.mem_nhds ?_)
    change g • z ∈ _
    rw [hgz]; exact (ee m).map_target h
  filter_upwards [c1, c2] with w w1 w2
  have h3 : pr (g • w) = pr w := pr_cov.map_smul (⟨g, hg⟩ : Gam3)
  have h4 := (ee m).left_inv w2
  rw [ee_eq, h3] at h4
  exact h4

lemma ev_phi {P : E2 → Prop} {z : ℍ} (h : ∀ᶠ w in 𝓝 z, P (phi w)) : ∀ᶠ p in 𝓝 (phi z), P p := by
  rw [← phi_open.map_nhds_eq]; exact h

lemma trans_eq (m m' : M) (z : ℍ) (hz : z ∈ (ee m).source) (h : pr z ∈ (ee m').target) :
    ∃ g ∈ Gam3, (ee m').symm (pr z) = g • z ∧
      ∀ᶠ p in 𝓝 (phi z), ch m' ((ch m).symm p) = G g p := by
  obtain ⟨g, hg, h1, h2⟩ := loc m' z h
  refine ⟨g, hg, h1, ev_phi ?_⟩
  filter_upwards [h2, (ee m).open_source.mem_nhds hz] with w w1 w2
  have : (ch m).symm (phi w) = pr w := by
    have h3 := (ch m).left_inv (x := pr w) (by
      rw [ch_source, ← ee_eq m]; exact (ee m).map_source w2)
    rw [ch_apply] at h3
    have h4 := (ee m).left_inv w2
    rw [ee_eq] at h4
    rwa [h4] at h3
  rw [this, ch_apply, w1, G, psi_phi]

instance : IsManifold 𝓘(ℝ, E2) ∞ M := by
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨m, rfl⟩ ⟨m', rfl⟩
  intro p hp
  have hp' : p ∈ ((ch m).symm ≫ₕ ch m').source := by simpa using hp
  rw [OpenPartialHomeomorph.trans_source] at hp'
  obtain ⟨z, hz, rfl, h2⟩ := ch_target (m := m) hp'.1
  have h3 : pr z ∈ (ee m').target := by
    have := hp'.2
    rw [Set.mem_preimage, h2, ch_source] at this; exact this
  obtain ⟨g, -, -, h4⟩ := trans_eq m m' z hz h3
  exact ((G_contDiffAt g z).congr_of_eventuallyEq h4).contDiffWithinAt

lemma chart_change (m0 x : M) (hx : x ∈ (ch m0).source) :
    ∃ D : E2 →L[ℝ] E2, HasFDerivAt (fun p => ch x ((ch m0).symm p)) D (ch m0 x) ∧
      ∀ v w, inner ℝ (D v) (D w) = (ht (ch x x) / ht (ch m0 x)) ^ 2 * inner ℝ v w := by
  obtain ⟨z, hz, h1, h2⟩ := ch_target ((ch m0).map_source hx)
  rw [(ch m0).left_inv hx] at h2
  obtain ⟨g, -, h3, h4⟩ := trans_eq m0 x z hz (by rw [← h2, ← ch_source]; exact mem_ch x)
  obtain ⟨D, hD, hD'⟩ := G_deriv g z
  refine ⟨D, ?_, fun v w => ?_⟩
  · rw [← h1]; exact hD.congr_of_eventuallyEq h4
  · rw [hD', ← h1, ht_phi, ch_apply x x]
    conv_rhs => rw [show (ee x).symm x = g • z by rw [← h3, ← h2], ht_phi]

lemma ht_ch_pos (m x : M) : 0 < ht (ch m x) := by
  rw [ch_apply, ht_phi]; exact UpperHalfPlane.im_pos _

/-- The Euclidean inner product, as a plain function. -/
noncomputable def ip (v w : E2) : ℝ := inner ℝ v w

noncomputable def B2 : E2 →L[ℝ] E2 →L[ℝ] ℝ := innerSL ℝ
lemma B2_apply (v w : E2) : B2 v w = ip v w := rfl

lemma symmL_eq (m0 x : M) (hx : x ∈ (ch m0).source) : ∃ D : E2 →L[ℝ] E2,
    (trivializationAt E2 (TangentSpace 𝓘(ℝ, E2) : M → Type _) m0).symmL ℝ x = D ∧
    ∀ v w, ip (D v) (D w) = (ht (ch x x) / ht (ch m0 x)) ^ 2 * ip v w := by
  obtain ⟨D, hD, h⟩ := chart_change m0 x hx
  refine ⟨D, ?_, h⟩
  rw [TangentBundle.symmL_trivializationAt_eq_core hx, tangentBundleCore_coordChange_achart]
  simp only [mfld_simps, fderivWithin_univ]
  exact hD.fderiv

lemma contDiff_smul_vec {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (B : V) :
    ContDiff ℝ ∞ (fun t : ℝ => t • B) := contDiff_id.smul contDiff_const

lemma key_smooth (m0 : M) : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2 →L[ℝ] E2 →L[ℝ] ℝ) ∞
    (fun x : M => ((ht (ch m0 x)) ^ 2)⁻¹ • B2) m0 := by
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (ch m0) m0 := contMDiffAt_extChartAt
  have h2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (fun x => ht (ch m0 x)) m0 :=
    contDiff_ht.contDiffAt.contMDiffAt.comp m0 h1
  have h4 : ContDiffAt ℝ ∞ (fun t : ℝ => (t ^ 2)⁻¹) (ht (ch m0 m0)) :=
    ContDiffAt.inv (contDiffAt_id.pow 2) (pow_ne_zero 2 (ht_ch_pos m0 m0).ne')
  have h3 : ContDiffAt ℝ ∞ (fun t : ℝ => (t ^ 2)⁻¹ • B2) (ht (ch m0 m0)) :=
    (contDiff_smul_vec B2).contDiffAt.comp (ht (ch m0 m0)) h4
  exact h3.contMDiffAt.comp m0 h2

set_option backward.isDefEq.respectTransparency false in
noncomputable def gM : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E2) ∞ E2
    (fun p : M => TangentSpace 𝓘(ℝ, E2) p) where
  inner m := (((ht (ch m m)) ^ 2)⁻¹ • B2 : E2 →L[ℝ] E2 →L[ℝ] ℝ)
  symm m v w := by
    change ((ht (ch m m)) ^ 2)⁻¹ * ip v w = ((ht (ch m m)) ^ 2)⁻¹ * ip w v
    rw [ip, ip, real_inner_comm]
  pos m v hv := by
    have := ht_ch_pos m m
    change 0 < ((ht (ch m m)) ^ 2)⁻¹ * ip v v
    have h2 : 0 < ip v v := real_inner_self_pos.2 hv
    positivity
  isVonNBounded m := by
    have h := ht_ch_pos m m
    change Bornology.IsVonNBounded ℝ {v : E2 | ((ht (ch m m)) ^ 2)⁻¹ * inner ℝ v v < 1}
    refine (NormedSpace.isVonNBounded_ball ℝ E2 (ht (ch m m))).subset ?_
    intro v hv
    rw [Set.mem_ofPred_eq, real_inner_self_eq_norm_sq, inv_mul_lt_iff₀ (by positivity), mul_one] at hv
    rw [mem_ball_zero_iff]
    exact lt_of_pow_lt_pow_left₀ 2 h.le hv
  contMDiff := by
    intro m0
    rw [Bundle.contMDiffAt_section]
    have hev : ∀ᶠ x in 𝓝 m0, x ∈ (ch m0).source := (ch m0).open_source.mem_nhds (mem_ch m0)
    have key := key_smooth m0
    refine key.congr_of_eventuallyEq ?_
    filter_upwards [hev] with x hx
    ext v w
    have hx' : x ∈ (chartAt E2 m0).source := hx
    obtain ⟨D, hD, h⟩ := symmL_eq m0 x hx
    replace h := h v w
    have p1 := ht_ch_pos x x
    have p2 := ht_ch_pos m0 x
    have hmem : x ∈ (trivializationAt (E2 →L[ℝ] ℝ)
        (fun x : M => TangentSpace 𝓘(ℝ, E2) x →L[ℝ] ℝ) m0).baseSet := by
      rw [hom_trivializationAt_baseSet]; exact ⟨hx, Set.mem_univ _⟩
    simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates]
    simp [Bundle.Trivialization.coe_linearMapAt_of_mem _ hmem]
    simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates]
    simp
    rw [hD]
    change ((ht (ch x x)) ^ 2)⁻¹ * ip (D v) (D w) = ((ht (ch m0 x)) ^ 2)⁻¹ * ip v w
    rw [h]
    field_simp

lemma gM_apply (m : M) (v w : E2) : gM.inner m v w = ((ht (ch m m)) ^ 2)⁻¹ * ip v w := rfl
abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The real plane as `E2`. -/
noncomputable def J : (ℝ × ℝ) →L[ℝ] E2 :=
  (L.toContinuousLinearEquiv : ℂ →L[ℝ] E2) ∘L (Complex.equivRealProdCLM.symm : (ℝ × ℝ) →L[ℝ] ℂ)

lemma J_apply (v : ℝ × ℝ) : J v = L (Complex.equivRealProd.symm v) := rfl

lemma ht_J (v : ℝ × ℝ) : ht (J v) = v.2 := by
  rw [J_apply, ht, L.symm_apply_apply]; simp

lemma ip_J (v : ℝ × ℝ) : ip (J v) (J v) = v.1 ^ 2 + v.2 ^ 2 := by
  rw [J_apply, ip, L.inner_map_map, Complex.inner]; simp; ring

lemma final (F : M → E4) (hF : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E4) ∞ F)
    (hiso : ∀ (m : M) (v : E2), ‖(show E2 →L[ℝ] E4 from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E4) F m) v‖ ^ 2
      = ((ht (ch m m)) ^ 2)⁻¹ * ip v v) :
    ∃ f : ℝ × ℝ → E4, ContDiffOn ℝ ∞ f {p | 0 < p.2} ∧
      ∀ p : ℝ × ℝ, 0 < p.2 → ∀ v : ℝ × ℝ,
        ‖fderiv ℝ f p v‖ ^ 2 = (v.1 ^ 2 + v.2 ^ 2) / p.2 ^ 2 := by
  refine ⟨fun p => F (pr (psi (J p))), ?_⟩
  have main : ∀ p : ℝ × ℝ, 0 < p.2 → ContDiffAt ℝ ∞ (fun p => F (pr (psi (J p)))) p ∧
      ∀ v : ℝ × ℝ, ‖fderiv ℝ (fun p => F (pr (psi (J p)))) p v‖ ^ 2
        = (v.1 ^ 2 + v.2 ^ 2) / p.2 ^ 2 := by
    intro p hp
    set z := psi (J p) with hz
    have hzp : phi z = J p := phi_psi (by rw [ht_J]; exact hp)
    set m := pr z with hm
    have hmt : pr z ∈ (ee m).target := by rw [← ch_source]; exact mem_ch m
    obtain ⟨g, -, h1, h2⟩ := loc m z hmt
    have hmm : ch m m = G g (J p) := by
      rw [ch_apply, G, ← hzp, psi_phi, ← h1]
    let H : E2 → E4 := F ∘ (ch m).symm
    have hH : ContDiffAt ℝ ∞ H (ch m m) := by
      have h := (contMDiffAt_iff.1 (hF m)).2
      simp only [mfld_simps, contDiffWithinAt_univ] at h
      exact h
    have hHd : (show E2 →L[ℝ] E4 from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E4) F m) = fderiv ℝ H (ch m m) := by
      have h := ((hF m).mdifferentiableAt (by simp)).mfderiv
      simp only [mfld_simps, fderivWithin_univ, writtenInExtChartAt] at h
      exact h
    have hev : (fun p => F (pr (psi (J p)))) =ᶠ[𝓝 p] H ∘ G g ∘ J := by
      have h3 : ∀ᶠ q in 𝓝 (J p), F (pr (psi q)) = H (G g q) := by
        rw [← hzp]
        refine ev_phi ?_
        have h4 : ∀ᶠ w in 𝓝 z, pr w ∈ (ee m).target :=
          pr_loc.continuous.continuousAt.eventually ((ee m).open_target.mem_nhds hmt)
        filter_upwards [h2, h4] with w w1 w2
        rw [psi_phi]
        have h5 : G g (phi w) = ch m (pr w) := by rw [G, psi_phi, ch_apply, w1]
        have h6 := (ch m).left_inv (x := pr w) (by rw [ch_source]; exact w2)
        simp only [H, Function.comp]
        rw [h5, h6]
      exact J.continuous.continuousAt.eventually h3
    obtain ⟨D, hD, hD'⟩ := G_deriv g z
    have hG := G_contDiffAt g z
    rw [hzp] at hD hG
    rw [hmm] at hH
    refine ⟨(hH.comp p (hG.comp p J.contDiff.contDiffAt)).congr_of_eventuallyEq hev, fun v => ?_⟩
    have hd1 : HasFDerivAt (H ∘ G g ∘ J) ((fderiv ℝ H (G g (J p))) ∘L (D ∘L J)) p :=
      ((hH.differentiableAt (by simp)).hasFDerivAt).comp p (hD.comp p J.hasFDerivAt)
    rw [(hd1.congr_of_eventuallyEq hev).fderiv]
    have h7 := hiso m (D (J v))
    rw [hHd, hmm] at h7
    simp only [ContinuousLinearMap.comp_apply]
    rw [h7]
    have h8 : ip (D (J v)) (D (J v)) = ((g • z).im / z.im) ^ 2 * ip (J v) (J v) := hD' _ _
    have h9 : ht (G g (J p)) = (g • z).im := by rw [← hzp, G, psi_phi, ht_phi]
    have h10 : z.im = p.2 := by rw [← ht_phi, hzp, ht_J]
    have h11 := (g • z).im_pos
    rw [h8, h9, ip_J, h10]
    field_simp
  exact ⟨fun p hp => (main p hp).1.contDiffWithinAt, fun p hp => (main p hp).2⟩

theorem main : ∃ f : ℝ × ℝ → E4, ContDiffOn ℝ ∞ f {p | 0 < p.2} ∧
    ∀ p : ℝ × ℝ, 0 < p.2 → ∀ v : ℝ × ℝ,
      ‖fderiv ℝ f p v‖ ^ 2 = (v.1 ^ 2 + v.2 ^ 2) / p.2 ^ 2 := by
  obtain ⟨F, hF, hiso⟩ :=
    OAI.ClosedSurfaceR4.FiniteOrderSmoothing.smooth_isometric_immersion (M := M) gM
  refine final F hF fun m v => ?_
  have h := hiso m v v
  rw [← gM_apply, ← h]
  exact (real_inner_self_eq_norm_sq _).symm

end HypR4

open HyperbolicImmersion
open scoped ContDiff

theorem solution :
    ∃ f : ℝ × ℝ → EuclideanSpace ℝ (Fin 4),
      ContDiffOn ℝ 2 f upperHalfPlane ∧
        ∀ p ∈ upperHalfPlane, ∀ v : ℝ × ℝ,
          ‖fderiv ℝ f p v‖ ^ 2 = (v.1 ^ 2 + v.2 ^ 2) / p.2 ^ 2 := by
  obtain ⟨f, h1, h2⟩ := HypR4.main
  exact ⟨f, by exact_mod_cast contDiffOn_infty.1 h1 2, fun p hp v => h2 p hp v⟩
