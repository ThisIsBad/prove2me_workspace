import Mathlib
import Definitions.Def_matrix_completion_bernoulli
import Definitions.Def_CandesTao_Shared_StrongIncoherence
import Definitions.Def_CandesTao_CompletionI_MomentMatrix
import Definitions.Def_matrix_completion_tangent
import Definitions.Def_matrix_completion_neumann
import Definitions.Def_CandesTao_CompletionI_AdmissiblePair

section Part0

set_option autoImplicit false
open MatrixCompletion
open scoped Classical BigOperators
theorem ctamp_weight_eq {n₁ n₂ : ℕ} (p : ℝ) (Ω : Finset (Fin n₁ × Fin n₂)) :
    bernoulliObservationWeight p Ω =
      ∏ y ∈ (Finset.univ : Finset (Fin n₁ × Fin n₂)), if y ∈ Ω then p else 1 - p := by
  unfold bernoulliObservationWeight
  rw [Finset.prod_ite]
  simp only [Finset.prod_const]
  congr 2
  · congr 1; ext y; simp
  · rw [Finset.filter_not, Finset.card_sdiff]
    simp [Finset.card_univ]

theorem ctamp_sum4_comm {n r : ℕ} (H : Fin n → Fin n → Fin r → Fin r → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, H i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, H i j k l := by
  calc (∑ i, ∑ j, ∑ k, ∑ l, H i j k l) = ∑ i, ∑ k, ∑ j, ∑ l, H i j k l :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = ∑ i, ∑ k, ∑ l, ∑ j, H i j k l :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => Finset.sum_comm))
    _ = ∑ k, ∑ i, ∑ l, ∑ j, H i j k l := Finset.sum_comm
    _ = ∑ k, ∑ l, ∑ i, ∑ j, H i j k l := Finset.sum_congr rfl (fun k _ => Finset.sum_comm)

theorem ctamp_mu_sq {n r : ℕ} {M : RealMatrix n n} (S : SVD M r) (μ : ℝ)
    (hA : A1 S μ) (hn : 0 < n) (hr : 0 < r) : 1 ≤ μ ^ 2 := by
  have hE : ∀ i j, signMatrix S i j = ∑ k, S.u k i * S.v k j := by
    intro i j
    simp [signMatrix, Matrix.sum_apply, Matrix.vecMulVec_apply]
  have hsum : (∑ i, ∑ j, (signMatrix S i j) ^ 2) = (r : ℝ) := by
    calc (∑ i, ∑ j, (signMatrix S i j) ^ 2)
        = ∑ i, ∑ j, ∑ k, ∑ l, (S.u k i * S.u l i) * (S.v k j * S.v l j) := by
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
          rw [hE, sq, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
          ring
      _ = ∑ k, ∑ l, ∑ i, ∑ j, (S.u k i * S.u l i) * (S.v k j * S.v l j) :=
          ctamp_sum4_comm _
      _ = ∑ k : Fin r, ∑ l : Fin r, (if k = l then (1 : ℝ) else 0) * (if k = l then 1 else 0) := by
          refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
          rw [← Finset.sum_mul_sum, S.u_orthonormal k l, S.v_orthonormal k l]
      _ = (r : ℝ) := by simp
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hbound : ∀ i j, (signMatrix S i j) ^ 2 ≤ μ ^ 2 * ((r : ℝ) / ((n : ℝ) * (n : ℝ))) := by
    intro i j
    have h1 := hA i j
    have h0 : 0 ≤ (r : ℝ) / ((n : ℝ) * (n : ℝ)) := by positivity
    have hs := Real.sq_sqrt h0
    have habs : |signMatrix S i j| ^ 2 ≤ (μ * Real.sqrt ((r : ℝ) / ((n : ℝ) * (n : ℝ)))) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs, mul_pow, hs] at habs
    exact habs
  have htot : (∑ i, ∑ j, (signMatrix S i j) ^ 2) ≤
      ∑ _i : Fin n, ∑ _j : Fin n, μ ^ 2 * ((r : ℝ) / ((n : ℝ) * (n : ℝ))) :=
    Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hbound i j))
  rw [hsum] at htot
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htot
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have : (n : ℝ) * ((n : ℝ) * (μ ^ 2 * ((r : ℝ) / ((n : ℝ) * (n : ℝ))))) = μ ^ 2 * r := by
    field_simp
  rw [this] at htot
  nlinarith

/-! ## G1: golfing recursion (sequential union bound via the 2-set coupling) -/
/-! ## from fc5b8bdf_g4.lean -/
/-! ## from fc5b8bdf_g2.lean -/
theorem g2_cf_apply {n1 n2 : ℕ} (Ω : Finset (Fin n1 × Fin n2)) (q : ℝ) (X : RealMatrix n1 n2)
    (i : Fin n1) (j : Fin n2) :
    centeredSamplingFluctuation Ω q X i j = q⁻¹ * ((if (i, j) ∈ Ω then X i j else 0) - q * X i j) :=
  rfl

/-! ## from fc5b8bdf_g5.lean -/
/-! ## Core: golfing => unique recovery, Bernoulli failure bound -/
/-! ## square-case projection algebra (copied from scratch/probe/38087c24_g26t.lean) -/
namespace FCRP
/-! ## Projection algebra (copied from scratch/decomp/429b6866 and 0363db4b) -/
noncomputable def projM {n r : ℕ} (u : Fin r → Fin n → ℝ) : RealMatrix n n :=
  fun i a => ∑ k, u k i * u k a

noncomputable def PU {n r : ℕ} {L0 : RealMatrix n n} (SV : SVD L0 r) : RealMatrix n n :=
  projM SV.u

noncomputable def PV {n r : ℕ} {L0 : RealMatrix n n} (SV : SVD L0 r) : RealMatrix n n :=
  projM SV.v

lemma tangent_eq {n r : ℕ} {L0 : RealMatrix n n} (SV : SVD L0 r) (X : RealMatrix n n) :
    tangentProjection SV X = PU SV * X + X * PV SV - PU SV * X * PV SV := by
  ext i j
  simp only [tangentProjection, leftSingularProjection, rightSingularProjection,
    twoSidedSingularProjection, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, PU, PV, projM]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.sum_mul]

/-! ## Norm facts -/
end FCRP
/-! ## self-adjointness (square case) and the TSC kernel fact, proved locally -/
/-! ## Square case: golf_core with every structural fact discharged; only probabilistic tails and
numerics remain as hypotheses. -/
/-! ## G5/G6 numerics (relay 3) -/
theorem fin_tp_r0 {n1 n2 : ℕ} {M : RealMatrix n1 n2} (S : SVD M 0) (X : RealMatrix n1 n2) :
    tangentProjection S X = 0 := by
  unfold tangentProjection
  ext i j
  simp [leftSingularProjection, rightSingularProjection, twoSidedSingularProjection]

theorem fin_sign_r0 {n1 n2 : ℕ} {M : RealMatrix n1 n2} (S : SVD M 0) : signMatrix S = 0 := by
  simp [signMatrix]

end Part0

section Part1

set_option autoImplicit false
open MatrixCompletion
open scoped BigOperators
namespace LOO
noncomputable section
variable {n : ℕ}
/-- Euclidean length -/
def e (x : Fin n → ℝ) : ℝ := ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖

abbrev sn (X : RealMatrix n n) : ℝ := MatrixCompletion.spectralNorm X

def rn (X : RealMatrix n n) (i : Fin n) : ℝ := e (X i)

section
open scoped Matrix.Norms.L2Operator
end
/-- Hadamard multiplier -/
def msk (q X : RealMatrix n n) : RealMatrix n n := fun i j => q i j * X i j

/-! Frobenius inner product -/
end
end LOO
end Part1

section Part2

set_option autoImplicit false
open MatrixCompletion
open scoped BigOperators
namespace LOO
noncomputable section
variable {n : ℕ} {ρ : ℝ}
/-- abstract data of the tangent space -/
structure Dat (n : ℕ) (ρ : ℝ) where
  P : RealMatrix n n
  R : RealMatrix n n
  E : RealMatrix n n
  hP : P * P = P
  hPt : P.transpose = P
  hR : R * R = R
  hRt : R.transpose = R
  hPE : P * E = E
  hER : E * R = E
  hPd : ∀ i, P i i ≤ ρ
  hRd : ∀ i, R i i ≤ ρ
  hEr : ∀ i, rn E i ≤ Real.sqrt ρ
  hEc : ∀ j, rn E.transpose j ≤ Real.sqrt ρ
  hEs : sn E ≤ 1
  h0 : 0 ≤ ρ
  h1 : ρ ≤ 1

/-- tangent projection -/
def Dat.T (d : Dat n ρ) (X : RealMatrix n n) : RealMatrix n n := d.P * X + X * d.R - d.P * X * d.R

/-! projection rows -/
/-! the size functional -/
/-! structure of tangent matrices -/
end
end LOO
end Part2

section Part4

set_option autoImplicit false
open MatrixCompletion
open scoped BigOperators Classical
namespace LOO
noncomputable section
variable {n : ℕ} {ρ : ℝ}
abbrev Obs (n : ℕ) := Finset (Fin n × Fin n)

abbrev wt (p : ℝ) (Ω : Obs n) : ℝ := bernoulliObservationWeight p Ω

/-- centered Bernoulli multiplier -/
def xi (p : ℝ) (Ω : Obs n) : RealMatrix n n := fun i j => (if (i, j) ∈ Ω then p⁻¹ else 0) - 1

lemma cf_eq (p : ℝ) (hp : p ≠ 0) (Ω : Obs n) (X : RealMatrix n n) :
    centeredSamplingFluctuation Ω p X = msk (xi p Ω) X := by
  ext i j
  rw [g2_cf_apply]; unfold msk xi
  split_ifs <;> field_simp <;> ring

/-! transposition -/
end
end LOO
end Part4

section Part5

set_option autoImplicit false
open CandesTao.CompletionI
open scoped Classical
namespace MB
noncomputable section
variable {j k : ℕ} {α : Type*}
lemma pos_injective : Function.Injective (PathIndex.pos (j := j) (k := k)) := by
  rintro ⟨i, u, l⟩ ⟨i', u', l'⟩ h
  simp only [PathIndex.pos] at h
  have hl := l.isLt; have hl' := l'.isLt
  have hk : 0 < k + 1 := Nat.succ_pos k
  have h1 : l.val = l'.val := by
    have := congrArg (· % (k+1)) h
    simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hl'] using this
  have h2 : i.val * 2 + u.val = i'.val * 2 + u'.val := by
    rw [h1] at h
    exact Nat.eq_of_mul_eq_mul_right hk (Nat.add_right_cancel h)
  have := u.isLt; have := u'.isLt
  ext <;> simp <;> omega

/-- the cyclic condition -/
def Cyc (s t : PathIndex j k → α) : Prop :=
  ∀ i : Fin j, s (i, 1, 0) = s (finRotate j i, 0, 0) ∧ t (i, 1, 0) = t (i, 0, 0)

def fr (s : PathIndex j k → α) : Finset (PathIndex j k) :=
  Finset.univ.filter (fun x => ∀ y : PathIndex j k, y.pos < x.pos → s y ≠ s x)

def nr (s t : PathIndex j k → α) : Finset (PathIndex j k) :=
  Finset.univ.filter (fun x => 0 < x.2.2.val ∧ s x.prev ≠ s x ∧ t x.prev ≠ t x)

def rc (s t : PathIndex j k → α) : Finset (PathIndex j k) :=
  (nr s t).filter (fun x => ∃ y : PathIndex j k, y.pos < x.pos ∧ (s y = s x ∨ t y = t x))

def vis (s t : PathIndex j k → α) : Finset (α × α) := Finset.univ.image (fun x => (s x, t x))

lemma mem_fr (s : PathIndex j k → α) (x : PathIndex j k) :
    x ∈ fr s ↔ ∀ y : PathIndex j k, y.pos < x.pos → s y ≠ s x := by simp [fr]

/-- the canonical predecessor -/
def pr (x : PathIndex j k) : PathIndex j k :=
  if x.2.2.val = 0 then
    (if x.2.1.val = 0 then (⟨x.1.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) x.1.isLt⟩, 1, 0)
      else (x.1, 0, 0))
  else x.prev

lemma pr_trichotomy (s t : PathIndex j k → α) (h : Cyc s t) (x : PathIndex j k)
    (hx : x ∉ rc s t)
    (hA : ¬ ((pr x).pos < x.pos ∧ s (pr x) = s x))
    (hB : ¬ ((pr x).pos < x.pos ∧ t (pr x) = t x)) :
    (∀ y : PathIndex j k, y.pos < x.pos → s y ≠ s x ∧ t y ≠ t x) ∧ (x ∉ nr s t → x.pos = 0) := by
  obtain ⟨i, u, l⟩ := x
  by_cases hl : l.val = 0
  · have hl0 : l = 0 := Fin.ext hl
    subst hl0
    by_cases hu : u.val = 0
    · have hu0 : u = 0 := Fin.ext hu
      subst hu0
      by_cases hi : i.val = 0
      · have hp0 : PathIndex.pos ((i, 0, 0) : PathIndex j k) = 0 := by simp [PathIndex.pos, hi]
        exact ⟨fun y hy => by omega, fun _ => hp0⟩
      · exfalso
        apply hA
        have hpr : pr ((i, 0, 0) : PathIndex j k)
            = (⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩, 1, 0) := by
          simp [pr]
        rw [hpr]
        refine ⟨?_, ?_⟩
        · simp only [PathIndex.pos]
          simp only [Fin.val_zero, Fin.val_one, add_zero]
          apply Nat.mul_lt_mul_of_pos_right _ (Nat.succ_pos k)
          omega
        · rw [(h _).1]
          congr 2
          obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by have := i.isLt; omega⟩
          rw [finRotate_of_lt (by have := i.isLt; omega)]
          apply Fin.ext; simp; omega
    · have hu0 : u = 1 := Fin.ext (by have := u.isLt; simp; omega)
      subst hu0
      exfalso
      apply hB
      have hpr : pr ((i, 1, 0) : PathIndex j k) = (i, 0, 0) := by simp [pr]
      rw [hpr]
      refine ⟨?_, ((h i).2).symm⟩
      simp only [PathIndex.pos, Fin.val_zero, Fin.val_one, add_zero]
      apply Nat.mul_lt_mul_of_pos_right _ (Nat.succ_pos k)
      omega
  · have hpr : pr ((i, u, l) : PathIndex j k) = PathIndex.prev (i, u, l) := by
      simp [pr, hl]
    rw [hpr] at hA hB
    have hpos : (PathIndex.prev ((i, u, l) : PathIndex j k)).pos
        < PathIndex.pos ((i, u, l) : PathIndex j k) := by
      simp only [PathIndex.pos, PathIndex.prev]; omega
    have hnr : ((i, u, l) : PathIndex j k) ∈ nr s t := by
      simp only [nr, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Nat.pos_of_ne_zero hl, fun h' => hA ⟨hpos, h'⟩, fun h' => hB ⟨hpos, h'⟩⟩
    refine ⟨fun y hy => ?_, fun h' => absurd hnr h'⟩
    by_contra hcon
    apply hx
    simp only [rc, Finset.mem_filter]
    refine ⟨hnr, y, hy, ?_⟩
    by_contra h2
    push Not at h2
    exact hcon h2

/-- the exponent bound -/
lemma exponent (s t : PathIndex j k → α) (h : Cyc s t) :
    (fr s).card + (fr t).card + (rc s t).card ≤ (nr s t).card + (vis s t).card + 1 := by
  have hQ'Q : rc s t ⊆ nr s t := Finset.filter_subset _ _
  have hΩ : (fr s ∪ fr t).card ≤ (vis s t).card := by
    apply Finset.card_le_card_of_injOn (fun x => (s x, t x))
    · intro x _
      exact Finset.mem_image_of_mem _ (Finset.mem_univ x)
    · intro x hx y hy hxy
      simp only [Prod.mk.injEq] at hxy
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, mem_fr] at hx hy
      rcases Nat.lt_trichotomy x.pos y.pos with h | h | h
      · rcases hy with hy | hy
        · exact absurd hxy.1 (hy x h)
        · exact absurd hxy.2 (hy x h)
      · exact pos_injective h
      · rcases hx with hx | hx
        · exact absurd hxy.1.symm (hx y h)
        · exact absurd hxy.2.symm (hx y h)
  have horig : ∀ x ∈ (fr s ∩ fr t) \ (nr s t \ rc s t), x.pos = 0 := by
    intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_inter, mem_fr] at hx
    obtain ⟨⟨hs, ht⟩, hnot⟩ := hx
    have hrc : x ∉ rc s t := by
      intro hh
      simp only [rc, Finset.mem_filter] at hh
      obtain ⟨-, y, hy, h1 | h1⟩ := hh
      · exact hs y hy h1
      · exact ht y hy h1
    exact (pr_trichotomy s t h x hrc (fun h' => hs _ h'.1 h'.2) (fun h' => ht _ h'.1 h'.2)).2
      (fun h' => hnot ⟨h', hrc⟩)
  have h1 : ((fr s ∩ fr t) \ (nr s t \ rc s t)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    exact pos_injective ((horig a ha).trans (horig b hb).symm)
  have h2 := Finset.card_le_card_sdiff_add_card (s := fr s ∩ fr t) (t := nr s t \ rc s t)
  have h3 := Finset.card_sdiff_add_card_eq_card hQ'Q
  have h4 := Finset.card_union_add_card_inter (fr s) (fr t)
  omega

/-! patterns -/
lemma exists_rep (s : PathIndex j k → α) (x : PathIndex j k) :
    ∃ y, s y = s x ∧ ∀ z, s z = s x → y.pos ≤ z.pos := by
  obtain ⟨y, hy, h⟩ := Finset.exists_min_image (Finset.univ.filter (fun y => s y = s x))
    PathIndex.pos ⟨x, by simp⟩
  refine ⟨y, by simpa using hy, fun z hz => h z (by simpa using hz)⟩

def rep (s : PathIndex j k → α) (x : PathIndex j k) : PathIndex j k := (exists_rep s x).choose

lemma rep_eq (s : PathIndex j k → α) (x : PathIndex j k) : s (rep s x) = s x :=
  (exists_rep s x).choose_spec.1

lemma rep_min (s : PathIndex j k → α) (x z : PathIndex j k) (h : s z = s x) :
    (rep s x).pos ≤ z.pos := (exists_rep s x).choose_spec.2 z h

lemma rep_iff (s : PathIndex j k → α) (x y : PathIndex j k) : rep s x = rep s y ↔ s x = s y := by
  constructor
  · intro h; rw [← rep_eq s x, h, rep_eq s y]
  · intro h
    apply pos_injective
    apply le_antisymm
    · exact rep_min s x _ ((rep_eq s y).trans h.symm)
    · exact rep_min s y _ ((rep_eq s x).trans h)

lemma rep_mem_fr (s : PathIndex j k → α) (x : PathIndex j k) : rep s x ∈ fr s := by
  rw [mem_fr]
  intro y hy h
  exact absurd (rep_min s x y (h.trans (rep_eq s x))) (not_le.2 hy)

lemma rep_fr (s : PathIndex j k → α) (x : PathIndex j k) (h : x ∈ fr s) : rep s x = x := by
  rw [mem_fr] at h
  by_contra hne
  have h1 := rep_min s x x rfl
  rcases h1.lt_or_eq with h2 | h2
  · exact h _ h2 (rep_eq s x)
  · exact hne (pos_injective h2)

lemma fr_rep (s : PathIndex j k → α) : fr (rep s) = fr s := by
  ext x; simp only [mem_fr, ne_eq, rep_iff]

lemma nr_rep (s t : PathIndex j k → α) : nr (rep s) (rep t) = nr s t := by
  ext x; simp only [nr, Finset.mem_filter, ne_eq, rep_iff]

lemma rc_rep (s t : PathIndex j k → α) : rc (rep s) (rep t) = rc s t := by
  ext x; simp only [rc, nr_rep, Finset.mem_filter, rep_iff]

lemma cyc_rep (s t : PathIndex j k → α) (h : Cyc s t) : Cyc (rep s) (rep t) := by
  intro i; simp only [rep_iff]; exact h i

lemma card_vis_rep (s t : PathIndex j k → α) : (vis (rep s) (rep t)).card = (vis s t).card := by
  have : vis s t = (vis (rep s) (rep t)).image (fun p => (s p.1, t p.2)) := by
    ext p
    simp only [vis, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, ⟨x, rfl⟩, by simp only [rep_eq]⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, by simp only [rep_eq]⟩
  rw [this, Finset.card_image_of_injOn]
  intro a ha b hb hab
  simp only [vis, Finset.coe_image, Set.mem_image, Finset.coe_univ, Set.mem_univ, true_and] at ha hb
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  simp only [rep_eq, Prod.mk.injEq] at hab
  simp only [Prod.mk.injEq, rep_iff]
  exact hab

/-- number of maps with a given pattern -/
lemma card_fiber [Fintype α] (σ : PathIndex j k → PathIndex j k) :
    (Finset.univ.filter (fun s : PathIndex j k → α => rep s = σ)).card
      ≤ Fintype.card α ^ (fr σ).card := by
  have h : Fintype.card (fr σ → α) = Fintype.card α ^ (fr σ).card := by simp
  rw [← h, ← Finset.card_univ]
  apply Finset.card_le_card_of_injOn (fun s => fun x : fr σ => s x)
  · intro _ _; exact Finset.mem_coe.2 (Finset.mem_univ _)
  · intro s hs s' hs' hh
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hs hs'
    funext x
    have h1 : σ x ∈ fr σ := by
      have := rep_mem_fr s x
      rw [hs, ← fr_rep s, hs] at this; exact this
    have h2 := congrFun hh ⟨σ x, h1⟩
    simp only at h2
    calc s x = s (rep s x) := (rep_eq s x).symm
      _ = s' (rep s' x) := by rw [hs, hs']; exact h2
      _ = s' x := rep_eq s' x

def Pat (j k : ℕ) (st : (PathIndex j k → PathIndex j k) × (PathIndex j k → PathIndex j k)) : Prop :=
  Cyc st.1 st.2 ∧ (∀ x ∈ fr st.1, st.1 x = x) ∧ (∀ x ∈ fr st.2, st.2 x = x)

lemma pat_rep (s t : PathIndex j k → α) (h : Cyc s t) : Pat j k (rep s, rep t) :=
  ⟨cyc_rep s t h, fun x hx => rep_fr s x (by rw [← fr_rep]; exact hx),
    fun x hx => rep_fr t x (by rw [← fr_rep]; exact hx)⟩

def enumT (q : ℕ) (T : Finset (PathIndex j k)) (hT : T.card = q) : Fin q ≃ T :=
  (T.equivFinOfCardEq hT).symm

abbrev Code (j k q : ℕ) :=
  Finset (PathIndex j k) × (PathIndex j k → Bool × Bool) × (PathIndex j k → PathIndex j k) ×
    (Fin q → PathIndex j k)

lemma count_le (j k q : ℕ) :
    Nat.card {st : (PathIndex j k → PathIndex j k) × (PathIndex j k → PathIndex j k) //
      Pat j k st ∧ (rc st.1 st.2).card = q} ≤ Nat.card (Code j k q) := by
  let F : {st : (PathIndex j k → PathIndex j k) × (PathIndex j k → PathIndex j k) //
      Pat j k st ∧ (rc st.1 st.2).card = q} → Code j k q := fun st =>
    (rc st.1.1 st.1.2,
     fun x => (decide ((pr x).pos < x.pos ∧ st.1.1 (pr x) = st.1.1 x),
               decide ((pr x).pos < x.pos ∧ st.1.2 (pr x) = st.1.2 x)),
     fun x => if ((pr x).pos < x.pos ∧ st.1.1 (pr x) = st.1.1 x) then st.1.2 x
        else st.1.1 x,
     fun a => st.1.2 (enumT q _ st.2.2 a))
  apply Nat.card_le_card_of_injective F
  rintro ⟨⟨s, t⟩, ⟨⟨hadm, hs1, ht1⟩, hq⟩⟩ ⟨⟨s', t'⟩, ⟨⟨hadm', hs1', ht1'⟩, hq'⟩⟩ hF
  have hT := congrArg (fun c => c.1) hF
  have hAB := congrArg (fun c => c.2.1) hF
  have ha := congrArg (fun c => c.2.2.1) hF
  have hb := congrArg (fun c => c.2.2.2) hF
  clear hF
  simp only [F] at hT hAB ha hb
  simp only at hs1 ht1 hs1' ht1' hadm hadm'
  have hA : ∀ x, ((pr x).pos < x.pos ∧ s (pr x) = s x) ↔
      ((pr x).pos < x.pos ∧ s' (pr x) = s' x) := by
    intro x; have := congrArg Prod.fst (congrFun hAB x); exact decide_eq_decide.1 this
  have hB : ∀ x, ((pr x).pos < x.pos ∧ t (pr x) = t x) ↔
      ((pr x).pos < x.pos ∧ t' (pr x) = t' x) := by
    intro x; have := congrArg Prod.snd (congrFun hAB x); exact decide_eq_decide.1 this
  have hbT : ∀ x ∈ rc s t, t x = t' x := by
    intro x hx
    have key : ∀ (T T' : Finset (PathIndex j k)) (h : T.card = q) (h' : T'.card = q),
        T = T' → ∀ a, ((enumT q T h a : T) : PathIndex j k) = enumT q T' h' a := by
      intro T T' h h' e; subst e; intro a; rfl
    have h1 := congrFun hb ((enumT q _ hq).symm ⟨x, hx⟩)
    simp only at h1
    rw [← key _ _ hq hq' hT] at h1
    simpa using h1
  have main : ∀ n, ∀ x : PathIndex j k, x.pos = n → s x = s' x ∧ t x = t' x := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro x hx
    have ih' : ∀ y : PathIndex j k, y.pos < x.pos → s y = s' y ∧ t y = t' y :=
      fun y hy => ih y.pos (hx ▸ hy) y rfl
    have hax := congrFun ha x
    by_cases h1 : ((pr x).pos < x.pos ∧ s (pr x) = s x)
    · have h1' := (hA x).1 h1
      rw [if_pos h1, if_pos h1'] at hax
      refine ⟨?_, hax⟩
      rw [← h1.2, ← h1'.2, (ih' _ h1.1).1]
    · have h1' := fun h => h1 ((hA x).2 h)
      rw [if_neg h1, if_neg h1'] at hax
      by_cases h2 : ((pr x).pos < x.pos ∧ t (pr x) = t x)
      · have h2' := (hB x).1 h2
        refine ⟨hax, ?_⟩
        rw [← h2.2, ← h2'.2, (ih' _ h2.1).2]
      · have h2' := fun h => h2 ((hB x).2 h)
        refine ⟨hax, ?_⟩
        by_cases hxT : x ∈ rc s t
        · exact hbT x hxT
        · have hn := (pr_trichotomy _ _ hadm x hxT h1 h2).1
          have hn' := (pr_trichotomy _ _ hadm' x (hT ▸ hxT) h1' h2').1
          rw [ht1 x ((mem_fr _ _).2 (fun y hy => (hn y hy).2)),
            ht1' x ((mem_fr _ _).2 (fun y hy => (hn' y hy).2))]
  apply Subtype.ext
  apply Prod.ext
  · funext x; exact (main _ x rfl).1
  · funext x; exact (main _ x rfl).2

lemma card_path : Fintype.card (PathIndex j k) = 2 * (j * (k+1)) := by
  simp [PathIndex]; ring

lemma card_code (j k q : ℕ) :
    Nat.card (Code j k q) = 8 ^ (2 * (j * (k+1))) * (2 * (j * (k+1))) ^ (2 * (j * (k+1)) + q) := by
  rw [Nat.card_eq_fintype_card]
  simp only [Code, Fintype.card_prod, Fintype.card_finset, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool]
  have hP : Fintype.card (Fin j) = j := by simp
  have : j * (2 * (k+1)) = 2 * (j * (k+1)) := by ring
  rw [this, pow_add, show (8:ℕ) = 2 * (2 * 2) by norm_num, mul_pow 2 (2*2)]
  ring

/-- weighted count of the patterns -/
lemma pat_sum (j k n : ℕ) (hn : 2 * (2 * (j * (k+1))) ≤ n) (hn0 : 0 < n) :
    ∑ st ∈ Finset.univ.filter (Pat j k), ((n:ℝ)⁻¹) ^ (rc st.1 st.2).card
      ≤ 2 * (8 * (2 * ((j:ℝ) * (k+1)))) ^ (2 * (j * (k+1))) := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 2 * (j * (k+1)) := ⟨_, rfl⟩
  have hNR : 2 * ((j:ℝ) * (k+1)) = N := by rw [hN]; push_cast; ring
  have hnR : (0:ℝ) < n := by exact_mod_cast hn0
  rw [hNR, ← hN]
  rw [← hN] at hn
  have hrange : ∀ st ∈ Finset.univ.filter (Pat j k), (rc st.1 st.2).card ∈ Finset.range (N+1) := by
    intro st _
    rw [Finset.mem_range, Nat.lt_succ_iff, hN, ← card_path (j := j) (k := k)]
    exact Finset.card_le_univ _
  rw [← Finset.sum_fiberwise_of_maps_to hrange]
  have h1 : ∀ q ∈ Finset.range (N+1), (∑ st ∈ (Finset.univ.filter (Pat j k)).filter
      (fun st => (rc st.1 st.2).card = q), ((n:ℝ)⁻¹) ^ (rc st.1 st.2).card)
      ≤ (8 * (N:ℝ)) ^ N * (1/2) ^ q := by
    intro q _
    have h2 : (∑ st ∈ (Finset.univ.filter (Pat j k)).filter
      (fun st => (rc st.1 st.2).card = q), ((n:ℝ)⁻¹) ^ (rc st.1 st.2).card)
      = (((Finset.univ.filter (Pat j k)).filter
      (fun st => (rc st.1 st.2).card = q)).card : ℝ) * ((n:ℝ)⁻¹) ^ q := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl (fun st hst => ?_)
      rw [(Finset.mem_filter.1 hst).2]
    have h3 : ((Finset.univ.filter (Pat j k)).filter
      (fun st => (rc st.1 st.2).card = q)).card ≤ 8 ^ N * N ^ (N + q) := by
      rw [hN, ← card_code, Finset.filter_filter]
      refine le_trans (le_of_eq ?_) (count_le j k q)
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [h2]
    have h4 : (((Finset.univ.filter (Pat j k)).filter
      (fun st => (rc st.1 st.2).card = q)).card : ℝ) ≤ 8 ^ N * (N:ℝ) ^ (N + q) := by
      exact_mod_cast h3
    calc _ ≤ 8 ^ N * (N:ℝ) ^ (N + q) * ((n:ℝ)⁻¹) ^ q :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = (8 * (N:ℝ)) ^ N * ((N:ℝ) * (n:ℝ)⁻¹) ^ q := by rw [pow_add, mul_pow, mul_pow]; ring
      _ ≤ _ := by
        have h5 : (N:ℝ) * (n:ℝ)⁻¹ ≤ 1/2 := by
          rw [← div_eq_mul_inv, div_le_iff₀ hnR]
          have : (2:ℝ) * N ≤ n := by exact_mod_cast hn
          linarith
        gcongr
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  have h6 : ∑ q ∈ Finset.range (N+1), ((1:ℝ)/2) ^ q ≤ 2 := by
    have := geom_sum_eq (by norm_num : ((1:ℝ)/2) ≠ 1) (N+1)
    rw [this]
    have : (0:ℝ) < (1/2)^(N+1) := by positivity
    rw [div_le_iff_of_neg (by norm_num)]
    linarith
  calc _ ≤ (8 * (N:ℝ)) ^ N * 2 := mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = _ := by ring

/-- transfer of a sum over maps to a sum over patterns -/
lemma sum_maps [Fintype α] (f : Finset (PathIndex j k) → Finset (PathIndex j k) → ℕ → ℝ)
    (hf : ∀ a b c, 0 ≤ f a b c) :
    ∑ st ∈ (Finset.univ : Finset ((PathIndex j k → α) × (PathIndex j k → α))).filter
        (fun st => Cyc st.1 st.2), f (nr st.1 st.2) (rc st.1 st.2) (vis st.1 st.2).card
      ≤ ∑ st ∈ Finset.univ.filter (Pat j k), (Fintype.card α : ℝ) ^
          ((fr st.1).card + (fr st.2).card) * f (nr st.1 st.2) (rc st.1 st.2) (vis st.1 st.2).card := by
  have hmap : ∀ st ∈ (Finset.univ : Finset ((PathIndex j k → α) × (PathIndex j k → α))).filter
        (fun st => Cyc st.1 st.2), (rep st.1, rep st.2) ∈ Finset.univ.filter (Pat j k) := by
    intro st hst
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hst ⊢
    exact pat_rep _ _ hst
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_le_sum (fun στ _ => ?_)
  obtain ⟨σ, τ⟩ := στ
  have h1 : ∀ st ∈ ((Finset.univ : Finset ((PathIndex j k → α) × (PathIndex j k → α))).filter
        (fun st => Cyc st.1 st.2)).filter (fun st => (rep st.1, rep st.2) = (σ, τ)),
      f (nr st.1 st.2) (rc st.1 st.2) (vis st.1 st.2).card = f (nr σ τ) (rc σ τ) (vis σ τ).card := by
    intro st hst
    have h := (Finset.mem_filter.1 hst).2
    simp only [Prod.mk.injEq] at h
    rw [← h.1, ← h.2, nr_rep, rc_rep, card_vis_rep]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hf _ _ _)
  have h2 : (((Finset.univ : Finset ((PathIndex j k → α) × (PathIndex j k → α))).filter
        (fun st => Cyc st.1 st.2)).filter (fun st => (rep st.1, rep st.2) = (σ, τ))).card
      ≤ ((Finset.univ.filter (fun s : PathIndex j k → α => rep s = σ)) ×ˢ
        (Finset.univ.filter (fun s : PathIndex j k → α => rep s = τ))).card := by
    apply Finset.card_le_card
    intro st hst
    have h := (Finset.mem_filter.1 hst).2
    simp only [Prod.mk.injEq] at h
    simp [h.1, h.2]
  rw [Finset.card_product] at h2
  have h3 := h2.trans (Nat.mul_le_mul (card_fiber (α := α) σ) (card_fiber (α := α) τ))
  rw [← pow_add] at h3
  exact_mod_cast h3

end
end MB
end Part5

section Part6

set_option autoImplicit false
open MatrixCompletion CandesTao.CompletionI
open scoped Classical BigOperators
namespace MB
noncomputable section
/-! ## path expansion of an iteration -/
section It
variable {W : Type*} [Fintype W]
def It (ξ : W → ℝ) (c : W → W → ℝ) (E : W → ℝ) : ℕ → W → ℝ
  | 0 => fun w => ξ w * E w
  | (k+1) => fun w => ξ w * ∑ w', c w w' * It ξ c E k w'

/-- weight of a path -/
def cw (c : W → W → ℝ) (E : W → ℝ) (k : ℕ) (f : Fin (k+1) → W) : ℝ :=
  (∏ l : Fin k, c (f l.castSucc) (f l.succ)) * E (f (Fin.last k))

lemma sum_cons (k : ℕ) (F : (Fin (k+1+1) → W) → ℝ) :
    ∑ f, F f = ∑ w, ∑ g : Fin (k+1) → W, F (Fin.cons w g) := by
  rw [← Fintype.sum_prod_type']
  symm
  exact Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k+1+1) => W)) _ _ (fun x => rfl)

lemma It_expand (ξ : W → ℝ) (c : W → W → ℝ) (E : W → ℝ) (k : ℕ) (w : W) :
    It ξ c E k w = ∑ f : Fin (k+1) → W,
      if f 0 = w then (∏ l, ξ (f l)) * cw c E k f else 0 := by
  induction k generalizing w with
  | zero =>
    rw [Finset.sum_eq_single (fun _ => w)]
    · simp [It, cw]
    · intro f _ hf
      rw [if_neg]
      intro h; apply hf; funext i; rw [(Fin.ext (by have := i.isLt; simp only [Fin.val_zero]; omega) : i = 0), h]
    · simp
  | succ k ih =>
    rw [sum_cons, Finset.sum_eq_single w]
    · simp only [It, ih, Fin.cons_zero, if_true]
      rw [Finset.mul_sum]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun g _ => ?_)
      rw [Finset.sum_eq_single (g 0)]
      · rw [if_pos rfl, Fin.prod_univ_succ (n := k+1)]
        have h1 : ∀ i : Fin k, (Fin.cons w g : Fin (k+1+1) → W) i.succ.castSucc = g i.castSucc := by
          intro i; rw [← Fin.succ_castSucc, Fin.cons_succ]
        have h2 : (Fin.cons w g : Fin (k+1+1) → W) (Fin.last (k+1)) = g (Fin.last k) := by
          rw [← Fin.succ_last, Fin.cons_succ]
        have h3 : ∏ l : Fin (k+1), c ((Fin.cons w g : Fin (k+1+1) → W) l.castSucc)
            ((Fin.cons w g : Fin (k+1+1) → W) l.succ)
            = c w (g 0) * ∏ l : Fin k, c (g l.castSucc) (g l.succ) := by
          rw [Fin.prod_univ_succ (n := k)]
          simp only [h1, Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ]
        unfold cw
        rw [h3, h2]
        simp only [Fin.cons_zero, Fin.cons_succ]
        ring
      · intro b _ hb; rw [if_neg (Ne.symm hb)]; ring
      · simp
    · intro b _ hb
      refine Finset.sum_eq_zero (fun g _ => ?_)
      rw [Fin.cons_zero, if_neg hb]
    · simp

end It
/-! ## trace expansion -/
section Tr
variable {n : ℕ}
lemma pow_path (G : RealMatrix n n) (m : ℕ) (x y : Fin n) :
    (G ^ m) x y = ∑ f : Fin (m+1) → Fin n,
      if f 0 = x ∧ f (Fin.last m) = y then ∏ i : Fin m, G (f i.castSucc) (f i.succ) else 0 := by
  induction m generalizing x with
  | zero =>
    rw [pow_zero, Finset.sum_eq_single (fun _ => x)]
    · by_cases h : x = y <;> simp [h, Matrix.one_apply]
    · intro f _ hf
      rw [if_neg]
      rintro ⟨h, -⟩; apply hf; funext i; rw [(Fin.ext (by have := i.isLt; simp only [Fin.val_zero]; omega) : i = 0), h]
    · simp
  | succ m ih =>
    rw [sum_cons, Finset.sum_eq_single x]
    · rw [pow_succ', Matrix.mul_apply]
      simp only [ih, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun g _ => ?_)
      rw [Finset.sum_eq_single (g 0)]
      · have h2 : (Fin.cons x g : Fin (m+1+1) → Fin n) (Fin.last (m+1)) = g (Fin.last m) := by
          rw [← Fin.succ_last, Fin.cons_succ]
        have h1 : ∀ i : Fin m, (Fin.cons x g : Fin (m+1+1) → Fin n) i.succ.castSucc
            = g i.castSucc := by
          intro i; rw [← Fin.succ_castSucc, Fin.cons_succ]
        rw [Fin.prod_univ_succ (n := m)]
        simp only [h1, h2, Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, true_and]
        split_ifs <;> simp
      · intro b _ hb
        rw [if_neg (fun h => hb h.1.symm), mul_zero]
      · simp
    · intro b _ hb
      refine Finset.sum_eq_zero (fun g _ => ?_)
      rw [Fin.cons_zero, if_neg (fun h => hb h.1)]
    · simp

lemma trace_pow (G : RealMatrix n n) (j : ℕ) (hj : 1 ≤ j) :
    Matrix.trace (G ^ j) = ∑ f : Fin j → Fin n, ∏ i, G (f i) (f (finRotate j i)) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  have h1 : Matrix.trace (G ^ (m+1)) = ∑ x, ∑ y, (G ^ m) x y * G y x := by
    rw [pow_succ]; unfold Matrix.trace
    exact Finset.sum_congr rfl (fun x _ => by rw [Matrix.diag_apply, Matrix.mul_apply])
  rw [h1]
  simp only [pow_path, Finset.sum_mul]
  calc _ = ∑ x, ∑ f : Fin (m+1) → Fin n, ∑ y, (if f 0 = x ∧ f (Fin.last m) = y then
          ∏ i : Fin m, G (f i.castSucc) (f i.succ) else 0) * G y x :=
        Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
    _ = ∑ f : Fin (m+1) → Fin n, ∑ x, ∑ y, (if f 0 = x ∧ f (Fin.last m) = y then
          ∏ i : Fin m, G (f i.castSucc) (f i.succ) else 0) * G y x := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl (fun f _ => ?_)
      rw [Finset.sum_eq_single (f 0), Finset.sum_eq_single (f (Fin.last m))]
      · rw [if_pos ⟨rfl, rfl⟩, Fin.prod_univ_castSucc]
        congr 1
        · refine Finset.prod_congr rfl (fun i _ => ?_)
          congr 2
          rw [finRotate_of_lt (by simp)]
          rfl
        · rw [finRotate_last]
      · intro b _ hb; rw [if_neg (fun h => hb h.2.symm), zero_mul]
      · simp
      · intro b _ hb
        exact Finset.sum_eq_zero (fun y _ => by rw [if_neg (fun h => hb h.1.symm), zero_mul])
      · simp

/-- endpoints of the legs -/
def ep {j : ℕ} (a b : Fin j → Fin n) (p : Fin j × Fin 2) : Fin n × Fin n :=
  (a p.1, if p.2 = 0 then b p.1 else b (finRotate j p.1))

lemma trace_gram (A : RealMatrix n n) (j : ℕ) (hj : 1 ≤ j) :
    Matrix.trace ((A.transpose * A) ^ j) = ∑ b : Fin j → Fin n, ∑ a : Fin j → Fin n,
      ∏ p : Fin j × Fin 2, A (ep a b p).1 (ep a b p).2 := by
  rw [trace_pow _ _ hj]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [Fin.prod_univ_two]
  simp [ep]

end Tr
/-! ## expectation of products -/
section Ex
variable {n : ℕ}
open LOO
lemma prod_exp (p : ℝ) (g : Fin n × Fin n → Bool → ℝ) :
    ∑ Ω : Obs n, wt p Ω * ∏ w, g w (decide (w ∈ Ω)) = ∏ w, (p * g w true + (1 - p) * g w false) := by
  rw [Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl (fun Ω _ => ?_)
  unfold wt
  rw [ctamp_weight_eq, ← Finset.prod_mul_distrib,
    ← Finset.prod_sdiff (Finset.subset_univ Ω), mul_comm]
  congr 1
  · refine Finset.prod_congr rfl (fun w hw => ?_)
    simp [hw]
  · refine Finset.prod_congr rfl (fun w hw => ?_)
    have : w ∉ Ω := (Finset.mem_sdiff.1 hw).2
    simp [this]

lemma single_moment (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (s : ℕ) (hs : 2 ≤ s) :
    |p * (p⁻¹ - 1) ^ s + (1 - p) * (-1) ^ s| ≤ (p⁻¹) ^ (s - 1) := by
  obtain ⟨u, rfl⟩ : ∃ u, s = u + 2 := ⟨s - 2, by omega⟩
  have h1 : 0 ≤ 1 - p := by linarith
  have hpi : 1 ≤ p⁻¹ := (one_le_inv₀ hp).2 hp1
  have hq : 0 ≤ p⁻¹ - 1 := by linarith
  have e : u + 2 - 1 = u + 1 := by omega
  rw [e]
  have a1 : |p * (p⁻¹ - 1) ^ (u+2) + (1 - p) * (-1) ^ (u+2)|
      ≤ p * (p⁻¹ - 1) ^ (u+2) + (1 - p) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_of_pos hp,
      abs_of_nonneg hq, abs_of_nonneg h1]
  refine a1.trans ?_
  have a2 : p * (p⁻¹ - 1) ^ (u+2) = (1 - p) * (p⁻¹ - 1) ^ (u+1) := by
    have : p * (p⁻¹ - 1) = 1 - p := by field_simp
    calc _ = (p * (p⁻¹ - 1)) * (p⁻¹ - 1) ^ (u+1) := by ring
      _ = _ := by rw [this]
  have a3 : (p⁻¹ - 1) ^ (u+1) + 1 ≤ (p⁻¹) ^ (u+1) := by
    have h := pow_add_pow_le hq zero_le_one (Nat.succ_ne_zero u)
    simpa using h
  rw [a2]
  have a4 : (1 - p) * (p⁻¹ - 1) ^ (u+1) + (1 - p) = (1-p) * ((p⁻¹ - 1) ^ (u+1) + 1) := by ring
  rw [a4]
  calc _ ≤ 1 * (p⁻¹) ^ (u+1) := mul_le_mul (by linarith) a3 (by positivity) (by norm_num)
    _ = _ := one_mul _

lemma exp_paths {I : Type*} [Fintype I] (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1)
    (ω : I → Fin n × Fin n) :
    |∑ Ω : Obs n, wt p Ω * ∏ x, xi p Ω (ω x).1 (ω x).2|
      ≤ if 2 * (Finset.univ.image ω).card ≤ Fintype.card I then
          (p⁻¹) ^ (Fintype.card I - (Finset.univ.image ω).card) else 0 := by
  let m : Fin n × Fin n → ℕ := fun w => (Finset.univ.filter (fun x => ω x = w)).card
  let h : Bool → ℝ := fun b => (if b then p⁻¹ else 0) - 1
  have h1 : ∀ Ω : Obs n, ∏ x, xi p Ω (ω x).1 (ω x).2 = ∏ w, (h (decide (w ∈ Ω))) ^ m w := by
    intro Ω
    rw [← Finset.prod_fiberwise_of_maps_to (g := ω) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.prod_congr rfl (fun w _ => ?_)
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl (fun x hx => ?_)
    have : ω x = w := (Finset.mem_filter.1 hx).2
    rw [this]; simp [xi, h]
  simp only [h1]
  rw [prod_exp p (fun w b => h b ^ m w), Finset.abs_prod]
  have hm0 : ∀ w, m w = 0 ↔ w ∉ Finset.univ.image ω := by
    intro w
    simp [m, Finset.filter_eq_empty_iff]
  have hsum : ∑ w ∈ Finset.univ.image ω, m w = Fintype.card I := by
    rw [← Finset.card_univ]
    exact (Finset.card_eq_sum_card_image ω Finset.univ).symm
  have hfac0 : ∀ w, m w = 0 → |p * h true ^ m w + (1 - p) * h false ^ m w| = 1 := by
    intro w hw; rw [hw]; simp
  by_cases hall : ∀ w ∈ Finset.univ.image ω, 2 ≤ m w
  · have hv : 2 * (Finset.univ.image ω).card ≤ Fintype.card I := by
      rw [← hsum, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum hall
    rw [if_pos hv]
    have h2 : ∏ w, |p * h true ^ m w + (1 - p) * h false ^ m w|
        = ∏ w ∈ Finset.univ.image ω, |p * h true ^ m w + (1 - p) * h false ^ m w| := by
      symm
      exact Finset.prod_subset (Finset.subset_univ _) (fun w _ hw => hfac0 w ((hm0 w).2 hw))
    rw [h2]
    have h3 : ∏ w ∈ Finset.univ.image ω, |p * h true ^ m w + (1 - p) * h false ^ m w|
        ≤ ∏ w ∈ Finset.univ.image ω, (p⁻¹) ^ (m w - 1) := by
      refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun w hw => ?_)
      have := single_moment p hp hp1 (m w) (hall w hw)
      simpa [h] using this
    refine h3.trans (le_of_eq ?_)
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    have h4 : ∑ w ∈ Finset.univ.image ω, (m w - 1) + (Finset.univ.image ω).card
        = Fintype.card I := by
      rw [← hsum, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun w hw => ?_)
      have := hall w hw; omega
    omega
  · push Not at hall
    obtain ⟨w, hw, hw2⟩ := hall
    have hw1 : m w = 1 := by
      have : m w ≠ 0 := fun h0 => (hm0 w).1 h0 hw
      omega
    have h0 : ∏ w, |p * h true ^ m w + (1 - p) * h false ^ m w| = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ w)
      rw [hw1]
      have : p * h true ^ 1 + (1 - p) * h false ^ 1 = 0 := by
        simp only [h, pow_one, if_true, Bool.false_eq_true, if_false]; field_simp; ring
      rw [this, abs_zero]
    rw [h0]
    split_ifs <;> positivity

end Ex
end
end MB
end Part6

section Part7

set_option autoImplicit false
open MatrixCompletion CandesTao.CompletionI
open scoped Classical BigOperators
namespace MB
noncomputable section
open LOO
variable {n r : ℕ} {M : RealMatrix n n}
/-- kernel of the centered tangent projection -/
def ker (S : SVD M r) (w w' : Fin n × Fin n) : ℝ :=
  FCRP.PU S w.1 w'.1 * (if w.2 = w'.2 then 1 else 0)
    + (if w.1 = w'.1 then 1 else 0) * FCRP.PV S w'.2 w.2
    - FCRP.PU S w.1 w'.1 * FCRP.PV S w'.2 w.2
    - rhoPrime n r * ((if w.1 = w'.1 then 1 else 0) * (if w.2 = w'.2 then 1 else 0))

lemma QT_entry (S : SVD M r) (X : RealMatrix n n) (w : Fin n × Fin n) :
    centeredTangentProjection S X w.1 w.2 = ∑ w', ker S w w' * X w'.1 w'.2 := by
  obtain ⟨a, b⟩ := w
  unfold centeredTangentProjection
  rw [FCRP.tangent_eq, Fintype.sum_prod_type]
  simp only [ker, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  congr 1
  · congr 1
    · congr 1
      · rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl (fun a' _ => ?_)
        rw [Finset.sum_eq_single b]
        · simp
        · intro b' _ hb; simp [Ne.symm hb]
        · simp
      · rw [Matrix.mul_apply]
        symm
        rw [Finset.sum_eq_single a]
        · refine Finset.sum_congr rfl (fun b' _ => ?_)
          rw [if_pos rfl]; ring
        · intro a' _ ha
          refine Finset.sum_eq_zero (fun b' _ => ?_)
          rw [if_neg (Ne.symm ha)]; ring
        · simp
    · rw [Matrix.mul_apply]
      simp only [Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun a' _ => Finset.sum_congr rfl (fun b' _ => by ring))
  · rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
    · simp
    · intro b' _ hb; simp [Ne.symm hb]
    · simp
    · intro a' _ ha; simp [Ne.symm ha]
    · simp

lemma moment_entry (S : SVD M r) (Ω : Obs n) (p : ℝ) (hp : p ≠ 0) (k : ℕ) (w : Fin n × Fin n) :
    momentMatrix S Ω p k w.1 w.2 = It (fun w => xi p Ω w.1 w.2) (ker S)
      (fun w => signMatrix S w.1 w.2) k w := by
  induction k generalizing w with
  | zero =>
    show centeredSamplingFluctuation Ω p (signMatrix S) w.1 w.2 = _
    rw [cf_eq p hp]; rfl
  | succ k ih =>
    unfold momentMatrix
    rw [Function.iterate_succ_apply']
    show centeredSamplingFluctuation Ω p
      (centeredTangentProjection S (momentMatrix S Ω p k)) w.1 w.2 = _
    rw [cf_eq p hp]
    show xi p Ω w.1 w.2 * centeredTangentProjection S (momentMatrix S Ω p k) w.1 w.2 = _
    rw [QT_entry]
    show _ = xi p Ω w.1 w.2 * _
    congr 1
    exact Finset.sum_congr rfl (fun w' _ => by rw [ih])

/-- kernel bounds -/
lemma ker_bound (S : SVD M r) (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (hrn : (r:ℝ) / n ≤ 1)
    (hU : ∀ a a', |FCRP.PU S a a' - (if a = a' then (r:ℝ)/n else 0)| ≤ ε)
    (hV : ∀ a a', |FCRP.PV S a a' - (if a = a' then (r:ℝ)/n else 0)| ≤ ε)
    (w w' : Fin n × Fin n) :
    |ker S w w'| ≤ 3 * ε * (if w'.1 ≠ w.1 ∧ w'.2 ≠ w.2 then ε else 1) := by
  obtain ⟨a, b⟩ := w
  obtain ⟨a', b'⟩ := w'
  have hu := hU a a'
  have hv := hV b' b
  have hr0 : 0 ≤ (r:ℝ)/n := by positivity
  set u := FCRP.PU S a a' - (if a = a' then (r:ℝ)/n else 0) with hud
  set v := FCRP.PV S b' b - (if b' = b then (r:ℝ)/n else 0) with hvd
  have hPu : FCRP.PU S a a' = u + (if a = a' then (r:ℝ)/n else 0) := by rw [hud]; ring
  have hPv : FCRP.PV S b' b = v + (if b' = b then (r:ℝ)/n else 0) := by rw [hvd]; ring
  have huv : |u * v| ≤ ε * ε := by
    rw [abs_mul]; exact mul_le_mul hu hv (abs_nonneg _) h0
  have he : ε * ε ≤ ε := by nlinarith
  have hsm : ∀ x : ℝ, |x| ≤ ε → |(1 - (r:ℝ)/n) * x| ≤ ε := by
    intro x hx
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - (r:ℝ)/n)]
    calc _ ≤ 1 * ε := mul_le_mul (by linarith) hx (abs_nonneg _) (by norm_num)
      _ = ε := one_mul _
  have hu' := hsm u hu
  have hv' := hsm v hv
  have key : ker S (a, b) (a', b') = (1 - (r:ℝ)/n) * u * (if b = b' then 1 else 0)
      + (if a = a' then 1 else 0) * ((1 - (r:ℝ)/n) * v) - u * v := by
    unfold ker rhoPrime
    simp only [hPu, hPv]
    by_cases h1 : a = a' <;> by_cases h2 : b = b'
    · subst h1; subst h2; simp only [if_true]; ring
    · have h2' : ¬ b' = b := fun h => h2 h.symm
      simp only [h1, h2, h2', if_true, if_false]; ring
    · have h2' : b' = b := h2.symm
      simp only [h1, h2, if_true, if_false]; ring
    · have h2' : ¬ b' = b := fun h => h2 h.symm
      simp only [h1, h2, h2', if_false]; ring
  show |ker S (a, b) (a', b')| ≤ 3 * ε * (if a' ≠ a ∧ b' ≠ b then ε else 1)
  rw [key]
  rw [abs_le] at hu' hv' huv
  by_cases h1 : a = a' <;> by_cases h2 : b = b'
  · have hc : ¬ (a' ≠ a ∧ b' ≠ b) := fun h => h.1 h1.symm
    rw [if_neg hc, if_pos h1, if_pos h2]
    rw [abs_le]; constructor <;> linarith
  · have hc : ¬ (a' ≠ a ∧ b' ≠ b) := fun h => h.1 h1.symm
    rw [if_neg hc, if_pos h1, if_neg h2]
    rw [abs_le]; constructor <;> linarith
  · have hc : ¬ (a' ≠ a ∧ b' ≠ b) := fun h => h.2 h2.symm
    rw [if_neg hc, if_neg h1, if_pos h2]
    rw [abs_le]; constructor <;> linarith
  · have hc : a' ≠ a ∧ b' ≠ b := ⟨fun h => h1 h.symm, fun h => h2 h.symm⟩
    rw [if_pos hc, if_neg h1, if_neg h2]
    have : 0 ≤ ε * ε := mul_nonneg h0 h0
    rw [abs_le]; constructor <;> linarith

/-- re-indexing of paths -/
def pathE (j k n : ℕ) : ((PathIndex j k → Fin n) × (PathIndex j k → Fin n)) ≃
    (Fin j × Fin 2 → Fin (k+1) → Fin n × Fin n) where
  toFun st := fun p l => (st.2 (p.1, p.2, l), st.1 (p.1, p.2, l))
  invFun F := (fun x => (F (x.1, x.2.1) x.2.2).2, fun x => (F (x.1, x.2.1) x.2.2).1)
  left_inv st := rfl
  right_inv F := rfl

lemma prod_path {j k : ℕ} (g : PathIndex j k → ℝ) :
    ∏ p : Fin j × Fin 2, ∏ l : Fin (k+1), g (p.1, p.2, l) = ∏ x, g x := by
  simp only [Fintype.prod_prod_type]

lemma cw_bound (S : SVD M r) (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (hrn : (r:ℝ) / n ≤ 1)
    (hU : ∀ a a', |FCRP.PU S a a' - (if a = a' then (r:ℝ)/n else 0)| ≤ ε)
    (hV : ∀ a a', |FCRP.PV S a a' - (if a = a' then (r:ℝ)/n else 0)| ≤ ε)
    (hE : ∀ a b, |signMatrix S a b| ≤ ε) {j k : ℕ} (s t : PathIndex j k → Fin n) :
    ∏ p : Fin j × Fin 2, |cw (ker S) (fun w => signMatrix S w.1 w.2) k (pathE j k n (s, t) p)|
      ≤ (3 * ε) ^ (2 * (j * (k+1))) * ε ^ (nr s t).card := by
  let g : PathIndex j k → ℝ := fun x => 3 * ε * (if x ∈ nr s t then ε else 1)
  have hg : ∏ x, g x = (3 * ε) ^ (2 * (j * (k+1))) * ε ^ (nr s t).card := by
    simp only [g]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, card_path]
    congr 1
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    congr 2; ext x; simp
  rw [← hg, ← prod_path]
  refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun p _ => ?_)
  obtain ⟨i, u⟩ := p
  rw [Fin.prod_univ_succ, mul_comm]
  unfold cw
  rw [abs_mul, Finset.abs_prod]
  refine mul_le_mul ?_ ?_ (abs_nonneg _) (Finset.prod_nonneg (fun l _ => ?_))
  · refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun l _ => ?_)
    refine (ker_bound S ε h0 h1 hrn hU hV _ _).trans ?_
    have hprev : PathIndex.prev ((i, u, l.succ) : PathIndex j k) = (i, u, l.castSucc) := by
      unfold PathIndex.prev
      simp only [Prod.mk.injEq, true_and]
      apply Fin.ext; simp
    simp only [g, nr, Finset.mem_filter, Finset.mem_univ, true_and, hprev, pathE, Equiv.coe_fn_mk]
    refine le_of_eq (congrArg _ (if_congr ?_ rfl rfl))
    constructor
    · rintro ⟨h2, h3⟩; exact ⟨by simp, h3.symm, h2.symm⟩
    · rintro ⟨-, h2, h3⟩; exact ⟨h3.symm, h2.symm⟩
  · refine (hE _ _).trans ?_
    simp only [g]
    rw [if_neg]
    · linarith
    · simp [nr]
  · simp only [g]; split_ifs <;> positivity

/-- the trace moment is bounded by a sum over cyclic paths -/
lemma trace_le (S : SVD M r) (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1)
    (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (hrn : (r:ℝ) / n ≤ 1)
    (hU : ∀ a a', |FCRP.PU S a a' - (if a = a' then (r:ℝ)/n else 0)| ≤ ε)
    (hV : ∀ a a', |FCRP.PV S a a' - (if a = a' then (r:ℝ)/n else 0)| ≤ ε)
    (hE : ∀ a b, |signMatrix S a b| ≤ ε) (j k : ℕ) (hj : 1 ≤ j) :
    ∑ Ω : Obs n, wt p Ω * Matrix.trace (((momentMatrix S Ω p k).transpose
        * momentMatrix S Ω p k) ^ j)
      ≤ ∑ st ∈ (Finset.univ : Finset ((PathIndex j k → Fin n) × (PathIndex j k → Fin n))).filter
        (fun st => Cyc st.1 st.2), (3 * ε) ^ (2 * (j * (k+1))) * ε ^ (nr st.1 st.2).card *
          (if 2 * (vis st.1 st.2).card ≤ 2 * (j * (k+1)) then
            (p⁻¹) ^ (2 * (j * (k+1)) - (vis st.1 st.2).card) else 0) := by
  let Pth := Fin j × Fin 2 → Fin (k+1) → Fin n × Fin n
  let C : Pth → ℝ := fun F => ∏ q, cw (ker S) (fun w => signMatrix S w.1 w.2) k (F q)
  let X : Obs n → Pth → ℝ := fun Ω F => ∏ q, ∏ l, xi p Ω (F q l).1 (F q l).2
  let cond : (Fin j → Fin n) × (Fin j → Fin n) → Pth → Prop :=
    fun ba F => ∀ q, F q 0 = ep ba.2 ba.1 q
  have e1 : ∀ Ω : Obs n, Matrix.trace (((momentMatrix S Ω p k).transpose
        * momentMatrix S Ω p k) ^ j)
      = ∑ F : Pth, ∑ ba : (Fin j → Fin n) × (Fin j → Fin n),
          if cond ba F then X Ω F * C F else 0 := by
    intro Ω
    rw [trace_gram _ _ hj, ← Fintype.sum_prod_type', Finset.sum_comm]
    refine Finset.sum_congr rfl (fun ba _ => ?_)
    simp only [moment_entry S Ω p hp.ne', It_expand]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl (fun F _ => ?_)
    by_cases hc : cond ba F
    · rw [if_pos hc]
      simp only [X, C]
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun q _ => if_pos (hc q))
    · rw [if_neg hc]
      have hc' : ∃ q, ¬ F q 0 = ep ba.2 ba.1 q := not_forall.1 hc
      obtain ⟨q, hq⟩ := hc'
      exact Finset.prod_eq_zero (Finset.mem_univ q) (if_neg hq)
  have e2 : ∑ Ω : Obs n, wt p Ω * Matrix.trace (((momentMatrix S Ω p k).transpose
        * momentMatrix S Ω p k) ^ j)
      = ∑ F : Pth, ∑ ba : (Fin j → Fin n) × (Fin j → Fin n),
          if cond ba F then (∑ Ω : Obs n, wt p Ω * X Ω F) * C F else 0 := by
    simp only [e1, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun F _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun ba _ => ?_)
    split_ifs
    · rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun Ω _ => by ring)
    · simp
  rw [e2, ← Equiv.sum_comp (pathE j k n), Finset.sum_filter]
  refine Finset.sum_le_sum (fun st _ => ?_)
  obtain ⟨s, t⟩ := st
  set F := pathE j k n (s, t) with hF
  have hXC : (∑ Ω : Obs n, wt p Ω * X Ω F) * C F ≤ (3 * ε) ^ (2 * (j * (k+1))) *
      ε ^ (nr s t).card * (if 2 * (vis s t).card ≤ 2 * (j * (k+1)) then
            (p⁻¹) ^ (2 * (j * (k+1)) - (vis s t).card) else 0) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, mul_comm]
    have a1 : |C F| ≤ (3 * ε) ^ (2 * (j * (k+1))) * ε ^ (nr s t).card := by
      simp only [C]; rw [Finset.abs_prod]
      exact cw_bound S ε h0 h1 hrn hU hV hE s t
    have a2 : |∑ Ω : Obs n, wt p Ω * X Ω F| ≤ (if 2 * (vis s t).card ≤ 2 * (j * (k+1)) then
            (p⁻¹) ^ (2 * (j * (k+1)) - (vis s t).card) else 0) := by
      have b1 : ∀ Ω : Obs n, X Ω F = ∏ x : PathIndex j k, xi p Ω (t x, s x).1 (t x, s x).2 := by
        intro Ω
        rw [← prod_path (fun x : PathIndex j k => xi p Ω (t x, s x).1 (t x, s x).2)]
        rfl
      simp only [b1]
      have b2 := exp_paths p hp hp1 (fun x : PathIndex j k => (t x, s x))
      have b3 : (Finset.univ.image (fun x : PathIndex j k => (t x, s x))).card = (vis s t).card := by
        have : Finset.univ.image (fun x : PathIndex j k => (t x, s x))
            = (vis s t).image Prod.swap := by
          ext q
          simp only [vis, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨x, rfl⟩; exact ⟨_, ⟨x, rfl⟩, rfl⟩
          · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x, rfl⟩
        rw [this, Finset.card_image_of_injective _ Prod.swap_injective]
      rw [b3, card_path] at b2
      exact b2
    exact mul_le_mul a1 a2 (abs_nonneg _) (by positivity)
  have hnn : 0 ≤ (3 * ε) ^ (2 * (j * (k+1))) *
      ε ^ (nr s t).card * (if 2 * (vis s t).card ≤ 2 * (j * (k+1)) then
            (p⁻¹) ^ (2 * (j * (k+1)) - (vis s t).card) else 0) := by
    refine mul_nonneg (by positivity) ?_
    split_ifs <;> positivity
  by_cases hex : ∃ ba, cond ba F
  · obtain ⟨ba, hba⟩ := hex
    have hcyc : Cyc s t := by
      intro i
      have c1 := hba (i, 1)
      have c2 := hba (finRotate j i, 0)
      have c3 := hba (i, 0)
      simp only [hF, pathE, Equiv.coe_fn_mk, ep, Prod.mk.injEq, if_true,
        Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, if_false] at c1 c2 c3
      exact ⟨c1.2.trans c2.2.symm, c1.1.trans c3.1.symm⟩
    rw [if_pos hcyc, Finset.sum_eq_single ba]
    · rw [if_pos hba]; exact hXC
    · intro ba' _ hne
      rw [if_neg]
      intro hba'
      apply hne
      have d : ∀ i, ep ba'.2 ba'.1 (i, 0) = ep ba.2 ba.1 (i, 0) :=
        fun i => (hba' (i, 0)).symm.trans (hba (i, 0))
      simp only [ep, if_true, Prod.mk.injEq] at d
      exact Prod.ext (funext fun i => (d i).2) (funext fun i => (d i).1)
    · simp
  · have : (∑ ba, if cond ba F then (∑ Ω : Obs n, wt p Ω * X Ω F) * C F else 0) = 0 :=
      Finset.sum_eq_zero (fun ba _ => if_neg (fun h => hex ⟨ba, h⟩))
    rw [this]
    by_cases hc : Cyc s t
    · rw [if_pos hc]; exact hnn
    · rw [if_neg hc]

/-- arithmetic for one pattern -/
lemma one_pattern (n F q Q v m : ℕ) (hn : 0 < n) (θ t : ℝ) (hθ : 1 ≤ θ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h1 : F + q ≤ Q + v + 1) (hQ : Q ≤ 2 * m) (hv : 2 * v ≤ 2 * m) :
    (n:ℝ) ^ F * ((3 * (θ * (n:ℝ)⁻¹)) ^ (2 * m) * (θ * (n:ℝ)⁻¹) ^ Q * ((n:ℝ) * t) ^ (2 * m - v))
      ≤ 3 ^ (2 * m) * n * (θ ^ 4 * t) ^ m * ((n:ℝ)⁻¹) ^ q := by
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hA : (n:ℝ) ^ F * (n:ℝ) ^ (2 * m - v) * ((n:ℝ)⁻¹) ^ (2 * m + Q) ≤ n * ((n:ℝ)⁻¹) ^ q := by
    rw [inv_pow, inv_pow, ← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity)
      (by positivity), ← pow_add, ← pow_add]
    calc (n:ℝ) ^ (F + (2 * m - v) + q) ≤ (n:ℝ) ^ (1 + (2 * m + Q)) :=
          pow_le_pow_right₀ hnR (by omega)
      _ = _ := by rw [pow_add, pow_one]
  have hB : θ ^ (2 * m + Q) * t ^ (2 * m - v) ≤ (θ ^ 4 * t) ^ m := by
    calc _ ≤ θ ^ (4 * m) * t ^ m := by
          refine mul_le_mul (pow_le_pow_right₀ hθ (by omega))
            (pow_le_pow_of_le_one ht0 ht1 (by omega)) (by positivity) (by positivity)
      _ = _ := by rw [mul_pow, ← pow_mul]
  calc _ = 3 ^ (2 * m) * (θ ^ (2 * m + Q) * t ^ (2 * m - v)) *
        ((n:ℝ) ^ F * (n:ℝ) ^ (2 * m - v) * ((n:ℝ)⁻¹) ^ (2 * m + Q)) := by
        rw [mul_pow, mul_pow, mul_pow, mul_pow, pow_add θ, pow_add ((n:ℝ)⁻¹)]; ring
    _ ≤ 3 ^ (2 * m) * (θ ^ 4 * t) ^ m * (n * ((n:ℝ)⁻¹) ^ q) := by
        refine mul_le_mul ?_ hA (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left hB (by positivity)
    _ = _ := by ring

theorem moment_final (n r m : ℕ) (M : RealMatrix n n) (S : SVD M r) (μ : ℝ) (k j : ℕ)
    (hSI : CandesTao.Shared.StrongIncoherence S μ) (h2 : 2 * n * r ≤ m) (hm : m ≤ n * n)
    (h3 : (n : ℝ) * (μ ^ 2 * (r : ℝ)) ^ 2 ≤ (m : ℝ))
    (h4 : 4 * ((j : ℝ) * ((k : ℝ) + 1)) ≤ (n : ℝ)) (hj : 1 ≤ j) :
        bernoulliExpectation ((m : ℝ) / (n : ℝ) ^ 2)
            (fun Ω => Matrix.trace
              ((Matrix.transpose (momentMatrix S Ω ((m : ℝ) / (n : ℝ) ^ 2) k) *
                  momentMatrix S Ω ((m : ℝ) / (n : ℝ) ^ 2) k) ^ j)) ≤
          (96 * ((j : ℝ) * ((k : ℝ) + 1))) ^ (2 * j * (k + 1)) * (n : ℝ) *
            ((n : ℝ) * (μ ^ 2 * (r : ℝ)) ^ 2 / (m : ℝ)) ^ (j * (k + 1)) := by
  have hn : 0 < n := by
    have h5 : (0:ℝ) < 4 * ((j : ℝ) * ((k : ℝ) + 1)) := by
      have : (0:ℝ) < j := by exact_mod_cast hj
      positivity
    exact_mod_cast h5.trans_le h4
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    have hz : ∀ (Ω : Obs n) (p : ℝ), momentMatrix S Ω p k = 0 := by
      intro Ω p
      unfold momentMatrix
      rw [fin_sign_r0]
      have a1 : centeredSamplingFluctuation Ω p (0 : RealMatrix n n) = 0 := by
        ext a b; rw [g2_cf_apply]; simp
      rw [a1]
      apply Function.iterate_fixed
      have a2 : centeredTangentProjection S (0 : RealMatrix n n) = 0 := by
        unfold centeredTangentProjection; rw [fin_tp_r0]; simp
      rw [a2, a1]
    have hl : bernoulliExpectation ((m : ℝ) / (n : ℝ) ^ 2)
            (fun Ω => Matrix.trace
              ((Matrix.transpose (momentMatrix S Ω ((m : ℝ) / (n : ℝ) ^ 2) k) *
                  momentMatrix S Ω ((m : ℝ) / (n : ℝ) ^ 2) k) ^ j)) = 0 := by
      unfold bernoulliExpectation
      refine Finset.sum_eq_zero (fun Ω _ => ?_)
      simp only [hz]; simp [zero_pow (by omega : j ≠ 0)]
    rw [hl]; positivity
  have hμ : 0 < μ := hSI.1
  have hμ2 : 1 ≤ μ ^ 2 := ctamp_mu_sq S μ hSI.2.2.2 hn hr
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = μ * Real.sqrt r := ⟨_, rfl⟩
  have hθ0 : 0 ≤ θ := by rw [hθ]; positivity
  have hθ2 : θ ^ 2 = μ ^ 2 * r := by rw [hθ, mul_pow, Real.sq_sqrt (by positivity)]
  have hθ1 : 1 ≤ θ := by
    have : 1 ≤ θ ^ 2 := by rw [hθ2]; exact one_le_mul_of_one_le_of_one_le hμ2 hr1
    nlinarith
  have hθ4 : (μ ^ 2 * (r:ℝ)) ^ 2 = θ ^ 4 := by rw [← hθ2]; ring
  rw [hθ4] at h3 ⊢
  have hmR : (m:ℝ) ≤ n * n := by exact_mod_cast hm
  have hθn4 : θ ^ 4 ≤ n := by
    have : (n:ℝ) * θ ^ 4 ≤ n * n := h3.trans hmR
    exact le_of_mul_le_mul_left this hnR
  have hθn : θ ≤ n := (le_self_pow₀ hθ1 (by norm_num)).trans hθn4
  have hnm : (n:ℝ) ≤ m := by
    have : (n:ℝ) * 1 ≤ n * θ ^ 4 := mul_le_mul_of_nonneg_left (one_le_pow₀ hθ1) hnR.le
    linarith
  have hm0 : (0:ℝ) < m := by linarith
  have hrn : (r:ℝ) / n ≤ 1 := by
    rw [div_le_one hnR]
    have a1 : 2 * n * r ≤ n * n := h2.trans hm
    have a2 : 2 * r ≤ n := Nat.le_of_mul_le_mul_left (by linarith : n * (2 * r) ≤ n * n) hn
    have : r ≤ n := by omega
    exact_mod_cast this
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (m:ℝ) / (n:ℝ) ^ 2 := ⟨_, rfl⟩
  have hp0 : 0 < p := by rw [hp]; positivity
  have hp1 : p ≤ 1 := by rw [hp, div_le_one (by positivity), sq]; exact hmR
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (n:ℝ) / m := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have ht1 : t ≤ 1 := by rw [ht, div_le_one hm0]; exact hnm
  have hpt : p⁻¹ = (n:ℝ) * t := by rw [hp, ht]; field_simp
  rw [← hp]
  have hε0 : 0 ≤ θ * (n:ℝ)⁻¹ := by positivity
  have hε1 : θ * (n:ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hnR]; exact hθn
  have hU : ∀ a a', |FCRP.PU S a a' - (if a = a' then (r:ℝ)/n else 0)| ≤ θ * (n:ℝ)⁻¹ := by
    intro a a'; have := hSI.2.1 a a'; rw [← div_eq_mul_inv, hθ]; exact this
  have hV : ∀ a a', |FCRP.PV S a a' - (if a = a' then (r:ℝ)/n else 0)| ≤ θ * (n:ℝ)⁻¹ := by
    intro a a'; have := hSI.2.2.1 a a'; rw [← div_eq_mul_inv, hθ]; exact this
  have hE : ∀ a b, |signMatrix S a b| ≤ θ * (n:ℝ)⁻¹ := by
    intro a b
    have := hSI.2.2.2 a b
    rwa [Real.sqrt_div (by positivity), Real.sqrt_mul_self hnR.le, ← mul_div_assoc, ← hθ,
      div_eq_mul_inv] at this
  have T := trace_le S p hp0 hp1 _ hε0 hε1 hrn hU hV hE j k hj
  obtain ⟨m', hm'⟩ : ∃ m' : ℕ, m' = j * (k+1) := ⟨_, rfl⟩
  rw [← hm'] at T
  have T2 := sum_maps (j := j) (k := k) (α := Fin n)
    (fun a _ c => (3 * (θ * (n:ℝ)⁻¹)) ^ (2 * m') * (θ * (n:ℝ)⁻¹) ^ a.card *
          (if 2 * c ≤ 2 * m' then (p⁻¹) ^ (2 * m' - c) else 0))
    (fun a b c => mul_nonneg (by positivity) (by split_ifs <;> positivity))
  have T3 : ∀ st ∈ Finset.univ.filter (Pat j k), (Fintype.card (Fin n) : ℝ) ^
          ((fr st.1).card + (fr st.2).card) * ((3 * (θ * (n:ℝ)⁻¹)) ^ (2 * m') *
            (θ * (n:ℝ)⁻¹) ^ (nr st.1 st.2).card *
          (if 2 * (vis st.1 st.2).card ≤ 2 * m' then
            (p⁻¹) ^ (2 * m' - (vis st.1 st.2).card) else 0))
      ≤ 3 ^ (2 * m') * n * (θ ^ 4 * t) ^ m' * ((n:ℝ)⁻¹) ^ (rc st.1 st.2).card := by
    intro st hst
    have hcyc := (Finset.mem_filter.1 hst).2.1
    rw [Fintype.card_fin]
    split_ifs with hv
    · rw [hpt]
      refine one_pattern n _ _ _ _ m' hn θ t hθ1 ht0 ht1 (exponent _ _ hcyc) ?_ hv
      rw [hm', ← card_path]; exact Finset.card_le_univ _
    · rw [mul_zero, mul_zero]; positivity
  have hN : 2 * (2 * (j * (k+1))) ≤ n := by
    have : (2:ℝ) * (2 * (j * (k+1))) ≤ n := by linarith
    exact_mod_cast this
  have T4 := pat_sum j k n hN hn
  have T5 := Finset.sum_le_sum T3
  rw [← Finset.mul_sum] at T5
  have hK : 0 ≤ (3:ℝ) ^ (2 * m') * n * (θ ^ 4 * t) ^ m' := by positivity
  have T6 := mul_le_mul_of_nonneg_left T4 hK
  have hfin : (3:ℝ) ^ (2 * m') * n * (θ ^ 4 * t) ^ m' *
      (2 * (8 * (2 * ((j:ℝ) * (k+1)))) ^ (2 * (j * (k+1))))
      ≤ (96 * ((j : ℝ) * ((k : ℝ) + 1))) ^ (2 * j * (k + 1)) * (n : ℝ) *
            ((n : ℝ) * θ ^ 4 / (m : ℝ)) ^ (j * (k + 1)) := by
    have a1 : (n : ℝ) * θ ^ 4 / (m : ℝ) = θ ^ 4 * t := by rw [ht]; ring
    have a2 : 2 * j * (k+1) = 2 * m' := by rw [hm']; ring
    rw [a1, a2, ← hm']
    have a3 : (2:ℝ) ≤ 2 ^ (2 * m') := by
      refine le_self_pow₀ (by norm_num) ?_
      have : 0 < m' := by rw [hm']; positivity
      omega
    calc _ = 2 * (3 * (8 * (2 * ((j:ℝ) * (k+1))))) ^ (2 * m') * (n * (θ ^ 4 * t) ^ m') := by
          rw [mul_pow 3]; ring
      _ ≤ 2 ^ (2 * m') * (3 * (8 * (2 * ((j:ℝ) * (k+1))))) ^ (2 * m') * (n * (θ ^ 4 * t) ^ m') := by
          gcongr
      _ = _ := by
          rw [← mul_pow]
          have : 2 * (3 * (8 * (2 * ((j:ℝ) * (k+1))))) = 96 * ((j : ℝ) * ((k : ℝ) + 1)) := by ring
          rw [this]; ring
  exact T.trans (T2.trans (T5.trans (T6.trans hfin)))

end
end MB
end Part7


open MatrixCompletion
open CandesTao.CompletionI

theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ (n r m : ℕ) (M : RealMatrix n n) (S : SVD M r) (μ : ℝ) (k j : ℕ),
        CandesTao.Shared.StrongIncoherence S μ →
        2 * n * r ≤ m →
        m ≤ n * n →
        (n : ℝ) * (μ ^ 2 * (r : ℝ)) ^ 2 ≤ (m : ℝ) →
        c₀ * ((j : ℝ) * ((k : ℝ) + 1)) ≤ (n : ℝ) →
        1 ≤ j →
        bernoulliExpectation ((m : ℝ) / (n : ℝ) ^ 2)
            (fun Ω => Matrix.trace
              ((Matrix.transpose (momentMatrix S Ω ((m : ℝ) / (n : ℝ) ^ 2) k) *
                  momentMatrix S Ω ((m : ℝ) / (n : ℝ) ^ 2) k) ^ j)) ≤
          (C * ((j : ℝ) * ((k : ℝ) + 1))) ^ (2 * j * (k + 1)) * (n : ℝ) *
            ((n : ℝ) * (μ ^ 2 * (r : ℝ)) ^ 2 / (m : ℝ)) ^ (j * (k + 1)) :=
  ⟨96, by norm_num, 4, by norm_num, fun n r m M S μ k j h1 h2 h3 h4 h5 h6 =>
    MB.moment_final n r m M S μ k j h1 h2 h3 h4 h5 h6⟩
