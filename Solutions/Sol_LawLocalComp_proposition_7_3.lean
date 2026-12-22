import Mathlib
import Definitions.Def_LawLocalComp_PolyLawMap
import Definitions.Def_LawLocalComp_IsRatLaw
import Definitions.Def_LawLocalComp_IsCondMean
import Definitions.Def_LawLocalComp_call
import Definitions.Def_LawLocalComp_upperMoment
import Definitions.Def_LawLocalComp_mean
import Definitions.Def_LawLocalComp_cellReplace
import Definitions.Def_BuhaiPapers_Background_PolyTime_Rat
import Theorems.Thm_Turing_MultiTapeTM_computableInPolyTime_to_tm2
import Theorems.Thm_Turing_TM2ComputableInPolyTime_comp_of_polytime
import Definitions.Def_LawLocalComp_structMap
import Definitions.Def_LawLocalComp_Contract
import Definitions.Def_LawLocalComp_IsGoodOutput
import Definitions.Def_LawLocalComp_IsLatticeLC
import Definitions.Def_LawLocalComp_Resource_params
import Definitions.Def_LawLocalComp_IsMonotoneNorm
import Definitions.Def_LawLocalComp_expNorm

open Classical LawLocalComp
namespace LLC
section cells
variable (X : Law) (key : ℝ → ℤ)

noncomputable abbrev cm (x : ℝ) : ℝ := cellMean X key (key x)

noncomputable def WW : ℝ →₀ ℝ := ∑ x ∈ X.w.support, Finsupp.single (cm X key x) (X.w x)

lemma w_pos {x : ℝ} (hx : x ∈ X.w.support) : 0 < X.w x :=
  lt_of_le_of_ne (X.nonneg x) (Ne.symm (Finsupp.mem_support_iff.1 hx))

lemma x_nonneg {x : ℝ} (hx : x ∈ X.w.support) : 0 ≤ x := X.supp x hx

lemma sum_push {ι : Type*} [DecidableEq ι] (s : Finset ℝ) (g : ℝ → ι) (w : ℝ → ℝ) (F : ι → ℝ) :
    ∑ z ∈ (∑ x ∈ s, Finsupp.single (g x) (w x)).support, (∑ x ∈ s, Finsupp.single (g x) (w x)) z * F z
      = ∑ x ∈ s, w x * F (g x) := by
  have h := Finsupp.sum_finsetSum_index (s := s) (g := fun x => Finsupp.single (g x) (w x))
    (h := fun (z : ι) (a : ℝ) => a * F z) (by simp) (by intros; ring)
  have h2 : (∑ x ∈ s, Finsupp.single (g x) (w x)).sum (fun z a => a * F z) = ∑ x ∈ s, w x * F (g x) := by
    rw [← h]
    exact Finset.sum_congr rfl fun x _ => Finsupp.sum_single_index (by simp)
  exact h2

lemma cell_mass_pos {x : ℝ} (hx : x ∈ X.w.support) :
    0 < ∑ y ∈ X.w.support with key y = key x, X.w y :=
  lt_of_lt_of_le (w_pos X hx) (Finset.single_le_sum (f := fun y => X.w y)
    (fun y _ => X.nonneg y) (Finset.mem_filter.2 ⟨hx, rfl⟩))

lemma cm_mul {x : ℝ} (hx : x ∈ X.w.support) :
    cm X key x * ∑ y ∈ X.w.support with key y = key x, X.w y =
      ∑ y ∈ X.w.support with key y = key x, y * X.w y := by
  unfold cm cellMean
  exact div_mul_cancel₀ _ (cell_mass_pos X key hx).ne'

lemma cm_ge {x c : ℝ} (hx : x ∈ X.w.support) (h : ∀ y ∈ X.w.support, key y = key x → c ≤ y) :
    c ≤ cm X key x := by
  have h1 := cell_mass_pos X key hx
  have h2 : c * ∑ y ∈ X.w.support with key y = key x, X.w y ≤
      ∑ y ∈ X.w.support with key y = key x, y * X.w y := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y hy => ?_
    rw [Finset.mem_filter] at hy
    exact mul_le_mul_of_nonneg_right (h y hy.1 hy.2) (X.nonneg y)
  rw [← cm_mul X key hx] at h2
  exact le_of_mul_le_mul_right h2 h1

lemma cm_le {x c : ℝ} (hx : x ∈ X.w.support) (h : ∀ y ∈ X.w.support, key y = key x → y ≤ c) :
    cm X key x ≤ c := by
  have h1 := cell_mass_pos X key hx
  have h2 : ∑ y ∈ X.w.support with key y = key x, y * X.w y ≤
      c * ∑ y ∈ X.w.support with key y = key x, X.w y := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y hy => ?_
    rw [Finset.mem_filter] at hy
    exact mul_le_mul_of_nonneg_right (h y hy.1 hy.2) (X.nonneg y)
  rw [← cm_mul X key hx] at h2
  exact le_of_mul_le_mul_right h2 h1

lemma cm_gt {x c : ℝ} (hx : x ∈ X.w.support) (h : ∀ y ∈ X.w.support, key y = key x → c < y) :
    c < cm X key x := by
  obtain ⟨y0, hy0, hmin⟩ := Finset.exists_min_image (X.w.support.filter fun y => key y = key x) id
    ⟨x, Finset.mem_filter.2 ⟨hx, rfl⟩⟩
  rw [Finset.mem_filter] at hy0
  exact lt_of_lt_of_le (h y0 hy0.1 hy0.2)
    (cm_ge X key hx fun y hy hk => hmin y (Finset.mem_filter.2 ⟨hy, hk⟩))

/-- sums over the support, cell by cell -/
lemma sum_cells (F : ℝ → ℝ) : ∑ x ∈ X.w.support, F x =
    ∑ k ∈ X.w.support.image key, ∑ x ∈ X.w.support with key x = k, F x :=
  (Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem key hx) F).symm

lemma orth_cell {x0 : ℝ} (hx0 : x0 ∈ X.w.support) :
    ∑ x ∈ X.w.support with key x = key x0, X.w x * (x - cm X key x0) = 0 := by
  have := cm_mul X key hx0
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, mul_comm _ (cm X key x0), this]
  simp only [mul_comm, sub_self]

lemma orth (φ : ℝ → ℝ) :
    ∑ x ∈ X.w.support, X.w x * (x - cm X key x) * φ (cm X key x) = 0 := by
  rw [sum_cells X key]
  refine Finset.sum_eq_zero fun k hk => ?_
  obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.1 hk
  have h : ∀ x ∈ X.w.support.filter (fun x => key x = key x0),
      X.w x * (x - cm X key x) * φ (cm X key x) =
        (X.w x * (x - cm X key x0)) * φ (cm X key x0) := by
    intro x hx
    have : cm X key x = cm X key x0 := by unfold cm; rw [(Finset.mem_filter.1 hx).2]
    rw [this]
  rw [Finset.sum_congr rfl h, ← Finset.sum_mul, orth_cell X key hx0, zero_mul]

lemma WW_apply (y : ℝ) : WW X key y = ∑ x ∈ X.w.support, X.w x * (if cm X key x = y then 1 else 0) := by
  unfold WW
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finsupp.single_apply]; split_ifs <;> simp

lemma sum_WW (F : ℝ → ℝ) : ∑ y ∈ (WW X key).support, WW X key y * F y =
    ∑ x ∈ X.w.support, X.w x * F (cm X key x) := sum_push _ _ _ _

lemma WW_supp {y : ℝ} (hy : y ∈ (WW X key).support) : ∃ x ∈ X.w.support, cm X key x = y := by
  by_contra h
  push Not at h
  refine Finsupp.mem_support_iff.1 hy ?_
  rw [WW_apply]
  exact Finset.sum_eq_zero fun x hx => by simp [h x hx]

lemma cr_w : (cellReplace X key).w = WW X key := by
  have h : (∀ x, 0 ≤ WW X key x) ∧ (∀ x ∈ (WW X key).support, x ∈ Set.Ici (0 : ℝ)) ∧
      ∑ x ∈ (WW X key).support, WW X key x = 1 := by
    refine ⟨fun y => ?_, fun y hy => ?_, ?_⟩
    · rw [WW_apply]
      exact Finset.sum_nonneg fun x _ => mul_nonneg (X.nonneg x) (by split_ifs <;> norm_num)
    · obtain ⟨x, hx, rfl⟩ := WW_supp X key hy
      exact cm_ge X key hx fun y hy _ => x_nonneg X hy
    · have := sum_WW X key (fun _ => 1)
      simpa [X.sum_one] using this
  have e : cellReplace X key = lawOfW (WW X key) := rfl
  rw [e]; unfold lawOfW; rw [dif_pos h]

lemma cr_condMean : IsCondMean X (cellReplace X key) := by
  set π : ℝ × ℝ →₀ ℝ := ∑ x ∈ X.w.support, Finsupp.single (x, cm X key x) (X.w x) with hπ
  have hF : ∀ F : ℝ × ℝ → ℝ, ∑ z ∈ π.support, π z * F z = ∑ x ∈ X.w.support, X.w x * F (x, cm X key x) :=
    fun F => sum_push _ _ _ _
  refine ⟨π, fun z => ?_, fun x => ?_, fun y => ?_, fun y => ?_⟩
  · rw [hπ, Finsupp.finsetSum_apply]
    refine Finset.sum_nonneg fun x _ => ?_
    rw [Finsupp.single_apply]; split_ifs; exacts [X.nonneg x, le_rfl]
  · have := hF (fun z => if z.1 = x then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter] at this
    rw [this, Finset.filter_eq']
    split_ifs with h
    · simp
    · simp [Finsupp.notMem_support_iff.1 h]
  · have := hF (fun z => if z.2 = y then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter] at this
    rw [this, cr_w, WW_apply, Finset.sum_filter]
    simp
  · have h1 := hF (fun z => if z.2 = y then z.1 else 0)
    simp only [mul_ite, mul_zero, ← Finset.sum_filter] at h1
    have h2 := orth X key (fun m => if m = y then 1 else 0)
    rw [cr_w, WW_apply, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun z _ => mul_comm z.1 (π z), h1, Finset.sum_filter, ← sub_eq_zero,
      ← Finset.sum_sub_distrib]
    refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) h2
    split_ifs with h
    · rw [h]; ring
    · ring

lemma cr_mean : mean (cellReplace X key) = mean X := by
  have h1 := sum_WW X key (fun y => y)
  have h2 := orth X key (fun _ => 1)
  unfold mean
  rw [cr_w, Finset.sum_congr rfl fun y _ => mul_comm y _, h1, ← sub_eq_zero, ← Finset.sum_sub_distrib,
    ← neg_eq_zero, ← Finset.sum_neg_distrib]
  exact Eq.trans (Finset.sum_congr rfl fun x _ => by ring) h2

lemma cr_card : (cellReplace X key).w.support.card ≤ (X.w.support.image key).card := by
  rw [cr_w]
  refine le_trans (Finset.card_le_card (t := (X.w.support.image key).image (cellMean X key)) ?_)
    Finset.card_image_le
  intro y hy
  obtain ⟨x, hx, rfl⟩ := WW_supp X key hy
  exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hx)

lemma cr_rat (hX : IsRatLaw X) : IsRatLaw (cellReplace X key) := by
  set K := (Rat.castHom ℝ).fieldRange with hK
  have hr : ∀ r : ℝ, r ∈ K → ∃ q : ℚ, (q : ℝ) = r := fun r hr => by
    obtain ⟨q, hq⟩ := hr; exact ⟨q, hq⟩
  have hx1 : ∀ x ∈ X.w.support, x ∈ K := fun x hx => by
    obtain ⟨q, hq⟩ := (hX x hx).1; exact ⟨q, hq⟩
  have hx2 : ∀ x ∈ X.w.support, X.w x ∈ K := fun x hx => by
    obtain ⟨q, hq⟩ := (hX x hx).2; exact ⟨q, hq⟩
  intro y hy
  rw [cr_w] at hy ⊢
  constructor
  · obtain ⟨x, hx, rfl⟩ := WW_supp X key hy
    refine hr _ (div_mem (sum_mem fun z hz => ?_) (sum_mem fun z hz => ?_))
    · exact mul_mem (hx1 z (Finset.mem_filter.1 hz).1) (hx2 z (Finset.mem_filter.1 hz).1)
    · exact hx2 z (Finset.mem_filter.1 hz).1
  · refine hr _ ?_
    rw [WW_apply]
    refine sum_mem fun z hz => mul_mem (hx2 z hz) ?_
    split_ifs
    exacts [one_mem _, zero_mem _]

end cells
section gap
variable (X : Law) (key : ℝ → ℤ) (t : ℝ)

noncomputable def gp (x : ℝ) : ℝ := X.w x * (max (x - t) 0 - max (cm X key x - t) 0)

lemma call_diff : call X t - call (cellReplace X key) t = ∑ x ∈ X.w.support, gp X key t x := by
  unfold call gp
  rw [cr_w, sum_WW X key (fun y => max (y - t) 0), ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

lemma cm_congr {x y : ℝ} (h : key x = key y) : cm X key x = cm X key y := by unfold cm; rw [h]

lemma cell_gp {x0 : ℝ} : ∑ x ∈ X.w.support with key x = key x0, gp X key t x =
    ∑ x ∈ X.w.support with key x = key x0, X.w x * (max (x - t) 0 - max (cm X key x0 - t) 0) := by
  refine Finset.sum_congr rfl fun x hx => ?_
  unfold gp
  rw [cm_congr X key (Finset.mem_filter.1 hx).2]

lemma cell_le2 {x0 : ℝ} (hx0 : x0 ∈ X.w.support) :
    ∑ x ∈ X.w.support with key x = key x0, gp X key t x ≤
      ∑ x ∈ X.w.support with key x = key x0, X.w x * max (t - x) 0 := by
  rw [cell_gp, ← sub_nonneg, ← Finset.sum_sub_distrib]
  have h := orth_cell X key hx0
  have : ∑ x ∈ X.w.support with key x = key x0, X.w x * (max (cm X key x0 - t) 0 - (cm X key x0 - t)) ≤
      ∑ x ∈ X.w.support with key x = key x0, (X.w x * max (t - x) 0 -
        X.w x * (max (x - t) 0 - max (cm X key x0 - t) 0)) := by
    rw [← sub_nonneg, ← Finset.sum_sub_distrib]
    have h' : ∑ x ∈ X.w.support with key x = key x0, -(X.w x * (x - cm X key x0)) = 0 := by
      rw [Finset.sum_neg_distrib, h, neg_zero]
    refine le_of_eq (Eq.trans (Finset.sum_congr rfl fun x _ => ?_) h').symm
    rcases le_total x t with hx | hx
    · rw [max_eq_left (sub_nonneg.2 hx), max_eq_right (sub_nonpos.2 hx)]; ring
    · rw [max_eq_right (sub_nonpos.2 hx), max_eq_left (sub_nonneg.2 hx)]; ring
  refine le_trans (Finset.sum_nonneg fun x _ => mul_nonneg (X.nonneg x) ?_) this
  exact sub_nonneg.2 (le_max_left _ _)

lemma cell_le1 {x0 : ℝ} : ∑ x ∈ X.w.support with key x = key x0, gp X key t x ≤
      ∑ x ∈ X.w.support with key x = key x0, X.w x * max (x - t) 0 :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (sub_le_self _ (le_max_right _ _)) (X.nonneg x)

lemma cell_nonneg {x0 : ℝ} (hx0 : x0 ∈ X.w.support) :
    0 ≤ ∑ x ∈ X.w.support with key x = key x0, gp X key t x := by
  rw [cell_gp]
  have h := orth_cell X key hx0
  rcases le_total (cm X key x0 - t) 0 with hc | hc
  · rw [max_eq_right hc]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (X.nonneg x) (by simp)
  · rw [max_eq_left hc]
    refine le_trans (le_of_eq h.symm) (Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left ?_ (X.nonneg x))
    have := le_max_left (x - t) 0
    linarith

lemma call_diff_nonneg : 0 ≤ call X t - call (cellReplace X key) t := by
  rw [call_diff, sum_cells X key]
  refine Finset.sum_nonneg fun k hk => ?_
  obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.1 hk
  exact cell_nonneg X key t hx0

lemma cell_zero {x0 : ℝ} (hx0 : x0 ∈ X.w.support)
    (h : (∀ x ∈ X.w.support, key x = key x0 → x ≤ t) ∨ (∀ x ∈ X.w.support, key x = key x0 → t ≤ x)) :
    ∑ x ∈ X.w.support with key x = key x0, gp X key t x ≤ 0 := by
  rcases h with h | h
  · refine (cell_le1 X key t).trans (le_of_eq (Finset.sum_eq_zero fun x hx => ?_))
    rw [Finset.mem_filter] at hx
    rw [max_eq_right (sub_nonpos.2 (h x hx.1 hx.2)), mul_zero]
  · refine (cell_le2 X key t hx0).trans (le_of_eq (Finset.sum_eq_zero fun x hx => ?_))
    rw [Finset.mem_filter] at hx
    rw [max_eq_right (sub_nonpos.2 (h x hx.1 hx.2)), mul_zero]

theorem cert (hm : ∀ x ∈ X.w.support, ∀ y ∈ X.w.support, x ≤ y → key x ≤ key y) {E : ℝ} (hE : 0 ≤ E)
    (h : ∀ z ∈ X.w.support, ∀ x1 ∈ X.w.support, key z = key x1 → z ≤ t → t < x1 →
      (∀ x ∈ X.w.support, key x = key x1 → x ≤ x1) →
      ∑ x ∈ X.w.support with key x = key x1, gp X key t x ≤ E) :
    call X t - call (cellReplace X key) t ≤ E := by
  rw [call_diff, sum_cells X key]
  by_cases hs : ∃ z ∈ X.w.support, ∃ x ∈ X.w.support, key z = key x ∧ z ≤ t ∧ t < x
  · obtain ⟨z, hz, x, hx, hk, hzt, htx⟩ := hs
    obtain ⟨x1, hx1, hmax⟩ := Finset.exists_max_image (X.w.support.filter fun y => key y = key x) id
      ⟨x, Finset.mem_filter.2 ⟨hx, rfl⟩⟩
    rw [Finset.mem_filter] at hx1
    have hx1x : x ≤ x1 := hmax x (Finset.mem_filter.2 ⟨hx, rfl⟩)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_image_of_mem key hx1.1)]
    have h1 := h z hz x1 hx1.1 (hk.trans hx1.2.symm) hzt (lt_of_lt_of_le htx hx1x)
      (fun y hy hyk => hmax y (Finset.mem_filter.2 ⟨hy, hyk.trans hx1.2⟩))
    have h2 : ∑ k ∈ (X.w.support.image key).erase (key x1),
        ∑ x ∈ X.w.support with key x = k, gp X key t x ≤ 0 := by
      refine Finset.sum_nonpos fun k hk' => ?_
      rw [Finset.mem_erase] at hk'
      obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.1 hk'.2
      have hne : key x0 ≠ key x := fun e => hk'.1 (e.trans hx1.2.symm)
      refine cell_zero X key t hx0 ?_
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · left
        intro y hy hyk
        by_contra hc
        push Not at hc
        have := hm z hz y hy (hzt.trans hc.le)
        omega
      · right
        intro y hy hyk
        by_contra hc
        push Not at hc
        have := hm y hy x hx (hc.trans htx).le
        omega
    linarith
  · refine le_trans (Finset.sum_nonpos fun k hk => ?_) hE
    obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.1 hk
    refine cell_zero X key t hx0 ?_
    by_contra hc
    push Not at hc
    obtain ⟨⟨x, hx, hxk, hxt⟩, y, hy, hyk, hyt⟩ := hc
    exact hs ⟨y, hy, x, hx, hyk.trans hxk.symm, hyt.le, hxt⟩

/-- the straddling cell: mass between times width -/
lemma cell_b1 {z x1 : ℝ} (hzt : z ≤ t) (ht : t < x1)
    (hmax : ∀ x ∈ X.w.support, key x = key x1 → x ≤ x1) :
    ∑ x ∈ X.w.support with key x = key x1, gp X key t x ≤
      (∑ x ∈ X.w.support with z < x ∧ x ≤ x1, X.w x) * (x1 - z) := by
  refine (cell_le1 X key t).trans ?_
  rw [Finset.sum_mul, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_le_sum fun x hx => ?_
  have hw := X.nonneg x
  by_cases hk : key x = key x1
  · have hxm := hmax x hx hk
    rw [if_pos hk]
    by_cases hzx : z < x
    · rw [if_pos ⟨hzx, hxm⟩]
      exact mul_le_mul_of_nonneg_left (max_le (by linarith) (by linarith)) hw
    · rw [if_neg (fun h => hzx h.1), max_eq_right (by linarith), mul_zero]
  · rw [if_neg hk]
    split_ifs
    · exact mul_nonneg hw (by linarith)
    · exact le_rfl

lemma cell_b2 (ht : 0 ≤ t) {x1 : ℝ} (hx1 : x1 ∈ X.w.support) :
    ∑ x ∈ X.w.support with key x = key x1, gp X key t x ≤
      t * ∑ x ∈ X.w.support with key x = key x1, X.w x := by
  refine (cell_le2 X key t hx1).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [mul_comm t]
  exact mul_le_mul_of_nonneg_left (max_le (by linarith [x_nonneg X (Finset.mem_filter.1 hx).1]) ht)
    (X.nonneg x)

/-- moment strictly above `x` -/
noncomputable def Mr (x : ℝ) : ℝ := ∑ y ∈ X.w.support with x < y, X.w y * y
/-- mass strictly above `x` -/
noncomputable def Gr (x : ℝ) : ℝ := ∑ y ∈ X.w.support with x < y, X.w y

lemma upper_ge (hm : ∀ x ∈ X.w.support, ∀ y ∈ X.w.support, x ≤ y → key x ≤ key y)
    {x1 : ℝ} (hx1 : x1 ∈ X.w.support) (ht : t < x1)
    (hmax : ∀ x ∈ X.w.support, key x = key x1 → x ≤ x1) :
    Mr X x1 ≤ upperMoment (cellReplace X key) t := by
  have h1 := sum_WW X key (fun y => if t < y then y else 0)
  have h2 := orth X key (fun y => if x1 < y then 1 else 0)
  have hiff : ∀ x ∈ X.w.support, (x1 < cm X key x ↔ x1 < x) := by
    intro x hx
    constructor
    · intro h
      by_contra hc
      push Not at hc
      refine absurd h (not_lt.2 (cm_le X key hx fun y hy hyk => ?_))
      by_contra hc2
      push Not at hc2
      have a1 := hm x hx x1 hx1 hc
      have a2 := hm x1 hx1 y hy hc2.le
      exact absurd (hmax y hy (by omega)) (not_le.2 hc2)
    · intro h
      refine cm_gt X key hx fun y hy hyk => ?_
      by_contra hc
      push Not at hc
      have a1 := hm y hy x1 hx1 hc
      have a2 := hm x1 hx1 x hx h.le
      exact absurd (hmax x hx (by omega)) (not_le.2 h)
  unfold upperMoment
  rw [cr_w, Finset.sum_filter]
  have e : ∑ a ∈ (WW X key).support, (if t < a then WW X key a * a else 0) =
      ∑ y ∈ (WW X key).support, WW X key y * (if t < y then y else 0) :=
    Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
  rw [e, h1]
  have e2 : Mr X x1 = ∑ x ∈ X.w.support, X.w x * (if x1 < x then cm X key x else 0) := by
    unfold Mr
    rw [Finset.sum_filter, ← sub_eq_zero, ← Finset.sum_sub_distrib]
    refine Eq.trans (Finset.sum_congr rfl fun x hx => ?_) h2
    by_cases hc : x1 < x
    · rw [if_pos hc, if_pos hc, if_pos ((hiff x hx).2 hc)]; ring
    · rw [if_neg hc, if_neg hc, if_neg (fun h => hc ((hiff x hx).1 h))]; ring
  rw [e2]
  refine Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (X.nonneg x)
  have h0 : 0 ≤ cm X key x := cm_ge X key hx fun y hy _ => x_nonneg X hy
  by_cases hc : x1 < x
  · rw [if_pos hc, if_pos (ht.trans ((hiff x hx).2 hc))]
  · rw [if_neg hc]
    split_ifs
    exacts [h0, le_rfl]

lemma mass_split {z x1 : ℝ} (h : z ≤ x1) :
    ∑ x ∈ X.w.support with z < x ∧ x ≤ x1, X.w x = Gr X z - Gr X x1 := by
  unfold Gr
  rw [eq_sub_iff_add_eq]
  simp only [Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h1 : z < x <;> by_cases h2 : x ≤ x1
  · simp [h1, h2]
  · simp [h1, h2, not_le.1 h2]
  · simp [h1, h2, not_lt.2 h2]
  · exact absurd (lt_of_le_of_lt h (not_le.1 h2)) h1

lemma moment_split {z x1 : ℝ} (h : z ≤ x1) :
    (∑ x ∈ X.w.support with z < x ∧ x ≤ x1, X.w x) * z ≤ Mr X z - Mr X x1 := by
  have : Mr X z - Mr X x1 = ∑ x ∈ X.w.support with z < x ∧ x ≤ x1, X.w x * x := by
    unfold Mr
    rw [sub_eq_iff_eq_add]
    simp only [Finset.sum_filter]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h1 : z < x <;> by_cases h2 : x ≤ x1
    · simp [h1, h2]
    · simp [h1, h2, not_le.1 h2]
    · simp [h1, h2, not_lt.2 h2]
    · exact absurd (lt_of_le_of_lt h (not_le.1 h2)) h1
  rw [this, Finset.sum_mul]
  exact Finset.sum_le_sum fun x hx =>
    mul_le_mul_of_nonneg_left (Finset.mem_filter.1 hx).2.1.le (X.nonneg x)

lemma Mr_anti {x y : ℝ} (h : x ≤ y) : Mr X y ≤ Mr X x := by
  unfold Mr
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => ?_) fun a ha _ =>
    mul_nonneg (X.nonneg a) (x_nonneg X (Finset.mem_filter.1 ha).1)
  rw [Finset.mem_filter] at ha ⊢
  exact ⟨ha.1, lt_of_le_of_lt h ha.2⟩

lemma Gr_anti {x y : ℝ} (h : x ≤ y) : Gr X y ≤ Gr X x := by
  unfold Gr
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => ?_) fun a ha _ => X.nonneg a
  rw [Finset.mem_filter] at ha ⊢
  exact ⟨ha.1, lt_of_le_of_lt h ha.2⟩

lemma Mr_nonneg (x : ℝ) : 0 ≤ Mr X x :=
  Finset.sum_nonneg fun a ha => mul_nonneg (X.nonneg a) (x_nonneg X (Finset.mem_filter.1 ha).1)

lemma Gr_nonneg (x : ℝ) : 0 ≤ Gr X x := Finset.sum_nonneg fun a _ => X.nonneg a

lemma mean_eq : mean X = ∑ y ∈ X.w.support, X.w y * y :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma mean_nonneg' : 0 ≤ mean X := by
  rw [mean_eq]
  exact Finset.sum_nonneg fun a ha => mul_nonneg (X.nonneg a) (x_nonneg X ha)

lemma Mr_le (x : ℝ) : Mr X x ≤ mean X := by
  rw [mean_eq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun a ha _ =>
    mul_nonneg (X.nonneg a) (x_nonneg X ha)

lemma Mr_lt {x : ℝ} (hx : x ∈ X.w.support) (h0 : 0 < x) : Mr X x < mean X := by
  rw [mean_eq]
  refine Finset.sum_lt_sum_of_subset (Finset.filter_subset _ _) hx (by simp)
    (mul_pos (w_pos X hx) h0) fun a ha _ => mul_nonneg (X.nonneg a) (x_nonneg X ha)

lemma mean_pos {x : ℝ} (hx : x ∈ X.w.support) (h0 : 0 < x) : 0 < mean X :=
  lt_of_le_of_lt (Mr_nonneg X x) (Mr_lt X hx h0)

lemma Gr_le_one (x : ℝ) : Gr X x ≤ 1 := by
  rw [← X.sum_one]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun a ha _ => X.nonneg a

lemma Gr_lt_one {x : ℝ} (hx : x ∈ X.w.support) : Gr X x < 1 := by
  rw [← X.sum_one]
  exact Finset.sum_lt_sum_of_subset (Finset.filter_subset _ _) hx (by simp)
    (w_pos X hx) fun a ha _ => X.nonneg a

/-- Markov -/
lemma markov (p : ℝ → Prop) {c : ℝ} (h : ∀ x ∈ X.w.support, p x → c ≤ x) :
    (∑ x ∈ X.w.support with p x, X.w x) * c ≤ mean X := by
  rw [mean_eq, Finset.sum_mul]
  refine (Finset.sum_le_sum fun x hx => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset p X.w.support) fun a ha _ =>
      mul_nonneg (X.nonneg a) (x_nonneg X ha))
  rw [Finset.mem_filter] at hx
  exact mul_le_mul_of_nonneg_left (h x hx.1 hx.2) (X.nonneg x)

end gap

section lists

lemma sum_filter_map {α : Type*} (l : List α) (p : α → Bool) (f : α → ℝ) :
    ((l.filter p).map f).sum = (l.map fun z => if p z then f z else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases h : p a <;> simp [List.filter_cons, h, ih]

lemma cast_sum {α : Type*} (l : List α) (f : α → ℚ) :
    (((l.map f).sum : ℚ) : ℝ) = (l.map fun z => (f z : ℝ)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

/-- expectations through a list representation -/
lemma LI {l : List (ℚ × ℚ)} {X : Law} (hl : IsListRep l X) (F : ℝ → ℝ) :
    ∑ x ∈ X.w.support, X.w x * F x = (l.map fun z => (z.2 : ℝ) * F z.1).sum := by
  have h1 : ∀ l' : List (ℚ × ℚ), ∑ x ∈ X.w.support,
      (l'.map fun z => if (z.1 : ℝ) = x then (z.2 : ℝ) else 0).sum * F x =
      (l'.map fun z => if (z.1 : ℝ) ∈ X.w.support then (z.2 : ℝ) * F z.1 else 0).sum := by
    intro l'
    induction l' with
    | nil => simp
    | cons a l' ih =>
      simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih]
      congr 1
      simp [ite_mul, Finset.sum_ite_eq]
  rw [Finset.sum_congr rfl fun x _ => by rw [hl.2 x], h1]
  congr 1
  refine List.map_congr_left fun z hz => ?_
  split_ifs with h
  · rfl
  · have h0 := hl.2 z.1
    rw [Finsupp.notMem_support_iff.1 h] at h0
    have h2 : (if (z.1 : ℝ) = z.1 then (z.2 : ℝ) else 0) ≤
        (l.map fun y => if (y.1 : ℝ) = z.1 then (y.2 : ℝ) else 0).sum := by
      refine List.single_le_sum ?_ _ (List.mem_map.2 ⟨z, hz, rfl⟩)
      intro r hr
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hr
      split_ifs
      · exact_mod_cast (hl.1 y hy).2
      · exact le_rfl
    rw [if_pos rfl, ← h0] at h2
    have h3 : (z.2 : ℝ) = 0 := le_antisymm h2 (by exact_mod_cast (hl.1 z hz).2)
    rw [h3, zero_mul]

def Pj (l : List (ℚ × ℚ)) (kq : ℚ → ℕ) (j : ℕ) : ℚ :=
  ((l.filter fun z => decide (kq z.1 = j)).map fun z => z.2).sum
def Sj (l : List (ℚ × ℚ)) (kq : ℚ → ℕ) (j : ℕ) : ℚ :=
  ((l.filter fun z => decide (kq z.1 = j)).map fun z => z.1 * z.2).sum
def outk (l : List (ℚ × ℚ)) (kq : ℚ → ℕ) (n : ℕ) : List (ℚ × ℚ) :=
  (List.range n).map fun j => (Sj l kq j / Pj l kq j, Pj l kq j)

lemma fiber (n : ℕ) (kq : ℚ → ℕ) (g : ℕ → ℝ) (l : List (ℚ × ℚ)) (h : ∀ z ∈ l, kq z.1 < n) :
    ∑ j ∈ Finset.range n, g j * (l.map fun z => if kq z.1 = j then (z.2 : ℝ) else 0).sum =
      (l.map fun z => (z.2 : ℝ) * g (kq z.1)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib]
    rw [ih fun z hz => h z (List.mem_cons_of_mem _ hz)]
    congr 1
    have := h a List.mem_cons_self
    simp [mul_ite, Finset.sum_ite_eq, this, mul_comm]

theorem outk_rep {l : List (ℚ × ℚ)} {X : Law} (hl : IsListRep l X) {key : ℝ → ℤ} {kq : ℚ → ℕ} {n : ℕ}
    (hk : ∀ z ∈ l, key z.1 = (kq z.1 : ℤ)) (hn : ∀ z ∈ l, kq z.1 < n) :
    IsListRep (outk l kq n) (cellReplace X key) := by
  have hP0 : ∀ j, 0 ≤ Pj l kq j := fun j => List.sum_nonneg fun r hr => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hr
    exact (hl.1 z (List.mem_filter.1 hz).1).2
  have hS0 : ∀ j, 0 ≤ Sj l kq j := fun j => List.sum_nonneg fun r hr => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hr
    exact mul_nonneg (hl.1 z (List.mem_filter.1 hz).1).1 (hl.1 z (List.mem_filter.1 hz).1).2
  have hP : ∀ j, (Pj l kq j : ℝ) = (l.map fun z => if kq z.1 = j then (z.2 : ℝ) else 0).sum := by
    intro j; unfold Pj; rw [cast_sum, sum_filter_map]; simp
  have hS : ∀ j, (Sj l kq j : ℝ) = (l.map fun z => if kq z.1 = j then (z.1 : ℝ) * z.2 else 0).sum := by
    intro j; unfold Sj; rw [cast_sum, sum_filter_map]; simp
  have hc : ∀ j : ℕ, cellMean X key j = (Sj l kq j : ℝ) / Pj l kq j := by
    intro j
    unfold cellMean
    have h1 := LI hl (fun x => if key x = j then x else 0)
    have h2 := LI hl (fun x => if key x = j then 1 else 0)
    simp only [mul_ite, mul_zero, mul_one, ← Finset.sum_filter] at h1 h2
    rw [Finset.sum_congr rfl fun x _ => mul_comm x _, h1, h2, hP, hS]
    congr 2
    · refine List.map_congr_left fun z hz => ?_
      rw [hk z hz]; simp only [Nat.cast_inj]; split_ifs <;> ring
    · refine List.map_congr_left fun z hz => ?_
      rw [hk z hz]; simp only [Nat.cast_inj]
  refine ⟨fun z hz => ?_, fun y => ?_⟩
  · obtain ⟨j, _, rfl⟩ := List.mem_map.1 hz
    exact ⟨div_nonneg (hS0 j) (hP0 j), hP0 j⟩
  · rw [cr_w, WW_apply, LI hl (fun x => if cm X key x = y then 1 else 0)]
    have := fiber n kq (fun j => if (Sj l kq j : ℝ) / Pj l kq j = y then 1 else 0) l hn
    have e : (l.map fun z => (z.2 : ℝ) * (if cm X key z.1 = y then 1 else 0)) =
        l.map fun z => (z.2 : ℝ) * (if (Sj l kq (kq z.1) : ℝ) / Pj l kq (kq z.1) = y then 1 else 0) := by
      refine List.map_congr_left fun z hz => ?_
      unfold cm
      rw [hk z hz, hc]
    rw [e, ← this]
    unfold outk
    rw [List.map_map]
    have e2 : ∀ f : ℕ → ℝ, ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := fun f => by
      simp [Finset.sum, Finset.range, Multiset.range]
    rw [e2]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hP]
    simp only [Function.comp, Rat.cast_div]
    split_ifs <;> simp

def Mq (l : List (ℚ × ℚ)) (x : ℚ) : ℚ := ((l.filter fun z => decide (x < z.1)).map fun z => z.1 * z.2).sum
def Gq (l : List (ℚ × ℚ)) (x : ℚ) : ℚ := ((l.filter fun z => decide (x < z.1)).map fun z => z.2).sum
def muq (l : List (ℚ × ℚ)) : ℚ := (l.map fun z => z.1 * z.2).sum

lemma Mq_cast {l : List (ℚ × ℚ)} {X : Law} (hl : IsListRep l X) (x : ℚ) : Mr X x = Mq l x := by
  have h1 := LI hl (fun y => if (x : ℝ) < y then y else 0)
  simp only [mul_ite, mul_zero, ← Finset.sum_filter] at h1
  unfold Mr Mq
  rw [h1, cast_sum, sum_filter_map]
  congr 1
  refine List.map_congr_left fun z hz => ?_
  simp only [Rat.cast_lt, decide_eq_true_eq, Rat.cast_mul]
  split_ifs <;> ring

lemma Gq_cast {l : List (ℚ × ℚ)} {X : Law} (hl : IsListRep l X) (x : ℚ) : Gr X x = Gq l x := by
  have h1 := LI hl (fun y => if (x : ℝ) < y then 1 else 0)
  simp only [mul_ite, mul_zero, mul_one, ← Finset.sum_filter] at h1
  unfold Gr Gq
  rw [h1, cast_sum, sum_filter_map]
  congr 1
  refine List.map_congr_left fun z hz => ?_
  simp only [Rat.cast_lt, decide_eq_true_eq]

lemma muq_cast {l : List (ℚ × ℚ)} {X : Law} (hl : IsListRep l X) : mean X = muq l := by
  have h1 := LI hl (fun y => y)
  unfold muq
  rw [mean_eq, h1, cast_sum]
  congr 1
  exact List.map_congr_left fun z hz => by push_cast; ring

/-- the key: number of satisfied cuts -/
noncomputable def KR (X : Law) (A B : List ℚ) (D : List (ℚ × ℚ × ℚ)) (x : ℝ) : ℤ :=
  ((A.countP (fun c : ℚ => decide ((c : ℝ) ≤ x)) + B.countP (fun c : ℚ => decide (Mr X x < (c : ℝ))) +
    D.countP (fun d => decide ((d.2.1 : ℝ) ≤ x ∨ ((d.1 : ℝ) ≤ x ∧ Gr X x < d.2.2))) : ℕ) : ℤ)

def KQ (l : List (ℚ × ℚ)) (A B : List ℚ) (D : List (ℚ × ℚ × ℚ)) (x : ℚ) : ℕ :=
  A.countP (fun c => decide (c ≤ x)) + B.countP (fun c => decide (Mq l x < c)) +
    D.countP (fun d => decide (d.2.1 ≤ x ∨ (d.1 ≤ x ∧ Gq l x < d.2.2)))

def outL (l : List (ℚ × ℚ)) (A B : List ℚ) (D : List (ℚ × ℚ × ℚ)) : List (ℚ × ℚ) :=
  outk l (KQ l A B D) (A.length + B.length + D.length + 1)

theorem outL_rep {l : List (ℚ × ℚ)} {X : Law} (hl : IsListRep l X) (A B : List ℚ)
    (D : List (ℚ × ℚ × ℚ)) : IsListRep (outL l A B D) (cellReplace X (KR X A B D)) := by
  refine outk_rep hl (fun z hz => ?_) (fun z hz => ?_)
  · unfold KR KQ
    rw [Mq_cast hl, Gq_cast hl]
    simp only [Rat.cast_le, Rat.cast_lt]
  · unfold KQ
    have h1 := List.countP_le_length (p := fun c => decide (c ≤ z.1)) (l := A)
    have h2 := List.countP_le_length (p := fun c => decide (Mq l z.1 < c)) (l := B)
    have h3 := List.countP_le_length
      (p := fun d : ℚ × ℚ × ℚ => decide (d.2.1 ≤ z.1 ∨ (d.1 ≤ z.1 ∧ Gq l z.1 < d.2.2))) (l := D)
    omega

lemma KR_card (X : Law) (A B : List ℚ) (D : List (ℚ × ℚ × ℚ)) :
    (cellReplace X (KR X A B D)).w.support.card ≤ A.length + B.length + D.length + 1 := by
  refine (cr_card X _).trans ?_
  have : X.w.support.image (KR X A B D) ⊆
      (Finset.range (A.length + B.length + D.length + 1)).image (fun n : ℕ => (n : ℤ)) := by
    intro k hk
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hk
    refine Finset.mem_image.2 ⟨_, ?_, rfl⟩
    rw [Finset.mem_range]
    have h1 := List.countP_le_length (p := fun c : ℚ => decide ((c : ℝ) ≤ x)) (l := A)
    have h2 := List.countP_le_length (p := fun c : ℚ => decide (Mr X x < (c : ℝ))) (l := B)
    have h3 := List.countP_le_length
      (p := fun d : ℚ × ℚ × ℚ => decide ((d.2.1 : ℝ) ≤ x ∨ ((d.1 : ℝ) ≤ x ∧ Gr X x < d.2.2))) (l := D)
    omega
  calc _ ≤ _ := Finset.card_le_card this
    _ ≤ _ := Finset.card_image_le
    _ = _ := Finset.card_range _

lemma countP_eq_imp {α : Type*} (l : List α) (p q : α → Bool) (h : ∀ a ∈ l, p a → q a)
    (e : l.countP q ≤ l.countP p) : ∀ a ∈ l, q a → p a := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have hm := List.countP_mono_left (l := l) (p := p) (q := q)
      fun a ha => h a (List.mem_cons_of_mem _ ha)
    have hb := h b List.mem_cons_self
    rw [List.countP_cons, List.countP_cons] at e
    intro a ha hq
    rcases List.mem_cons.1 ha with rfl | ha
    · by_contra hp
      simp [hq, hp] at e
      omega
    · refine ih (fun a ha => h a (List.mem_cons_of_mem _ ha)) ?_ a ha hq
      by_cases h1 : p b <;> by_cases h2 : q b <;> simp [h1, h2] at e hb ⊢ <;> omega

lemma KR_mono (X : Law) (A B : List ℚ) (D : List (ℚ × ℚ × ℚ)) {x y : ℝ} (h : x ≤ y) :
    KR X A B D x ≤ KR X A B D y ∧ (KR X A B D x = KR X A B D y →
      (∀ c ∈ A, (c : ℝ) ≤ y → (c : ℝ) ≤ x) ∧ (∀ c ∈ B, Mr X y < c → Mr X x < c) ∧
      ∀ d ∈ D, ((d.2.1 : ℝ) ≤ y ∨ ((d.1 : ℝ) ≤ y ∧ Gr X y < d.2.2)) →
        ((d.2.1 : ℝ) ≤ x ∨ ((d.1 : ℝ) ≤ x ∧ Gr X x < d.2.2))) := by
  have a1 : ∀ c ∈ A, decide ((c : ℝ) ≤ x) = true → decide ((c : ℝ) ≤ y) = true := by
    intro c _; simp only [decide_eq_true_eq]; intro hc; exact hc.trans h
  have a2 : ∀ c ∈ B, decide (Mr X x < c) = true → decide (Mr X y < c) = true := by
    intro c _; simp only [decide_eq_true_eq]; intro hc; exact lt_of_le_of_lt (Mr_anti X h) hc
  have a3 : ∀ d ∈ D, decide ((d.2.1 : ℝ) ≤ x ∨ ((d.1 : ℝ) ≤ x ∧ Gr X x < d.2.2)) = true →
      decide ((d.2.1 : ℝ) ≤ y ∨ ((d.1 : ℝ) ≤ y ∧ Gr X y < d.2.2)) = true := by
    intro c _; simp only [decide_eq_true_eq]
    rintro (hc | ⟨h1, h2⟩)
    · exact Or.inl (hc.trans h)
    · exact Or.inr ⟨h1.trans h, lt_of_le_of_lt (Gr_anti X h) h2⟩
  have b1 := List.countP_mono_left a1
  have b2 := List.countP_mono_left a2
  have b3 := List.countP_mono_left a3
  unfold KR
  refine ⟨by exact_mod_cast (by omega), fun e => ?_⟩
  have e' := Int.natCast_inj.1 e
  have c1 := countP_eq_imp A _ _ a1 (by omega)
  have c2 := countP_eq_imp B _ _ a2 (by omega)
  have c3 := countP_eq_imp D _ _ a3 (by omega)
  simp only [decide_eq_true_eq] at c1 c2 c3
  exact ⟨c1, c2, c3⟩

end lists

section analysis

lemma fl {m : ℕ} (hm : 0 < m) {v : ℝ} (h0 : 0 ≤ v) (h1 : v < 1) :
    ∃ j < m, (j : ℝ) / m ≤ v ∧ v < ((j : ℝ) + 1) / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨⌊v * m⌋₊, ?_, ?_, ?_⟩
  · rw [Nat.floor_lt (by positivity)]; nlinarith
  · rw [div_le_iff₀ hm']; exact Nat.floor_le (by positivity)
  · rw [lt_div_iff₀ hm']; exact Nat.lt_floor_add_one _

/-- the four regions of a straddling pair -/
theorem pair43 (X : Law) (N Q K a R V H : ℕ) (m : ℕ → ℕ) (hN : 0 < N) (hQ : 2 ≤ Q) (hQN : Q ≤ N)
    (hK : 0 < K) (ha : 0 < a) (hR : K ≤ 2 ^ R) (hm : ∀ u < R, 0 < m u ∧ K ≤ (m u) ^ 2 * 2 ^ u)
    (hV : (N : ℝ) * Q ≤ (1 + 1 / (a : ℝ)) ^ V) (hH : (Q : ℝ) + 1 ≤ (1 + (a : ℝ) / K) ^ H)
    {z x1 : ℝ} (hz : z ∈ X.w.support) (hx1 : x1 ∈ X.w.support) (hzx : z < x1)
    (hA1 : ∀ u < R, ∀ j < m u, mean X / Q / 2 ^ (u + 1) * (1 + (j : ℝ) / m u) ≤ x1 →
      mean X / Q / 2 ^ (u + 1) * (1 + (j : ℝ) / m u) ≤ z)
    (hA2 : ∀ i < V, mean X / Q * (1 + 1 / (a : ℝ)) ^ i ≤ x1 → mean X / Q * (1 + 1 / (a : ℝ)) ^ i ≤ z)
    (hA3 : ∀ u < R, ∀ j < m u, mean X * N * 2 ^ u * (1 + (j : ℝ) / m u) ≤ x1 →
      mean X * N * 2 ^ u * (1 + (j : ℝ) / m u) ≤ z)
    (hA4 : mean X * N * 2 ^ R ≤ x1 → mean X * N * 2 ^ R ≤ z)
    (hB : ∀ i < H, Mr X x1 < mean X / Q * ((1 + (a : ℝ) / K) ^ (i + 1) - 1) →
      Mr X z < mean X / Q * ((1 + (a : ℝ) / K) ^ (i + 1) - 1))
    (hD1 : ∀ u < R, ∀ j < m u, (mean X / Q / 2 ^ u ≤ x1 ∨
        (mean X / Q / 2 ^ (u + 1) ≤ x1 ∧ Gr X x1 < ((j : ℝ) + 1) / m u)) →
      (mean X / Q / 2 ^ u ≤ z ∨ (mean X / Q / 2 ^ (u + 1) ≤ z ∧ Gr X z < ((j : ℝ) + 1) / m u)))
    (hD2 : ∀ u < R, ∀ j < m u, (mean X * N * 2 ^ (u + 1) ≤ x1 ∨
        (mean X * N * 2 ^ u ≤ x1 ∧ Gr X x1 < ((j : ℝ) + 1) / m u / (N * 2 ^ u))) →
      (mean X * N * 2 ^ (u + 1) ≤ z ∨
        (mean X * N * 2 ^ u ≤ z ∧ Gr X z < ((j : ℝ) + 1) / m u / (N * 2 ^ u)))) :
    (Gr X z - Gr X x1) * (x1 - z) ≤ 1 / (K : ℝ) * (Mr X x1 + mean X / Q + z / N) ∨
      mean X * N * 2 ^ R ≤ z := by
  have z0 : 0 ≤ z := x_nonneg X hz
  have x0 : 0 < x1 := lt_of_le_of_lt z0 hzx
  have hmu : 0 < mean X := mean_pos X hx1 x0
  set μ := mean X
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hQ' : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQN' : (Q : ℝ) ≤ N := by exact_mod_cast hQN
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  set b := μ / Q with hb
  have hb0 : 0 < b := by positivity
  have hbQ : b * Q = μ := by rw [hb]; field_simp
  have hM0 := Mr_nonneg X x1
  have hp0 : 0 ≤ Gr X z - Gr X x1 := sub_nonneg.2 (Gr_anti X hzx.le)
  have hp1 : Gr X z - Gr X x1 ≤ 1 := by linarith [Gr_le_one X z, Gr_nonneg X x1]
  have hzN : 0 ≤ z / N := by positivity
  have hR' : (K : ℝ) ≤ 2 ^ R := by exact_mod_cast hR
  have hV0 : 0 < V := by
    rcases Nat.eq_zero_or_pos V with h | h
    · rw [h, pow_zero] at hV; nlinarith
    · exact h
  -- dyadic cuts below b
  have cutb : ∀ u ≤ R, b / 2 ^ u ≤ x1 → b / 2 ^ u ≤ z := by
    intro u hu h
    rcases u with _ | u
    · have := hA2 0 hV0 (by simpa using h)
      simpa using this
    · have := hA1 u hu 0 (hm u hu).1 (by simpa using h)
      simpa using this
  have cutT : ∀ u ≤ R, μ * N * 2 ^ u ≤ x1 → μ * N * 2 ^ u ≤ z := by
    intro u hu h
    rcases Nat.lt_or_eq_of_le hu with hu | rfl
    · have := hA3 u hu 0 (hm u hu).1 (by simpa using h)
      simpa using this
    · exact hA4 h
  by_cases c1 : z < b / 2 ^ R
  · left
    have hx : x1 < b / 2 ^ R := by
      by_contra hc; exact absurd (cutb R le_rfl (not_lt.1 hc)) (not_le.2 c1)
    have h1 : b / 2 ^ R ≤ b / K := div_le_div_of_nonneg_left hb0.le hK' hR'
    have h2 : (Gr X z - Gr X x1) * (x1 - z) ≤ 1 * x1 :=
      mul_le_mul hp1 (by linarith) (by linarith) zero_le_one
    have h3 : 1 / (K : ℝ) * (Mr X x1 + b + z / N) = b / K + (Mr X x1 + z / N) / K := by ring
    have h4 : 0 ≤ (Mr X x1 + z / N) / K := by positivity
    rw [h3]; linarith
  push Not at c1
  by_cases c2 : z < b
  · left
    have hex : ∃ n, b / 2 ^ n ≤ z := ⟨R, c1⟩
    set n := Nat.find hex with hn
    have hn1 : b / 2 ^ n ≤ z := Nat.find_spec hex
    have hnR : n ≤ R := Nat.find_min' hex c1
    have hn0 : n ≠ 0 := by
      intro h; rw [h] at hn1; simp at hn1; linarith
    obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    have hn2 : z < b / 2 ^ u := not_le.1 (Nat.find_min hex (m := u) (by omega))
    rw [hu] at hn1 hnR
    have huR : u < R := hnR
    obtain ⟨m0, hmK⟩ := hm u huR
    have hm0 : (0 : ℝ) < m u := by exact_mod_cast m0
    have hmK' : (K : ℝ) ≤ (m u : ℝ) ^ 2 * 2 ^ u := by exact_mod_cast hmK
    set c := b / 2 ^ (u + 1) with hc
    have hc0 : 0 < c := by positivity
    have h2c : b / 2 ^ u = 2 * c := by rw [hc, pow_succ]; field_simp
    rw [h2c] at hn2
    obtain ⟨j, hj, hj1, hj2⟩ := fl m0 (v := z / c - 1) (by rw [sub_nonneg, le_div_iff₀ hc0]; linarith)
      (by rw [sub_lt_iff_lt_add, div_lt_iff₀ hc0]; linarith)
    have e1 : c * (1 + (j : ℝ) / m u) ≤ z := by
      have : 1 + (j : ℝ) / m u ≤ z / c := by linarith
      rw [le_div_iff₀ hc0] at this; linarith
    have e2 : z < c * (1 + ((j : ℝ) + 1) / m u) := by
      have : z / c < 1 + ((j : ℝ) + 1) / m u := by linarith
      rw [div_lt_iff₀ hc0] at this; linarith
    have e3 : x1 < c * (1 + ((j : ℝ) + 1) / m u) := by
      by_contra hx
      push Not at hx
      refine absurd e2 (not_lt.2 ?_)
      rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hj) with h | h
      · have := hA1 u huR (j + 1) h (by push_cast; exact hx)
        push_cast at this; exact this
      · have h' : ((j : ℝ) + 1) = m u := by exact_mod_cast h
        rw [h', div_self hm0.ne'] at hx ⊢
        have h3 := cutb u huR.le (by rw [h2c]; linarith)
        rw [h2c] at h3; linarith
    have e4 : x1 - z ≤ c / m u := by
      have : c * (1 + ((j : ℝ) + 1) / m u) = c * (1 + (j : ℝ) / m u) + c / m u := by ring
      linarith
    obtain ⟨i, hi, hi1, hi2⟩ := fl m0 (Gr_nonneg X x1) (Gr_lt_one X hx1)
    have e5 : Gr X z < ((i : ℝ) + 1) / m u := by
      rcases hD1 u huR i hi (Or.inr ⟨by linarith, hi2⟩) with h | h
      · rw [h2c] at h; linarith
      · exact h.2
    have e6 : Gr X z - Gr X x1 ≤ 1 / m u := by
      have : ((i : ℝ) + 1) / m u = (i : ℝ) / m u + 1 / m u := by ring
      linarith
    have e7 : (Gr X z - Gr X x1) * (x1 - z) ≤ 1 / m u * (c / m u) :=
      mul_le_mul e6 e4 (by linarith) (by positivity)
    have e8 : 1 / (m u : ℝ) * (c / m u) ≤ b / K := by
      have : 1 / (m u : ℝ) * (c / m u) = b / (2 * ((m u : ℝ) ^ 2 * 2 ^ u)) := by
        rw [hc, pow_succ]; field_simp
      rw [this]
      exact div_le_div_of_nonneg_left hb0.le hK' (by linarith)
    have h3 : 1 / (K : ℝ) * (Mr X x1 + b + z / N) = b / K + (Mr X x1 + z / N) / K := by ring
    have h4 : 0 ≤ (Mr X x1 + z / N) / K := by positivity
    rw [h3]; linarith
  push Not at c2
  by_cases c3 : z < μ * N
  · left
    set r := 1 + 1 / (a : ℝ) with hr
    have hr1 : 0 < r := by positivity
    have hTV : μ * N ≤ b * r ^ V := by
      calc μ * N = b * (N * Q) := by rw [← hbQ]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hV hb0.le
    have hex : ∃ n, z < b * r ^ n := ⟨V, lt_of_lt_of_le c3 hTV⟩
    set n := Nat.find hex with hn
    have hn1 : z < b * r ^ n := Nat.find_spec hex
    have hnV : n ≤ V := Nat.find_min' hex (lt_of_lt_of_le c3 hTV)
    have hn0 : n ≠ 0 := by
      intro h; rw [h] at hn1; simp at hn1; linarith
    obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    have hn2 : b * r ^ i ≤ z := not_lt.1 (Nat.find_min hex (m := i) (by omega))
    have e3 : x1 < b * r ^ n := by
      by_contra hx
      push Not at hx
      rcases Nat.lt_or_eq_of_le hnV with h | h
      · exact absurd (hA2 n h hx) (not_le.2 hn1)
      · rw [h] at hx
        have := cutT 0 (Nat.zero_le _) (by simpa using hTV.trans hx)
        simp at this; linarith
    have e4 : x1 - z ≤ z / a := by
      rw [hi, Nat.succ_eq_add_one, pow_succ] at e3
      have h1 : b * (r ^ i * r) = b * r ^ i + b * r ^ i / a := by rw [hr]; ring
      have h2 : b * r ^ i / a ≤ z / a := div_le_div_of_nonneg_right hn2 ha'.le
      linarith
    set ρ := 1 + (a : ℝ) / K with hρ
    have hMlt : Mr X x1 < b * (ρ ^ H - 1) := by
      refine lt_of_lt_of_le (Mr_lt X hx1 x0) ?_
      calc μ = b * Q := hbQ.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hb0.le
    have hex2 : ∃ n, Mr X x1 < b * (ρ ^ n - 1) := ⟨H, hMlt⟩
    set n' := Nat.find hex2 with hn'
    have hn1' : Mr X x1 < b * (ρ ^ n' - 1) := Nat.find_spec hex2
    have hnV' : n' ≤ H := Nat.find_min' hex2 hMlt
    have hn0' : n' ≠ 0 := by
      intro h; rw [h] at hn1'; simp at hn1'; linarith
    obtain ⟨i', hi'⟩ := Nat.exists_eq_succ_of_ne_zero hn0'
    have hn2' : b * (ρ ^ i' - 1) ≤ Mr X x1 := not_lt.1 (Nat.find_min hex2 (m := i') (by omega))
    rw [hi'] at hn1' hnV'
    have e5 := hB i' hnV' hn1'
    have e6 : Mr X z - Mr X x1 ≤ a / K * (Mr X x1 + b) := by
      have h1 : b * (ρ ^ (i' + 1) - 1) = b * (ρ ^ i' - 1) + a / K * (b * (ρ ^ i' - 1) + b) := by
        rw [pow_succ, hρ]; ring
      have h2 : a / K * (b * (ρ ^ i' - 1) + b) ≤ a / K * (Mr X x1 + b) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have e7 := moment_split X hzx.le
    rw [mass_split X hzx.le] at e7
    calc (Gr X z - Gr X x1) * (x1 - z) ≤ (Gr X z - Gr X x1) * (z / a) :=
          mul_le_mul_of_nonneg_left e4 hp0
      _ = (Gr X z - Gr X x1) * z / a := by ring
      _ ≤ (a / K * (Mr X x1 + b)) / a := div_le_div_of_nonneg_right (e7.trans e6) ha'.le
      _ = 1 / K * (Mr X x1 + b) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  push Not at c3
  by_cases c4 : z < μ * N * 2 ^ R
  · left
    have hex : ∃ n, z < μ * N * 2 ^ n := ⟨R, c4⟩
    set n := Nat.find hex with hn
    have hn1 : z < μ * N * 2 ^ n := Nat.find_spec hex
    have hnR : n ≤ R := Nat.find_min' hex c4
    have hn0 : n ≠ 0 := by
      intro h; rw [h] at hn1; simp at hn1; linarith
    obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    have hn2 : μ * N * 2 ^ u ≤ z := not_lt.1 (Nat.find_min hex (m := u) (by omega))
    rw [hu, Nat.succ_eq_add_one] at hn1
    rw [hu] at hnR
    have huR : u < R := hnR
    obtain ⟨m0, hmK⟩ := hm u huR
    have hm0 : (0 : ℝ) < m u := by exact_mod_cast m0
    have hmK' : (K : ℝ) ≤ (m u : ℝ) ^ 2 * 2 ^ u := by exact_mod_cast hmK
    set c := μ * N * 2 ^ u with hc
    have hc0 : 0 < c := by positivity
    have h2c : μ * N * 2 ^ (u + 1) = 2 * c := by rw [hc, pow_succ]; ring
    rw [h2c] at hn1
    obtain ⟨j, hj, hj1, hj2⟩ := fl m0 (v := z / c - 1) (by rw [sub_nonneg, le_div_iff₀ hc0]; linarith)
      (by rw [sub_lt_iff_lt_add, div_lt_iff₀ hc0]; linarith)
    have e1 : c * (1 + (j : ℝ) / m u) ≤ z := by
      have : 1 + (j : ℝ) / m u ≤ z / c := by linarith
      rw [le_div_iff₀ hc0] at this; linarith
    have e2 : z < c * (1 + ((j : ℝ) + 1) / m u) := by
      have : z / c < 1 + ((j : ℝ) + 1) / m u := by linarith
      rw [div_lt_iff₀ hc0] at this; linarith
    have e3 : x1 < c * (1 + ((j : ℝ) + 1) / m u) := by
      by_contra hx
      push Not at hx
      refine absurd e2 (not_lt.2 ?_)
      rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hj) with h | h
      · have := hA3 u huR (j + 1) h (by push_cast; exact hx)
        push_cast at this; exact this
      · have h' : ((j : ℝ) + 1) = m u := by exact_mod_cast h
        rw [h', div_self hm0.ne'] at hx ⊢
        have h3 := cutT (u + 1) huR (by rw [h2c]; linarith)
        rw [h2c] at h3; linarith
    have e4 : x1 - z ≤ c / m u := by
      have : c * (1 + ((j : ℝ) + 1) / m u) = c * (1 + (j : ℝ) / m u) + c / m u := by ring
      linarith
    have hNu : (0 : ℝ) < N * 2 ^ u := by positivity
    have hG1 : Gr X x1 * (N * 2 ^ u) < 1 := by
      have h1 : Gr X x1 * x1 ≤ Mr X x1 := by
        unfold Gr Mr
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun y hy =>
          mul_le_mul_of_nonneg_left (Finset.mem_filter.1 hy).2.le (X.nonneg y)
      have h2 := Mr_lt X hx1 x0
      have h3 : Gr X x1 * c ≤ Gr X x1 * x1 := mul_le_mul_of_nonneg_left (by linarith) (Gr_nonneg X x1)
      have h4 : (Gr X x1 * (N * 2 ^ u)) * μ < 1 * μ := by
        calc _ = Gr X x1 * c := by rw [hc]; ring
          _ < _ := by linarith
      exact lt_of_mul_lt_mul_right h4 hmu.le
    obtain ⟨i, hi, hi1, hi2⟩ := fl m0 (mul_nonneg (Gr_nonneg X x1) hNu.le) hG1
    have e5 : Gr X z < ((i : ℝ) + 1) / m u / (N * 2 ^ u) := by
      rcases hD2 u huR i hi (Or.inr ⟨by linarith, by rwa [lt_div_iff₀ hNu]⟩) with h | h
      · rw [h2c] at h; linarith
      · exact h.2
    have hi1' : (i : ℝ) / m u / (N * 2 ^ u) ≤ Gr X x1 := by rwa [div_le_iff₀ hNu]
    have e6 : Gr X z - Gr X x1 ≤ 1 / m u / (N * 2 ^ u) := by
      have : ((i : ℝ) + 1) / m u / (N * 2 ^ u) = (i : ℝ) / m u / (N * 2 ^ u) + 1 / m u / (N * 2 ^ u) := by
        ring
      linarith
    have e7 : (Gr X z - Gr X x1) * (x1 - z) ≤ 1 / m u / (N * 2 ^ u) * (c / m u) :=
      mul_le_mul e6 e4 (by linarith) (by positivity)
    have e8 : 1 / (m u : ℝ) / (N * 2 ^ u) * (c / m u) = μ / (m u : ℝ) ^ 2 := by
      rw [hc]; field_simp
    have e9 : μ / (m u : ℝ) ^ 2 ≤ μ * 2 ^ u / K := by
      rw [div_le_div_iff₀ (by positivity) hK']
      calc μ * K ≤ μ * ((m u : ℝ) ^ 2 * 2 ^ u) := mul_le_mul_of_nonneg_left hmK' hmu.le
        _ = _ := by ring
    have e10 : μ * 2 ^ u ≤ z / N := by
      rw [le_div_iff₀ hN']; calc _ = c := by rw [hc]; ring
        _ ≤ z := hn2
    have h3 : 1 / (K : ℝ) * (Mr X x1 + b + z / N) = z / N / K + (Mr X x1 + b) / K := by ring
    have h4 : 0 ≤ (Mr X x1 + b) / K := by positivity
    have h5 : μ * 2 ^ u / K ≤ z / N / K := div_le_div_of_nonneg_right e10 hK'.le
    rw [h3]; linarith [e7, e8, e9]
  · right; exact not_lt.1 c4

end analysis
section machine
open Turing

inductive K3 | i | a | o deriving DecidableEq

instance : Fintype K3 := ⟨{.i, .a, .o}, fun x => by cases x <;> simp⟩

/-- stack alphabets -/
def G3 (A B C : Type) : K3 → Type | .i => A | .a => B | .o => C

def st {A B C : Type} (x : List A) (y : List B) (z : List C) : ∀ k, List (G3 A B C k)
  | .i => x | .a => y | .o => z

open TM2.Stmt

lemma cfg_ext {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} {l l' : Option Λ} {v v' : σ}
    {S S' : ∀ k, List (Γ k)} (h1 : l = l') (h2 : v = v') (h3 : ∀ k, S k = S' k) :
    some (⟨l, v, S⟩ : TM2.Cfg Γ Λ σ) = some ⟨l', v', S'⟩ := by
  subst h1; subst h2; rw [funext h3]

variable {A B Q : Type}

/-- annotate every letter with the state in which it is read -/
def ann (δ : Q → A → Q) : Q → List A → List (A × Q)
  | _, [] => []
  | q, x :: w => (x, q) :: ann δ (δ q x) w

/-- output of the finite transducer -/
def trd (δ : Q → A → Q) (o : Q → A → List B) (q : Q) (w : List A) : List B :=
  (ann δ q w).flatMap fun p => o p.2 p.1

abbrev Sg (A Q : Type) := Q × Option (A × Q)

/-- push the first `k` letters of the current block -/
def psh (o : Q → A → List B) (d : A × Q) (b0 : B) (q0 : Q) :
    ℕ → TM2.Stmt (G3 A (A × Q) B) Bool (Sg A Q)
  | 0 => load (fun _ => (q0, none)) (goto fun _ => true)
  | k + 1 => branch (fun v => decide (k < (o (v.2.getD d).2 (v.2.getD d).1).length))
      (push K3.o (fun v => ((o (v.2.getD d).2 (v.2.getD d).1).getD k b0 : B)) (psh o d b0 q0 k))
      (psh o d b0 q0 k)

def tProg (δ : Q → A → Q) (o : Q → A → List B) (d : A × Q) (b0 : B) (q0 : Q) (L : ℕ) :
    Bool → TM2.Stmt (G3 A (A × Q) B) Bool (Sg A Q)
  | false => pop K3.i (fun v x => (v.1, Option.map (fun y => (y, v.1)) x))
      (branch (fun v => v.2.isSome)
        (push K3.a (fun v => (v.2.getD d : A × Q))
          (load (fun v => (δ (v.2.getD d).2 (v.2.getD d).1, none)) (goto fun _ => false)))
        (load (fun _ => (q0, none)) (goto fun _ => true)))
  | true => pop K3.a (fun _ x => (q0, x)) (branch (fun v => v.2.isSome) (psh o d b0 q0 L) halt)

abbrev CfgT (A B Q : Type) := TM2.Cfg (G3 A (A × Q) B) Bool (Sg A Q)

lemma psh_run (o : Q → A → List B) (d : A × Q) (b0 : B) (q0 q1 : Q) (p : A × Q) (y : List (A × Q)) :
    ∀ (k : ℕ) (z : List B),
    some (TM2.stepAux (psh o d b0 q0 k) (q1, some p) (st ([] : List A) y z)) =
      some (⟨some true, (q0, none), st [] y ((o p.2 p.1).take k ++ z)⟩ : CfgT A B Q) := by
  intro k
  induction k with
  | zero => intro z; exact cfg_ext rfl rfl fun k => by cases k <;> rfl
  | succ k ih =>
    intro z
    by_cases h : k < (o p.2 p.1).length
    · have h1 : TM2.stepAux (psh o d b0 q0 (k + 1)) (q1, some p) (st ([] : List A) y z) =
          TM2.stepAux (psh o d b0 q0 k) (q1, some p) (st ([] : List A) y ((o p.2 p.1)[k] :: z)) := by
        have e : (Function.update (st ([] : List A) y z) K3.o
            (((o p.2 p.1).getD k b0 : B) :: z) : ∀ k, List (G3 A (A × Q) B k)) =
            st ([] : List A) y ((o p.2 p.1)[k] :: z) := by
          funext k'; cases k'
          · rfl
          · rfl
          · exact congrArg (· :: z) (by simp [List.getD, h])
        calc _ = cond (decide (k < (o p.2 p.1).length))
              (TM2.stepAux (psh o d b0 q0 k) (q1, some p) (Function.update (st ([] : List A) y z) K3.o
                (((o p.2 p.1).getD k b0 : B) :: z)))
              (TM2.stepAux (psh o d b0 q0 k) (q1, some p) (st ([] : List A) y z)) := rfl
          _ = _ := by rw [decide_eq_true h, e]; rfl
      rw [h1, ih, List.take_succ_eq_append_getElem h, List.append_assoc]
      rfl
    · have h1 : TM2.stepAux (psh o d b0 q0 (k + 1)) (q1, some p) (st ([] : List A) y z) =
          TM2.stepAux (psh o d b0 q0 k) (q1, some p) (st ([] : List A) y z) := by
        calc _ = cond (decide (k < (o p.2 p.1).length))
              (TM2.stepAux (psh o d b0 q0 k) (q1, some p) (Function.update (st ([] : List A) y z) K3.o
                (((o p.2 p.1).getD k b0 : B) :: z)))
              (TM2.stepAux (psh o d b0 q0 k) (q1, some p) (st ([] : List A) y z)) := rfl
          _ = _ := by rw [decide_eq_false h]; rfl
      rw [h1, ih, List.take_of_length_le (by omega), List.take_of_length_le (by omega)]

lemma t1 (δ : Q → A → Q) (o : Q → A → List B) (d : A × Q) (b0 : B) (q0 : Q) (L : ℕ) (x : List A) :
    ∀ (q : Q) (y : List (A × Q)),
    (flip bind (TM2.step (tProg δ o d b0 q0 L)))^[x.length + 1]
      (some (⟨some false, (q, none), st x y []⟩ : CfgT A B Q)) =
      some ⟨some true, (q0, none), st [] ((ann δ q x).reverse ++ y) []⟩ := by
  induction x with
  | nil => intro q y; exact cfg_ext rfl rfl fun k => by cases k <;> rfl
  | cons c x ih =>
    intro q y
    rw [List.length_cons, Function.iterate_succ_apply]
    have : flip bind (TM2.step (tProg δ o d b0 q0 L))
        (some (⟨some false, (q, none), st (c :: x) y []⟩ : CfgT A B Q)) =
        some ⟨some false, (δ q c, none), st x ((c, q) :: y) []⟩ :=
      cfg_ext rfl rfl fun k => by cases k <;> rfl
    rw [this, ih]; simp [ann]

lemma t2 (δ : Q → A → Q) (o : Q → A → List B) (d : A × Q) (b0 : B) (q0 : Q) (L : ℕ)
    (hL : ∀ q a, (o q a).length ≤ L) (y : List (A × Q)) : ∀ (z : List B),
    (flip bind (TM2.step (tProg δ o d b0 q0 L)))^[y.length + 1]
      (some (⟨some true, (q0, none), st [] y z⟩ : CfgT A B Q)) =
      some ⟨none, (q0, none), st [] [] ((y.reverse.flatMap fun p => o p.2 p.1) ++ z)⟩ := by
  induction y with
  | nil => intro z; exact cfg_ext rfl rfl fun k => by cases k <;> rfl
  | cons c y ih =>
    intro z
    rw [List.length_cons, Function.iterate_succ_apply]
    have : flip bind (TM2.step (tProg δ o d b0 q0 L))
        (some (⟨some true, (q0, none), st [] (c :: y) z⟩ : CfgT A B Q)) =
        some ⟨some true, (q0, none), st [] y (o c.2 c.1 ++ z)⟩ := by
      have h1 := psh_run o d b0 q0 q0 c y L z
      rw [List.take_of_length_le (hL _ _)] at h1
      rw [← h1]
      have e : (Function.update (st ([] : List A) (c :: y) z) K3.a y : ∀ k, List (G3 A (A × Q) B k)) =
          st ([] : List A) y z := by funext k; cases k <;> rfl
      rw [← e]; rfl
    rw [this, ih]; simp

def tTM [Fintype A] [Fintype Q] (δ : Q → A → Q) (o : Q → A → List B) (d : A × Q) (b0 : B) (q0 : Q)
    (L : ℕ) : FinTM2 where
  K := K3
  k₀ := .i
  k₁ := .o
  Γ := G3 A (A × Q) B
  Λ := Bool
  main := false
  σ := Sg A Q
  initialState := (q0, none)
  Γk₀Fin := inferInstanceAs (Fintype A)
  m := tProg δ o d b0 q0 L

lemma ann_length (δ : Q → A → Q) (w : List A) : ∀ q, (ann δ q w).length = w.length := by
  induction w with
  | nil => intro q; rfl
  | cons a w ih => intro q; simp [ann, ih]

/-- **a finite transducer is a linear-time `TM2`** -/
noncomputable def trd_poly [Fintype A] [Fintype Q] (δ : Q → A → Q) (o : Q → A → List B) (d : A × Q)
    (b0 : B) (q0 : Q) (L : ℕ) (hL : ∀ q a, (o q a).length ≤ L) {α : Type} (e : α → List A)
    (e' : α → List B) (he : ∀ a, trd δ o q0 (e a) = e' a) :
    TM2ComputableInPolyTime e e' (id : α → α) where
  tm := tTM δ o d b0 q0 L
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := 2 * Polynomial.X + 2
  outputsFun a :=
    { steps := ((e a).length + 1) + ((e a).length + 1)
      evals_in_steps := by
        have h0 : initList (tTM δ o d b0 q0 L) (List.map (Equiv.refl A).invFun (e a)) =
            (⟨some false, (q0, none), st (e a) [] []⟩ : CfgT A B Q) := by
          have : List.map (Equiv.refl A).invFun (e a) = e a := by simp
          unfold initList
          congr 1
          funext k; cases k
          · exact this
          · rfl
          · rfl
        have h1 : haltList (tTM δ o d b0 q0 L) (List.map (Equiv.refl B).invFun (e' a)) =
            (⟨none, (q0, none), st [] [] (e' a)⟩ : CfgT A B Q) := by
          have : List.map (Equiv.refl B).invFun (e' a) = e' a := by simp
          unfold haltList
          congr 1
          funext k; cases k
          · rfl
          · rfl
          · exact this
        have h2 := t1 δ o d b0 q0 L (e a) q0 []
        have h3 := t2 δ o d b0 q0 L hL (ann δ q0 (e a)).reverse []
        rw [List.length_reverse, ann_length, List.reverse_reverse, List.append_nil] at h3
        rw [List.append_nil] at h2
        have h4 : ((ann δ q0 (e a)).flatMap fun p => o p.2 p.1) = e' a := he a
        rw [h4] at h3
        rw [Function.iterate_add_apply]
        simp only [Option.map_some]
        refine Eq.trans ?_ (congrArg some h1.symm)
        refine Eq.trans (congrArg _ (congrArg _ (congrArg some h0))) ?_
        refine Eq.trans (congrArg _ h2) ?_
        exact h3
      steps_le_m := by simp; omega }

end machine

section codec
open OnlineCRS.Combine

lemma encNat_eq (n : ℕ) : encNat n = n.bits.map bit := by
  have h : ∀ p : PosNum, Computability.encodePosNum p = (p : ℕ).bits := by
    intro p
    induction p with
    | one => simp [Computability.encodePosNum]
    | bit0 p ih =>
      have h0 : (p : ℕ) ≠ 0 := (PosNum.cast_pos p).ne'
      rw [Computability.encodePosNum, ih, PosNum.cast_bit0, ← two_mul, Nat.bit0_bits _ h0]
    | bit1 p ih =>
      rw [Computability.encodePosNum, ih, PosNum.cast_bit1, ← two_mul, Nat.bit1_bits]
  unfold encNat
  congr 1
  unfold Computability.encodeNat
  have h2 : ∀ m : Num, Computability.encodeNum m = (m : ℕ).bits := by
    intro m
    cases m with
    | zero => simp [Computability.encodeNum]
    | pos p => exact h p
  rw [h2]; simp

def fr (w : List Bool) : List Bool := (w.flatMap fun b => [true, b]) ++ [false]
/-- sign and magnitude bits of the numerator -/
def nb (q : ℚ) : List Bool := decide (q.num < 0) :: q.num.natAbs.bits
def eR (q : ℚ) : List Bool := fr (nb q) ++ q.den.bits

lemma encRat_eq (q : ℚ) : OnlineCRS.Combine.encRat q = (nb q).map bit ++ [2] ++ q.den.bits.map bit := by
  unfold OnlineCRS.Combine.encRat encInt nb
  rw [encNat_eq, encNat_eq]; simp

/-- states of the reader: (phase, inside denominator) -/
inductive QE | s0 | n0 | d0 | pad | nx | dx | nm | dm deriving DecidableEq

instance : Fintype QE := ⟨{.s0, .n0, .d0, .pad, .nx, .dx, .nm, .dm}, fun x => by cases x <;> simp⟩

def bt (s : Fin 4) : Bool := decide (s = 1)

def δE : QE → Fin 4 → QE
  | .s0, s => if s = 3 then .pad else .n0
  | .n0, s => if s = 2 then .d0 else .n0
  | .d0, s => if s = 3 then .s0 else .d0
  | .pad, s => if s = 3 then .nx else .pad
  | .nx, s => if s = 2 then .dx else .nx
  | .dx, s => if s = 3 then .nm else .dx
  | .nm, s => if s = 2 then .dm else .nm
  | .dm, s => if s = 3 then .nx else .dm

def oE : QE → Fin 4 → List Bool
  | .s0, s => if s = 3 then [false] else [true, true, true, true, true, true, true, bt s]
  | .n0, s => if s = 2 then [true, true, true, false] else [true, true, true, true, true, true, true, bt s]
  | .d0, s => if s = 3 then [true, false] else [true, true, true, bt s]
  | .pad, s => if s = 3 then [false] else [true, true]
  | .nx, s => if s = 2 then [true, true, true, false] else [true, true, true, true, true, true, true, bt s]
  | .dx, s => if s = 3 then [true, false] else [true, true, true, bt s]
  | .nm, s => if s = 2 then [true, false] else [true, true, true, bt s]
  | .dm, s => if s = 3 then [false] else [true, bt s]

lemma trd_cons {A B Q : Type} (δ : Q → A → Q) (o : Q → A → List B) (q : Q) (a : A) (w : List A) :
    trd δ o q (a :: w) = o q a ++ trd δ o (δ q a) w := by simp [trd, ann]

lemma trd_nil {A B Q : Type} (δ : Q → A → Q) (o : Q → A → List B) (q : Q) :
    trd δ o q ([] : List A) = [] := rfl

lemma bit_ne2 (b : Bool) : bit b ≠ 2 := by cases b <;> decide
lemma bit_ne3 (b : Bool) : bit b ≠ 3 := by cases b <;> decide
lemma bt_bit (b : Bool) : bt (bit b) = b := by cases b <;> decide

/-- on a block of bits a state that loops writes blockwise -/
lemma trd_bits {q : QE} {h : Bool → List Bool} (h1 : ∀ b, δE q (bit b) = q) (h2 : ∀ b, oE q (bit b) = h b)
    (l : List Bool) (w : List (Fin 4)) :
    trd δE oE q (l.map bit ++ w) = l.flatMap h ++ trd δE oE q w := by
  induction l with
  | nil => simp
  | cons b l ih => simp [trd_cons, h1, h2, ih]

lemma fr_append (u v : List Bool) : ((u ++ v).flatMap fun b => [true, b]) =
    (u.flatMap fun b => [true, b]) ++ (v.flatMap fun b => [true, b]) := List.flatMap_append

/-- the parameter list, framed as a first component -/
def eP (ps : List ℚ) : List Bool := ps.flatMap fun q => fr (eR q)

lemma E_param (q : ℚ) (w : List (Fin 4)) :
    trd δE oE .s0 (OnlineCRS.Combine.encRat q ++ [3] ++ w) =
      ((fr (eR q)).flatMap fun b => [true, b]) ++ trd δE oE .s0 w := by
  have b1 := trd_bits (q := .n0) (h := fun b => [true, true, true, true, true, true, true, b])
    (fun b => by simp [δE, bit_ne2]) (fun b => by simp [oE, bit_ne2, bt_bit])
  have b2 := trd_bits (q := .d0) (h := fun b => [true, true, true, b])
    (fun b => by simp [δE, bit_ne3]) (fun b => by simp [oE, bit_ne3, bt_bit])
  rw [encRat_eq]
  unfold nb eR nb fr
  simp only [List.map_cons, List.cons_append, List.append_assoc, List.nil_append, trd_cons]
  have e1 : δE .s0 (bit (decide (q.num < 0))) = .n0 := by simp [δE, bit_ne3]
  have e2 : oE .s0 (bit (decide (q.num < 0))) =
    [true, true, true, true, true, true, true, decide (q.num < 0)] := by simp [oE, bit_ne3, bt_bit]
  rw [e1, e2, b1, trd_cons]
  have e3 : δE .n0 2 = .d0 := by decide
  rw [e3, b2, trd_cons]
  have e4 : δE .d0 3 = .s0 := by decide
  rw [e4]
  simp [oE, List.flatMap_append, List.flatMap_assoc]

lemma E_pair (z : ℚ × ℚ) (w : List (Fin 4)) :
    trd δE oE .nx (OnlineCRS.Combine.encRat z.1 ++ [3] ++ (OnlineCRS.Combine.encRat z.2 ++ [3] ++ w)) =
      fr (fr (eR z.1) ++ eR z.2) ++ trd δE oE .nx w := by
  have b1 := trd_bits (q := .nx) (h := fun b => [true, true, true, true, true, true, true, b])
    (fun b => by simp [δE, bit_ne2]) (fun b => by simp [oE, bit_ne2, bt_bit])
  have b2 := trd_bits (q := .dx) (h := fun b => [true, true, true, b])
    (fun b => by simp [δE, bit_ne3]) (fun b => by simp [oE, bit_ne3, bt_bit])
  have b3 := trd_bits (q := .nm) (h := fun b => [true, true, true, b])
    (fun b => by simp [δE, bit_ne2]) (fun b => by simp [oE, bit_ne2, bt_bit])
  have b4 := trd_bits (q := .dm) (h := fun b => [true, b])
    (fun b => by simp [δE, bit_ne3]) (fun b => by simp [oE, bit_ne3, bt_bit])
  rw [encRat_eq, encRat_eq]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [b1, trd_cons, show δE .nx 2 = .dx by decide, b2, trd_cons, show δE .dx 3 = .nm by decide,
    b3, trd_cons, show δE .nm 2 = .dm by decide, b4, trd_cons, show δE .dm 3 = .nx by decide]
  unfold eR fr
  simp [oE, List.flatMap_append, List.flatMap_assoc]

def eL (l : List (ℚ × ℚ)) : List Bool := l.flatMap fun z => fr (fr (eR z.1) ++ eR z.2)

/-- the word of `(parameters, pad, law)` in the library encoding -/
def eT (x : List ℚ × ℕ × List (ℚ × ℚ)) : List Bool :=
  fr (eP x.1) ++ (fr (List.replicate x.2.1 true) ++ eL x.2.2)

lemma E_run {P : Type} (params : P → List ℚ) (pad : P → ℕ) (x : P × List (ℚ × ℚ)) :
    trd δE oE .s0 (LawLocalComp.lawInputEnc params pad x) = eT (params x.1, pad x.1, x.2) := by
  have h1 : ∀ (ps : List ℚ) (w : List (Fin 4)), trd δE oE .s0 (RobustToDynamics.encListRat ps ++ w) =
      ((eP ps).flatMap fun b => [true, b]) ++ trd δE oE .s0 w := by
    intro ps w
    induction ps with
    | nil => simp [RobustToDynamics.encListRat, eP]
    | cons q ps ih =>
      have := E_param q (RobustToDynamics.encListRat ps ++ w)
      rw [ih] at this
      unfold RobustToDynamics.encListRat eP at *
      rw [List.flatMap_cons, List.flatMap_cons, List.append_assoc, this, List.flatMap_append,
        List.append_assoc]
  have h2 : ∀ (n : ℕ) (w : List (Fin 4)), trd δE oE .pad (List.replicate n 1 ++ w) =
      ((List.replicate n true).flatMap fun b => [true, b]) ++ trd δE oE .pad w := by
    intro n w
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.replicate_succ, List.cons_append, trd_cons, show δE .pad 1 = .pad by decide, ih,
        show oE .pad 1 = [true, true] by decide, List.replicate_succ]
      simp
  have h3 : ∀ l : List (ℚ × ℚ), trd δE oE .nx (LawLocalComp.encPairs l) = eL l := by
    intro l
    induction l with
    | nil => rfl
    | cons z l ih =>
      have e : LawLocalComp.encPairs (z :: l) =
          OnlineCRS.Combine.encRat z.1 ++ [3] ++ (OnlineCRS.Combine.encRat z.2 ++ [3] ++
            LawLocalComp.encPairs l) := by
        simp [LawLocalComp.encPairs, RobustToDynamics.encListRat]
      rw [e, E_pair, ih]; rfl
  unfold LawLocalComp.lawInputEnc eT
  simp only [List.append_assoc]
  have h4 : ∀ w, trd δE oE .s0 ([3] ++ w) = [false] ++ trd δE oE .pad w := fun w => by
    rw [List.singleton_append, trd_cons, show δE .s0 3 = .pad by decide,
      show oE .s0 3 = [false] by decide]
  have h5 : ∀ w, trd δE oE .pad ([3] ++ w) = [false] ++ trd δE oE .nx w := fun w => by
    rw [List.singleton_append, trd_cons, show δE .pad 3 = .nx by decide,
      show oE .pad 3 = [false] by decide]
  rw [h1, h4, h2, h5, h3]
  simp [fr]

/-- states of the writer: `x`/`m`, position within the numerator or denominator, frame position -/
abbrev QD := Bool × Fin 3 × Fin 4

/-- payload bit: part `0` expects a tag, `1` a numerator bit, `2` a denominator bit -/
def pl (p : Fin 3) (c : Bool) : Fin 3 := if p = 0 then (if c then 1 else 2) else if p = 1 then 0 else 2
def po (p : Fin 3) (c : Bool) : List (Fin 4) :=
  if p = 0 then (if c then [] else [2]) else [bit c]

def δD : QD → Bool → QD
  | (false, p, r), c =>
    if r = 0 then (false, p, 1) else if r = 1 then (if c then (false, p, 2) else (true, 0, 0))
    else if r = 2 then (false, p, 3) else (false, pl p c, 0)
  | (true, p, r), c =>
    if r = 0 then (if c then (true, p, 1) else (false, 0, 0)) else (true, pl p c, 0)

def oD : QD → Bool → List (Fin 4)
  | (false, p, r), c =>
    if r = 0 then [] else if r = 1 then (if c then [] else [3])
    else if r = 2 then [] else po p c
  | (true, p, r), c =>
    if r = 0 then (if c then [] else [3]) else po p c

lemma D_x (c : Bool) (p : Fin 3) (w : List Bool) :
    trd δD oD (false, p, 0) (true :: true :: true :: c :: w) =
      po p c ++ trd δD oD (false, pl p c, 0) w := by
  simp only [trd_cons]
  simp [δD, oD]

lemma D_m (c : Bool) (p : Fin 3) (w : List Bool) :
    trd δD oD (true, p, 0) (true :: c :: w) = po p c ++ trd δD oD (true, pl p c, 0) w := by
  simp only [trd_cons]
  simp [δD, oD]

/-- reading the payload of one rational -/
def T1 (b : Bool) (c : Bool) : List Bool := if b then [true, c] else [true, true, true, c]

lemma D_c (b c : Bool) (p : Fin 3) (w : List Bool) :
    trd δD oD (b, p, 0) (T1 b c ++ w) = po p c ++ trd δD oD (b, pl p c, 0) w := by
  cases b
  · exact D_x c p w
  · exact D_m c p w

lemma D_rat (b : Bool) (q : ℚ) (w : List Bool) :
    trd δD oD (b, 0, 0) ((eR q).flatMap (T1 b) ++ w) =
      OnlineCRS.Combine.encRat q ++ trd δD oD (b, 2, 0) w := by
  have h1 : ∀ (l : List Bool) (w : List Bool), trd δD oD (b, 0, 0)
      ((l.flatMap fun c => [true, c]).flatMap (T1 b) ++ w) = l.map bit ++ trd δD oD (b, 0, 0) w := by
    intro l w
    induction l with
    | nil => simp
    | cons c l ih =>
      simp only [List.flatMap_cons, List.flatMap_append, List.append_assoc, List.flatMap_nil,
        List.nil_append, List.map_cons]
      rw [D_c, show pl 0 true = 1 by decide, D_c, show ∀ c, pl 1 c = 0 by decide, ih]
      simp [po]
  have h2 : ∀ (l : List Bool) (w : List Bool), trd δD oD (b, 2, 0)
      (l.flatMap (T1 b) ++ w) = l.map bit ++ trd δD oD (b, 2, 0) w := by
    intro l w
    induction l with
    | nil => simp
    | cons c l ih =>
      simp only [List.flatMap_cons, List.append_assoc, List.map_cons]
      rw [D_c, show ∀ c, pl 2 c = 2 by decide, ih]
      simp [po]
  rw [encRat_eq]
  unfold eR fr
  simp only [List.flatMap_append, List.append_assoc]
  rw [h1, List.flatMap_cons, List.flatMap_nil, List.append_nil, D_c, show pl 0 false = 2 by decide, h2]
  simp [po]

lemma D_run (l : List (ℚ × ℚ)) : trd δD oD (false, 0, 0) (eL l) = LawLocalComp.encPairs l := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    have e : LawLocalComp.encPairs (z :: l) =
        OnlineCRS.Combine.encRat z.1 ++ [3] ++ (OnlineCRS.Combine.encRat z.2 ++ [3] ++
          LawLocalComp.encPairs l) := by
      simp [LawLocalComp.encPairs, RobustToDynamics.encListRat]
    have e2 : eL (z :: l) = (eR z.1).flatMap (T1 false) ++ (true :: false ::
        ((eR z.2).flatMap (T1 true) ++ (false :: eL l))) := by
      have t1 : T1 false = fun c => [true, true, true, c] := by funext c; rfl
      have t2 : T1 true = fun c => [true, c] := by funext c; rfl
      rw [t1, t2]
      simp [eL, fr, List.flatMap_append, List.flatMap_assoc]
    rw [e, e2, D_rat, trd_cons, trd_cons]
    have e3 : δD (δD (false, 2, 0) true) false = (true, 0, 0) := by decide
    have e4 : oD (δD (false, 2, 0) true) false = [3] := by decide
    have e5 : oD (false, 2, 0) true = [] := by decide
    rw [e3, e4, e5, D_rat, trd_cons, show δD (true, 2, 0) false = (false, 0, 0) by decide,
      show oD (true, 2, 0) false = [3] by decide, ih]
    simp

noncomputable def E_poly {P : Type} (params : P → List ℚ) (pad : P → ℕ) :
    Turing.TM2ComputableInPolyTime (LawLocalComp.lawInputEnc params pad)
      (fun x => eT (params x.1, pad x.1, x.2)) (id : P × List (ℚ × ℚ) → _) :=
  trd_poly δE oE (0, .s0) false .s0 8 (by decide) _ _ (E_run params pad)

noncomputable def D_poly : Turing.TM2ComputableInPolyTime eL LawLocalComp.encPairs
    (id : List (ℚ × ℚ) → _) :=
  trd_poly δD oD (false, (false, 0, 0)) 0 (false, 0, 0) 2 (by decide) _ _ D_run

end codec
section poly
open Turing.MultiTapeTM

abbrev PT {α β : Type} (f : α → β) (e : α ↪ List Bool) (e' : β ↪ List Bool) : Prop :=
  ComputableInPolyTime f e e'

abbrev rE : ℚ ↪ List Bool := Encoding.encRat
abbrev eLaw : List (ℚ × ℚ) ↪ List Bool := encList (encPair rE rE)
abbrev eIn : List ℚ × ℕ × List (ℚ × ℚ) ↪ List Bool := encPair (encList rE) (encPair encUnary eLaw)
abbrev ePar : List ℚ × ℕ × ℚ ↪ List Bool := encPair (encList rE) (encPair encUnary rE)
abbrev e3 : ℚ × ℚ × ℚ ↪ List Bool := encPair rE (encPair rE rE)

lemma fr_eq (w : List Bool) : fr w = frame w := by
  induction w with
  | nil => rfl
  | cons b w ih => rw [frame_cons, ← ih]; simp [fr]

lemma rE_eq (q : ℚ) : rE q = eR q := by
  have : rE q = frame (decide (q.num < 0) :: q.num.natAbs.bits) ++ q.den.bits := by
    rw [← fr_eq]; rfl
  rw [this, ← fr_eq]; rfl

lemma eL_eq (l : List (ℚ × ℚ)) : eLaw l = eL l := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    rw [encList_cons, ih, encPair_apply, rE_eq, rE_eq, ← fr_eq, ← fr_eq]; rfl

lemma eT_eq (x : List ℚ × ℕ × List (ℚ × ℚ)) : eIn x = eT x := by
  have h : ∀ ps : List ℚ, encList rE ps = eP ps := by
    intro ps
    induction ps with
    | nil => rfl
    | cons z l ih => rw [encList_cons, ih, rE_eq, ← fr_eq]; rfl
  rw [encPair_apply, encPair_apply, h, eL_eq, encUnary_apply, ← fr_eq, ← fr_eq]; rfl

theorem poly_bridge {P : Type} (params : P → List ℚ) (pad : P → ℕ)
    (f : P × List (ℚ × ℚ) → List (ℚ × ℚ)) (F : List ℚ × ℕ × List (ℚ × ℚ) → List (ℚ × ℚ))
    (hF : PT F eIn eLaw) (h : ∀ x, F (params x.1, pad x.1, x.2) = f x) :
    Nonempty (Turing.TM2ComputableInPolyTime (LawLocalComp.lawInputEnc params pad)
      LawLocalComp.encPairs f) := by
  obtain ⟨g⟩ := Turing.MultiTapeTM.computableInPolyTime_to_tm2 hF
  have g' : Turing.TM2ComputableInPolyTime
      (fun x : P × List (ℚ × ℚ) => eT (params x.1, pad x.1, x.2)) eL f :=
    { g with
      outputsFun := fun a => by
        have := g.outputsFun (params a.1, pad a.1, a.2)
        rw [h a, eT_eq, eL_eq] at this
        exact this }
  obtain ⟨g1⟩ := Turing.TM2ComputableInPolyTime.comp_of_polytime (E_poly params pad) g'
  obtain ⟨g2⟩ := Turing.TM2ComputableInPolyTime.comp_of_polytime g1 D_poly
  exact ⟨g2⟩

open ComputableInPolyTime

variable {γ : Type} {e : γ ↪ List Bool}

lemma pt_pow {f : γ → ℚ} {n : γ → ℕ} (hf : PT f e rE) (hn : PT n e encUnary) :
    PT (fun x => f x ^ n x) e rE := by
  have h1 : PT (fun x => (f x).num ^ n x) e encIntBin :=
    .of_tidy (ComputableTidilyInPolyTime.intBin_pow' (rat_num' hf).tidy hn.tidy)
  have h2 : PT (fun x => (f x).den ^ n x) e encNat := binary_pow' (rat_den' hf) hn
  refine rat_of_numDen (h1.prod h2) fun x => ?_
  rw [Rat.num_pow, Rat.den_pow]

lemma pt_cast {n : γ → ℕ} (hn : PT n e encUnary) : PT (fun x => (n x : ℚ)) e rE :=
  rat_natCast' (unary_to_binary.comp hn)

lemma pt_ueq {m n : γ → ℕ} (hm : PT m e encUnary) (hn : PT n e encUnary) :
    PT (fun x => decide (m x = n x)) e encBool := by
  have h := decide_and (unary_le' hm hn) (unary_le' hn hm)
  refine h.of_enc_eq fun x => congrArg encBool ?_
  rw [decide_eq_decide]; omega

lemma pt_uadd {m n : γ → ℕ} (hm : PT m e encUnary) (hn : PT n e encUnary) :
    PT (fun x => m x + n x) e encUnary :=
  ComputableInPolyTime.unary_add.comp (hm.prod hn)

lemma pt_umul {m n : γ → ℕ} (hm : PT m e encUnary) (hn : PT n e encUnary) :
    PT (fun x => m x * n x) e encUnary :=
  (ComputableTidilyInPolyTime.unary_mul.computableInPolyTime).comp (hm.prod hn)

lemma pt_map {α β : Type} {eA : α ↪ List Bool} {eB : β ↪ List Bool} {l : γ → List α}
    {f : γ → α → β} (hl : PT l e (encList eA))
    (hf : PT (fun p : γ × α => f p.1 p.2) (encPair e eA) eB) :
    PT (fun x => (l x).map (f x)) e (encList eB) :=
  .of_tidy (ComputableTidilyInPolyTime.mapWithInput hl.tidy hf.tidy)

lemma pt_app {α : Type} {eA : α ↪ List Bool} {l l' : γ → List α} (hl : PT l e (encList eA))
    (hl' : PT l' e (encList eA)) : PT (fun x => l x ++ l' x) e (encList eA) :=
  .of_tidy (ComputableTidilyInPolyTime.listAppend' hl.tidy hl'.tidy)

/-- filtered sums over the law -/
lemma pt_sf {l : γ → List (ℚ × ℚ)} {test : γ → ℚ × ℚ → Bool} {F : ℚ × ℚ → ℚ} (hl : PT l e eLaw)
    (ht : PT (fun p : γ × (ℚ × ℚ) => test p.1 p.2) (encPair e (encPair rE rE)) encBool)
    (hF : PT F (encPair rE rE) rE) :
    PT (fun x => (((l x).filter (test x)).map F).sum) e rE :=
  rat_sum' (pt_map (f := fun _ z => F z) (filterWithInput hl ht) (hF.comp (snd _ _)))

lemma pt_F1 : PT (fun z : ℚ × ℚ => z.1 * z.2) (encPair rE rE) rE := rat_mul' (fst _ _) (snd _ _)

lemma pt_Mq {l : γ → List (ℚ × ℚ)} {x : γ → ℚ} (hl : PT l e eLaw) (hx : PT x e rE) :
    PT (fun a => Mq (l a) (x a)) e rE :=
  pt_sf (test := fun a z => decide (x a < z.1)) hl
    (rat_lt' (hx.comp (fst _ _)) (snd _ _).fst') pt_F1

lemma pt_Gq {l : γ → List (ℚ × ℚ)} {x : γ → ℚ} (hl : PT l e eLaw) (hx : PT x e rE) :
    PT (fun a => Gq (l a) (x a)) e rE :=
  pt_sf (test := fun a z => decide (x a < z.1)) hl
    (rat_lt' (hx.comp (fst _ _)) (snd _ _).fst') (snd _ _)

lemma pt_muq {l : γ → List (ℚ × ℚ)} (hl : PT l e eLaw) : PT (fun a => muq (l a)) e rE :=
  rat_sum' (pt_map (f := fun _ z => z.1 * z.2) hl (pt_F1.comp (snd _ _)))

lemma pt_or {p q : γ → Prop} [∀ x, Decidable (p x)] [∀ x, Decidable (q x)]
    (hp : PT (fun x => decide (p x)) e encBool) (hq : PT (fun x => decide (q x)) e encBool) :
    PT (fun x => decide (p x ∨ q x)) e encBool := by
  refine (ComputableInPolyTime.bool_or.comp (hp.prod hq)).of_enc_eq fun x => congrArg encBool ?_
  exact Bool.decide_or _ _

lemma pt_KQ {l : γ → List (ℚ × ℚ)} {A B : γ → List ℚ} {D : γ → List (ℚ × ℚ × ℚ)} {x : γ → ℚ}
    (hl : PT l e eLaw) (hA : PT A e (encList rE)) (hB : PT B e (encList rE))
    (hD : PT D e (encList e3)) (hx : PT x e rE) :
    PT (fun a => KQ (l a) (A a) (B a) (D a) (x a)) e encUnary := by
  have hM := pt_Mq hl hx
  have hG := pt_Gq hl hx
  have h1 : PT (fun a => (A a).countP fun c => decide (c ≤ x a)) e encUnary :=
    countPWithInput (test := fun a c => decide (c ≤ x a)) hA (rat_le' (snd _ _) (hx.comp (fst _ _)))
  have h2 : PT (fun a => (B a).countP fun c => decide (Mq (l a) (x a) < c)) e encUnary :=
    countPWithInput (test := fun a c => decide (Mq (l a) (x a) < c)) hB
      (rat_lt' (hM.comp (fst _ _)) (snd _ _))
  have h3 : PT (fun a => (D a).countP fun d =>
      decide (d.2.1 ≤ x a ∨ (d.1 ≤ x a ∧ Gq (l a) (x a) < d.2.2))) e encUnary := by
    refine countPWithInput (test := fun a d =>
      decide (d.2.1 ≤ x a ∨ (d.1 ≤ x a ∧ Gq (l a) (x a) < d.2.2))) hD ?_
    have d2 : PT (fun p : γ × (ℚ × ℚ × ℚ) => p.2.2) (encPair e e3) (encPair rE rE) := (snd _ _).snd'
    refine pt_or (rat_le' d2.fst' (hx.comp (fst _ _))) (decide_and ?_ ?_)
    · exact rat_le' (snd _ _).fst' (hx.comp (fst _ _))
    · exact rat_lt' (hG.comp (fst _ _)) d2.snd'
  exact pt_uadd (pt_uadd h1 h2) h3

lemma pt_len {α : Type} {eA : α ↪ List Bool} {l : γ → List α} (hl : PT l e (encList eA)) :
    PT (fun a => (l a).length) e encUnary := (length_list eA).comp hl

lemma pt_outL {l : γ → List (ℚ × ℚ)} {A B : γ → List ℚ} {D : γ → List (ℚ × ℚ × ℚ)}
    (hl : PT l e eLaw) (hA : PT A e (encList rE)) (hB : PT B e (encList rE))
    (hD : PT D e (encList e3)) :
    PT (fun a => outL (l a) (A a) (B a) (D a)) e eLaw := by
  have hn : PT (fun a => (A a).length + (B a).length + (D a).length + 1) e encUnary :=
    pt_uadd (pt_uadd (pt_uadd (pt_len hA) (pt_len hB)) (pt_len hD)) (const 1)
  have ht : PT (fun p : (γ × ℕ) × (ℚ × ℚ) =>
      decide (KQ (l p.1.1) (A p.1.1) (B p.1.1) (D p.1.1) p.2.1 = p.1.2))
      (encPair (encPair e encUnary) (encPair rE rE)) encBool := by
    have g : PT (fun p : (γ × ℕ) × (ℚ × ℚ) => p.1.1)
      (encPair (encPair e encUnary) (encPair rE rE)) e := (fst _ _).fst'
    exact pt_ueq (pt_KQ (hl.comp g) (hA.comp g) (hB.comp g) (hD.comp g) (snd _ _).fst') (fst _ _).snd'
  have hl' : PT (fun p : γ × ℕ => l p.1) (encPair e encUnary) eLaw := hl.comp (fst _ _)
  have hP : PT (fun p : γ × ℕ => Pj (l p.1) (KQ (l p.1) (A p.1) (B p.1) (D p.1)) p.2)
      (encPair e encUnary) rE :=
    pt_sf (test := fun (p : γ × ℕ) z =>
      decide (KQ (l p.1) (A p.1) (B p.1) (D p.1) z.1 = p.2)) hl' ht (snd _ _)
  have hS : PT (fun p : γ × ℕ => Sj (l p.1) (KQ (l p.1) (A p.1) (B p.1) (D p.1)) p.2)
      (encPair e encUnary) rE :=
    pt_sf (test := fun (p : γ × ℕ) z =>
      decide (KQ (l p.1) (A p.1) (B p.1) (D p.1) z.1 = p.2)) hl' ht pt_F1
  exact pt_map (f := fun a j => (Sj (l a) (KQ (l a) (A a) (B a) (D a)) j /
      Pj (l a) (KQ (l a) (A a) (B a) (D a)) j, Pj (l a) (KQ (l a) (A a) (B a) (D a)) j))
    (unary_range' hn) ((rat_div' hS hP).prod hP)

end poly

section lawmap
open Turing.MultiTapeTM ComputableInPolyTime

/-- the mean as a rational number -/
noncomputable def mq (X : Law) : ℚ := if h : ∃ q : ℚ, (q : ℝ) = mean X then h.choose else 0

lemma mq_eq {l : List (ℚ × ℚ)} {X : Law} (hl : IsListRep l X) : mq X = muq l := by
  have h : ∃ q : ℚ, (q : ℝ) = mean X := ⟨muq l, (muq_cast hl).symm⟩
  unfold mq
  rw [dif_pos h]
  exact_mod_cast h.choose_spec.trans (muq_cast hl)

lemma mq_cast {X : Law} (hX : IsRatLaw X) : (mq X : ℝ) = mean X := by
  have h : ∃ q : ℚ, (q : ℝ) = mean X := by
    have : mean X ∈ (Rat.castHom ℝ).fieldRange := by
      refine sum_mem fun x hx => mul_mem ?_ ?_
      · obtain ⟨q, hq⟩ := (hX x hx).1; exact ⟨q, hq⟩
      · obtain ⟨q, hq⟩ := (hX x hx).2; exact ⟨q, hq⟩
    obtain ⟨q, hq⟩ := this; exact ⟨q, hq⟩
  unfold mq
  rw [dif_pos h]
  exact h.choose_spec

/-- the law map given by cut lists -/
noncomputable def cutMap (A B : List ℚ × ℕ × ℚ → List ℚ) (D : List ℚ × ℕ × ℚ → List (ℚ × ℚ × ℚ))
    (y : List ℚ × ℕ) (X : Law) : Law :=
  cellReplace X (KR X (A (y.1, y.2, mq X)) (B (y.1, y.2, mq X)) (D (y.1, y.2, mq X)))

theorem cutMap_poly {P : Type} (params : P → List ℚ) (pad : P → ℕ) (cls : Law → Prop)
    {A B : List ℚ × ℕ × ℚ → List ℚ} {D : List ℚ × ℕ × ℚ → List (ℚ × ℚ × ℚ)}
    (hA : PT A ePar (encList rE)) (hB : PT B ePar (encList rE)) (hD : PT D ePar (encList e3)) :
    PolyLawMap params pad cls (fun p X => cutMap A B D (params p, pad p) X) := by
  refine ⟨fun x => outL x.2 (A (params x.1, pad x.1, muq x.2)) (B (params x.1, pad x.1, muq x.2))
    (D (params x.1, pad x.1, muq x.2)), ?_, ?_⟩
  · have hl : PT (fun y : List ℚ × ℕ × List (ℚ × ℚ) => y.2.2) eIn eLaw := (snd _ _).snd'
    have hy : PT (fun y : List ℚ × ℕ × List (ℚ × ℚ) => (y.1, y.2.1, muq y.2.2)) eIn ePar :=
      (fst _ _).prod ((snd _ _).fst'.prod (pt_muq hl))
    exact poly_bridge params pad _
      (fun y => outL y.2.2 (A (y.1, y.2.1, muq y.2.2)) (B (y.1, y.2.1, muq y.2.2))
        (D (y.1, y.2.1, muq y.2.2)))
      (pt_outL hl (hA.comp hy) (hB.comp hy) (hD.comp hy)) fun x => rfl
  · intro p l X _ hl
    have := outL_rep hl (A (params p, pad p, muq l)) (B (params p, pad p, muq l))
      (D (params p, pad p, muq l))
    show IsListRep _ (cellReplace X (KR X (A (params p, pad p, mq X)) (B (params p, pad p, mq X))
      (D (params p, pad p, mq X))))
    rw [mq_eq hl]
    exact this

end lawmap
section params43
open Turing.MultiTapeTM ComputableInPolyTime

lemma seg (p : ℕ → Prop) [DecidablePred p] (n : ℕ) (hd : ∀ i j, i ≤ j → p j → p i) (hn : ¬ p n) :
    ∃ m, (List.range n).filter (fun i => decide (p i)) = List.range m ∧ ¬ p m ∧ ∀ j < m, p j := by
  have hex : ∃ m, ¬ p m := ⟨n, hn⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex, fun j hj => not_not.1 (Nat.find_min hex hj)⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.find_min' hex hn)
  have h1 : (List.range (Nat.find hex)).filter (fun i => decide (p i)) = List.range (Nat.find hex) := by
    rw [List.filter_eq_self]
    intro a ha
    exact decide_eq_true (not_not.1 (Nat.find_min hex (List.mem_range.1 ha)))
  have h2 : ((List.range k).map (Nat.find hex + ·)).filter (fun i => decide (p i)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro a ha
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 ha
    simp only [decide_eq_true_eq]
    exact fun h => Nat.find_spec hex (hd _ _ (Nat.le_add_right _ _) h)
  conv_lhs => rw [hk, List.range_add, List.filter_append, h1, h2, List.append_nil]

lemma le_pow_ceil {r y : ℝ} (hr : 1 < r) (hy : 0 < y) : y ≤ r ^ ⌈Real.log y / Real.log r⌉₊ := by
  have hl : 0 < Real.log r := Real.log_pos hr
  have h1 := Nat.le_ceil (Real.log y / Real.log r)
  rw [div_le_iff₀ hl, ← Real.log_pow] at h1
  exact (Real.log_le_log_iff hy (by positivity)).1 h1

def RK (K : ℕ) : List ℕ := (List.range K).filter fun u => decide ((2 : ℚ) ^ u < K)
def ms (K u : ℕ) : List ℕ := (List.range K).filter fun j => decide ((j : ℚ) ^ 2 * 2 ^ u < K)
def UJ (K : ℕ) : List (ℕ × ℕ × ℕ) :=
  (RK K).flatMap fun u => (ms K u).map fun j => (u, j, (ms K u).length)

abbrev Par := List ℚ × ℕ × ℚ
def gN (x : Par) : ℚ := x.1.getD 0 0
def gQ (x : Par) : ℚ := x.1.getD 1 0
def ga (x : Par) : ℚ := x.1.getD 3 0
def sz (q : ℚ) : ℕ := q.num.natAbs.bits.length
def cV (x : Par) : List ℕ := (List.range (x.2.1 * (sz (gN x) + sz (gQ x)))).filter fun i =>
  decide ((1 + 1 / ga x) ^ i < gN x * gQ x)
def cH (x : Par) : List ℕ := (List.range (x.2.1 * (sz (gN x) + sz (gQ x)))).filter fun i =>
  decide ((1 + ga x / x.2.1) ^ i < gQ x + 1)

def A43 (x : Par) : List ℚ :=
  (UJ x.2.1).map (fun t => x.2.2 / gQ x / 2 ^ (t.1 + 1) * (1 + (t.2.1 : ℚ) / t.2.2)) ++
  ((cV x).map (fun i => x.2.2 / gQ x * (1 + 1 / ga x) ^ i) ++
  ((UJ x.2.1).map (fun t => x.2.2 * gN x * 2 ^ t.1 * (1 + (t.2.1 : ℚ) / t.2.2)) ++
  [x.2.2 * gN x * 2 ^ (RK x.2.1).length]))

def B43 (x : Par) : List ℚ :=
  (cH x).map fun i => x.2.2 / gQ x * ((1 + ga x / x.2.1) ^ (i + 1) - 1)

def D43 (x : Par) : List (ℚ × ℚ × ℚ) :=
  (UJ x.2.1).map (fun t => (x.2.2 / gQ x / 2 ^ (t.1 + 1), x.2.2 / gQ x / 2 ^ t.1,
    ((t.2.1 : ℚ) + 1) / t.2.2)) ++
  (UJ x.2.1).map (fun t => (x.2.2 * gN x * 2 ^ t.1, x.2.2 * gN x * 2 ^ (t.1 + 1),
    ((t.2.1 : ℚ) + 1) / t.2.2 / (gN x * 2 ^ t.1)))

section polys
variable {γ : Type} {e : γ ↪ List Bool}

lemma pt_RK {K : γ → ℕ} (hK : PT K e encUnary) : PT (fun a => RK (K a)) e (encList encUnary) :=
  filterWithInput (test := fun a u => decide ((2 : ℚ) ^ u < K a)) (unary_range' hK)
    (rat_lt' (rat_two_pow' (snd _ _)) (pt_cast (hK.comp (fst _ _))))

lemma pt_ms {K u : γ → ℕ} (hK : PT K e encUnary) (hu : PT u e encUnary) :
    PT (fun a => ms (K a) (u a)) e (encList encUnary) :=
  filterWithInput (test := fun a (j : ℕ) => decide ((j : ℚ) ^ 2 * 2 ^ u a < K a)) (unary_range' hK)
    (rat_lt' (rat_mul' (pt_pow (pt_cast (snd _ _)) (const 2)) (rat_two_pow' (hu.comp (fst _ _))))
      (pt_cast (hK.comp (fst _ _))))

abbrev eU3 : ℕ × ℕ × ℕ ↪ List Bool := encPair encUnary (encPair encUnary encUnary)

lemma pt_UJ {K : γ → ℕ} (hK : PT K e encUnary) : PT (fun a => UJ (K a)) e (encList eU3) := by
  have h1 : PT (fun p : γ × ℕ => ms (K p.1) p.2) (encPair e encUnary) (encList encUnary) :=
    pt_ms (hK.comp (fst _ _)) (snd _ _)
  refine flatMapWithInput (f := fun a u => (ms (K a) u).map fun j => (u, j, (ms (K a) u).length))
    (pt_RK hK) ?_
  exact pt_map (f := fun (p : γ × ℕ) j => (p.2, j, (ms (K p.1) p.2).length)) h1
    ((fst _ _).snd'.prod ((snd _ _).prod ((pt_len h1).comp (fst _ _))))

lemma pt_get {l : γ → List ℚ} (hl : PT l e (encList rE)) (i : ℕ) : PT (fun a => (l a).getD i 0) e rE :=
  listGetDWithInput hl (const i) 0

lemma pt_sz {q : γ → ℚ} (hq : PT q e rE) : PT (fun a => sz (q a)) e encUnary := by
  have h1 : PT (fun a => (q a).num.natAbs) e encNat :=
    (ComputableTidilyInPolyTime.intBin_natAbs.computableInPolyTime).comp (rat_num' hq)
  have h2 : PT (fun a => (q a).num.natAbs.bits) e encBits :=
    (ComputableTidilyInPolyTime.natBits.computableInPolyTime).comp h1
  exact length_bits_comp h2

lemma pt_c {q : ℚ} : PT (fun _ : γ => q) e rE := const q
end polys

section
variable {γ : Type} {e : γ ↪ List Bool}
lemma p_ps : PT (fun x : Par => x.1) ePar (encList rE) := fst _ _
lemma p_K : PT (fun x : Par => x.2.1) ePar encUnary := (snd _ _).fst'
lemma p_mu : PT (fun x : Par => x.2.2) ePar rE := (snd _ _).snd'
lemma p_N : PT gN ePar rE := pt_get p_ps 0
lemma p_Q : PT gQ ePar rE := pt_get p_ps 1
lemma p_a : PT ga ePar rE := pt_get p_ps 3
lemma p_bd : PT (fun x : Par => x.2.1 * (sz (gN x) + sz (gQ x))) ePar encUnary :=
  pt_umul p_K (pt_uadd (pt_sz p_N) (pt_sz p_Q))

lemma p_cV : PT cV ePar (encList encUnary) :=
  filterWithInput (test := fun x i => decide ((1 + 1 / ga x) ^ i < gN x * gQ x)) (unary_range' p_bd)
    (rat_lt' (pt_pow (rat_add' pt_c (rat_div' pt_c (p_a.comp (fst _ _)))) (snd _ _))
      (rat_mul' (p_N.comp (fst _ _)) (p_Q.comp (fst _ _))))

lemma p_cH : PT cH ePar (encList encUnary) :=
  filterWithInput (test := fun x i => decide ((1 + ga x / x.2.1) ^ i < gQ x + 1)) (unary_range' p_bd)
    (rat_lt' (pt_pow (rat_add' pt_c (rat_div' (p_a.comp (fst _ _)) (pt_cast (p_K.comp (fst _ _)))))
      (snd _ _)) (rat_add' (p_Q.comp (fst _ _)) pt_c))

lemma p_UJ : PT (fun x : Par => UJ x.2.1) ePar (encList eU3) := pt_UJ p_K

lemma p_b : PT (fun x : Par => x.2.2 / gQ x) ePar rE := rat_div' p_mu p_Q
lemma p_T : PT (fun x : Par => x.2.2 * gN x) ePar rE := rat_mul' p_mu p_N

lemma q_u : PT (fun p : Par × (ℕ × ℕ × ℕ) => p.2.1) (encPair ePar eU3) encUnary := (snd _ _).fst'
lemma q_j : PT (fun p : Par × (ℕ × ℕ × ℕ) => (p.2.2.1 : ℚ)) (encPair ePar eU3) rE :=
  pt_cast (snd _ _).snd'.fst'
lemma q_m : PT (fun p : Par × (ℕ × ℕ × ℕ) => (p.2.2.2 : ℚ)) (encPair ePar eU3) rE :=
  pt_cast (snd _ _).snd'.snd'
lemma q_2u : PT (fun p : Par × (ℕ × ℕ × ℕ) => (2 : ℚ) ^ p.2.1) (encPair ePar eU3) rE := rat_two_pow' q_u
lemma q_2u1 : PT (fun p : Par × (ℕ × ℕ × ℕ) => (2 : ℚ) ^ (p.2.1 + 1)) (encPair ePar eU3) rE :=
  rat_two_pow' (pt_uadd q_u (const 1))

theorem p_A43 : PT A43 ePar (encList rE) := by
  refine pt_app ?_ (pt_app ?_ (pt_app ?_ ?_))
  · exact pt_map (f := fun (x : Par) (t : ℕ × ℕ × ℕ) =>
      x.2.2 / gQ x / 2 ^ (t.1 + 1) * (1 + (t.2.1 : ℚ) / t.2.2)) p_UJ
      (rat_mul' (rat_div' (p_b.comp (fst _ _)) q_2u1) (rat_add' pt_c (rat_div' q_j q_m)))
  · exact pt_map (f := fun (x : Par) (i : ℕ) => x.2.2 / gQ x * (1 + 1 / ga x) ^ i) p_cV
      (rat_mul' (p_b.comp (fst _ _))
        (pt_pow (rat_add' pt_c (rat_div' pt_c (p_a.comp (fst _ _)))) (snd _ _)))
  · exact pt_map (f := fun (x : Par) (t : ℕ × ℕ × ℕ) =>
      x.2.2 * gN x * 2 ^ t.1 * (1 + (t.2.1 : ℚ) / t.2.2)) p_UJ
      (rat_mul' (rat_mul' (p_T.comp (fst _ _)) q_2u) (rat_add' pt_c (rat_div' q_j q_m)))
  · exact .of_tidy (ComputableTidilyInPolyTime.cons'
      (rat_mul' p_T (rat_two_pow' (pt_len (pt_RK p_K)))).tidy
      (const (encIn := ePar) (encOut := encList rE) []).tidy)

theorem p_B43 : PT B43 ePar (encList rE) :=
  pt_map (f := fun (x : Par) (i : ℕ) => x.2.2 / gQ x * ((1 + ga x / x.2.1) ^ (i + 1) - 1)) p_cH
    (rat_mul' (p_b.comp (fst _ _)) (rat_sub' (pt_pow (rat_add' pt_c
      (rat_div' (p_a.comp (fst _ _)) (pt_cast (p_K.comp (fst _ _)))))
        (pt_uadd (snd _ _) (const 1))) pt_c))

theorem p_D43 : PT D43 ePar (encList e3) := by
  refine pt_app ?_ ?_
  · exact pt_map (f := fun (x : Par) (t : ℕ × ℕ × ℕ) =>
      (x.2.2 / gQ x / 2 ^ (t.1 + 1), x.2.2 / gQ x / 2 ^ t.1, ((t.2.1 : ℚ) + 1) / t.2.2)) p_UJ
      ((rat_div' (p_b.comp (fst _ _)) q_2u1).prod ((rat_div' (p_b.comp (fst _ _)) q_2u).prod
        (rat_div' (rat_add' q_j pt_c) q_m)))
  · exact pt_map (f := fun (x : Par) (t : ℕ × ℕ × ℕ) =>
      (x.2.2 * gN x * 2 ^ t.1, x.2.2 * gN x * 2 ^ (t.1 + 1),
        ((t.2.1 : ℚ) + 1) / t.2.2 / (gN x * 2 ^ t.1))) p_UJ
      ((rat_mul' (p_T.comp (fst _ _)) q_2u).prod ((rat_mul' (p_T.comp (fst _ _)) q_2u1).prod
        (rat_div' (rat_div' (rat_add' q_j pt_c) q_m) (rat_mul' (p_N.comp (fst _ _)) q_2u))))
end

lemma two_le_pow {x : ℝ} {n : ℕ} (hx : 0 ≤ x) (h : 1 ≤ n * x) (s : ℕ) : (2 : ℝ) ^ s ≤ (1 + x) ^ (n * s) := by
  rw [pow_mul]
  refine pow_le_pow_left₀ zero_le_two ?_ s
  have := one_add_mul_le_pow (a := x) (by linarith) n
  linarith

lemma sz_nat (n : ℕ) : (n : ℝ) < 2 ^ sz (n : ℚ) := by
  have : sz (n : ℚ) = n.size := by unfold sz; simp [Nat.size_eq_bits_len]
  rw [this]; exact_mod_cast Nat.lt_size_self n

/-- the shape of the index lists -/
lemma shape (K : ℕ) (hK : 0 < K) : ∃ (R : ℕ) (m : ℕ → ℕ), RK K = List.range R ∧
    (∀ u < R, ms K u = List.range (m u)) ∧ K ≤ 2 ^ R ∧ (∀ u < R, 0 < m u ∧ K ≤ (m u) ^ 2 * 2 ^ u) ∧
    (UJ K).length ≤ ∑ u ∈ Finset.range (Nat.clog 2 K), ⌈Real.sqrt (K * (2 : ℝ)⁻¹ ^ u)⌉₊ := by
  obtain ⟨R, h1', h2, h3⟩ := seg (fun u => (2 : ℚ) ^ u < K) K
    (fun i j hij h => lt_of_le_of_lt (pow_le_pow_right₀ (by norm_num) hij) h)
    (by push Not; exact_mod_cast (Nat.lt_two_pow_self (n := K)).le)
  have h1 : RK K = List.range R := h1'
  have hsm : ∀ u, ∃ m, ms K u = List.range m ∧ ¬ ((m : ℚ) ^ 2 * 2 ^ u < K) ∧
      ∀ j < m, (j : ℚ) ^ 2 * 2 ^ u < K := by
    intro u
    refine seg (fun j => (j : ℚ) ^ 2 * 2 ^ u < K) K (fun i j hij h => lt_of_le_of_lt ?_ h) ?_
    · have : (i : ℚ) ≤ j := by exact_mod_cast hij
      gcongr
    · push Not
      have a1 : 1 ≤ 2 ^ u := Nat.one_le_two_pow
      have : K ≤ K ^ 2 * 2 ^ u := by nlinarith [Nat.mul_le_mul (Nat.mul_le_mul hK (le_refl K)) a1]
      exact_mod_cast this
  choose m m1 m2 m3 using hsm
  have hR : R ≤ Nat.clog 2 K := by
    by_contra hc
    push Not at hc
    have := h3 _ hc
    have h4 : K ≤ 2 ^ Nat.clog 2 K := Nat.le_pow_clog (by norm_num) K
    have h5 : (2 ^ Nat.clog 2 K : ℕ) < K := by exact_mod_cast this
    omega
  refine ⟨R, m, h1, fun u _ => m1 u, ?_, fun u hu => ⟨?_, ?_⟩, ?_⟩
  · push Not at h2; exact_mod_cast h2
  · refine Nat.pos_of_ne_zero fun h => ?_
    have := m2 u
    rw [h] at this
    simp at this; omega
  · have := m2 u
    push Not at this; exact_mod_cast this
  · have e : (UJ K).length = ∑ u ∈ Finset.range R, m u := by
      unfold UJ
      rw [List.length_flatMap, h1]
      simp only [List.length_map, m1, List.length_range]
      simp [Finset.sum, Finset.range, Multiset.range]
    rw [e]
    refine (Finset.sum_le_sum fun u _ => ?_).trans
      (Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hR))
    by_contra hc
    push Not at hc
    have h4 := m3 u _ hc
    set c := ⌈Real.sqrt (K * (2 : ℝ)⁻¹ ^ u)⌉₊
    have h5 : Real.sqrt (K * (2 : ℝ)⁻¹ ^ u) ≤ c := Nat.le_ceil _
    have h6 : (K : ℝ) * (2 : ℝ)⁻¹ ^ u ≤ (c : ℝ) ^ 2 := (Real.sqrt_le_left (by positivity)).1 h5
    have h7 : (c : ℝ) ^ 2 * 2 ^ u < K := by exact_mod_cast h4
    have h8 : (K : ℝ) * (2 : ℝ)⁻¹ ^ u * 2 ^ u = K := by
      rw [mul_assoc, ← mul_pow]; norm_num
    have h9 := mul_le_mul_of_nonneg_right h6 (show (0 : ℝ) ≤ 2 ^ u by positivity)
    rw [h8] at h9; linarith

theorem main43 (N Q K a : ℕ) (c2 : ℚ) (hQN : Q ≤ N) (hQ : 2 ≤ Q) (hK : 0 < K) (ha : 1 ≤ a) (haK : a ≤ K)
    (X : Law) (hX : IsRatLaw X) :
    let Y := cutMap A43 B43 D43 ([(N : ℚ), (Q : ℚ), c2, (a : ℚ)], K) X
    IsRatLaw Y ∧ IsCondMean X Y ∧
      (∀ t : ℝ, 0 ≤ t → 0 ≤ call X t - call Y t ∧
        call X t - call Y t ≤ (1 / (K : ℝ)) * (upperMoment Y t + mean X / Q + t / N)) ∧
      Y.w.support.card ≤
        ⌈Real.log (N * Q) / Real.log (1 + 1 / (a : ℝ))⌉₊ +
          ⌈Real.log (Q + 1) / Real.log (1 + (a : ℝ) / K)⌉₊ +
          4 * ∑ u ∈ Finset.range (Nat.clog 2 K), ⌈Real.sqrt (K * (2 : ℝ)⁻¹ ^ u)⌉₊ + 2 := by
  intro Y
  set x : Par := ([(N : ℚ), (Q : ℚ), c2, (a : ℚ)], K, mq X) with hx
  have hY : Y = cellReplace X (KR X (A43 x) (B43 x) (D43 x)) := rfl
  have eN : gN x = N := rfl
  have eQ : gQ x = Q := rfl
  have ea : ga x = a := rfl
  have eK : x.2.1 = K := rfl
  have em : x.2.2 = mq X := rfl
  have hmc := mq_cast hX
  have hN0 : 0 < N := by omega
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have haK' : (a : ℝ) ≤ K := by exact_mod_cast haK
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  obtain ⟨R, m, sR, sm, hR, hm, hUJ⟩ := shape K hK
  -- value cut indices
  have hbV : (N : ℝ) * Q ≤ (1 + 1 / (a : ℝ)) ^ (K * (sz (N : ℚ) + sz (Q : ℚ))) := by
    refine le_trans ?_ (two_le_pow (by positivity) ?_ _)
    · rw [pow_add]
      exact mul_le_mul (sz_nat N).le (sz_nat Q).le hQ'.le (by positivity)
    · rw [mul_one_div, le_div_iff₀ ha']; linarith
  have hbH : (Q : ℝ) + 1 ≤ (1 + (a : ℝ) / K) ^ (K * (sz (N : ℚ) + sz (Q : ℚ))) := by
    refine le_trans ?_ (two_le_pow (by positivity) ?_ _)
    · have h1 : Q + 1 ≤ 2 ^ sz (Q : ℚ) := by
        have := sz_nat Q; exact_mod_cast this
      have h2 : (2 : ℝ) ^ sz (Q : ℚ) ≤ 2 ^ (sz (N : ℚ) + sz (Q : ℚ)) :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _)
      exact le_trans (by exact_mod_cast h1) h2
    · rw [mul_div_cancel₀ _ hK'.ne']; exact ha1
  obtain ⟨V, v1, v2, v3⟩ := seg (fun i => (1 + 1 / (a : ℚ)) ^ i < (N : ℚ) * Q)
    (K * (sz (N : ℚ) + sz (Q : ℚ)))
    (fun i j hij h => lt_of_le_of_lt (pow_le_pow_right₀ (by
      have : (0 : ℚ) ≤ 1 / a := by positivity
      linarith) hij) h)
    (by rw [not_lt, ← Rat.cast_le (K := ℝ)]; push_cast; exact hbV)
  obtain ⟨H, h1, h2, h3⟩ := seg (fun i => (1 + (a : ℚ) / K) ^ i < (Q : ℚ) + 1)
    (K * (sz (N : ℚ) + sz (Q : ℚ)))
    (fun i j hij h => lt_of_le_of_lt (pow_le_pow_right₀ (by
      have : (0 : ℚ) ≤ a / K := by positivity
      linarith) hij) h)
    (by rw [not_lt, ← Rat.cast_le (K := ℝ)]; push_cast; exact hbH)
  have eV : cV x = List.range V := v1
  have eH : cH x = List.range H := h1
  have hV : (N : ℝ) * Q ≤ (1 + 1 / (a : ℝ)) ^ V := by
    have := (Rat.cast_le (K := ℝ)).2 (not_lt.1 v2); push_cast at this; exact this
  have hH : (Q : ℝ) + 1 ≤ (1 + (a : ℝ) / K) ^ H := by
    have := (Rat.cast_le (K := ℝ)).2 (not_lt.1 h2); push_cast at this; exact this
  have hVc : V ≤ ⌈Real.log (N * Q) / Real.log (1 + 1 / (a : ℝ))⌉₊ := by
    by_contra hc
    push Not at hc
    have a1 := v3 _ hc
    have a2 := le_pow_ceil (r := 1 + 1 / (a : ℝ)) (y := (N : ℝ) * Q)
      (by have : 0 < 1 / (a : ℝ) := by positivity
          linarith) (by positivity)
    have a3 : (1 + 1 / (a : ℝ)) ^ ⌈Real.log (N * Q) / Real.log (1 + 1 / (a : ℝ))⌉₊ < (N : ℝ) * Q := by
      have := (Rat.cast_lt (K := ℝ)).2 a1; push_cast at this; exact this
    linarith
  have hHc : H ≤ ⌈Real.log (Q + 1) / Real.log (1 + (a : ℝ) / K)⌉₊ := by
    by_contra hc
    push Not at hc
    have a1 := h3 _ hc
    have a2 := le_pow_ceil (r := 1 + (a : ℝ) / K) (y := (Q : ℝ) + 1)
      (by have : 0 < (a : ℝ) / K := by positivity
          linarith) (by positivity)
    have a3 : (1 + (a : ℝ) / K) ^ ⌈Real.log (Q + 1) / Real.log (1 + (a : ℝ) / K)⌉₊ < (Q : ℝ) + 1 := by
      have := (Rat.cast_lt (K := ℝ)).2 a1; push_cast at this; exact this
    linarith
  have mUJ : ∀ u < R, ∀ j < m u, (u, j, m u) ∈ UJ K := by
    intro u hu j hj
    unfold UJ
    rw [List.mem_flatMap]
    refine ⟨u, by rw [sR]; exact List.mem_range.2 hu, List.mem_map.2 ⟨j, ?_, ?_⟩⟩
    · rw [sm u hu]; exact List.mem_range.2 hj
    · rw [sm u hu, List.length_range]
  have hmono : ∀ y ∈ X.w.support, ∀ z ∈ X.w.support, y ≤ z →
      KR X (A43 x) (B43 x) (D43 x) y ≤ KR X (A43 x) (B43 x) (D43 x) z :=
    fun y _ z _ h => (KR_mono X _ _ _ h).1
  refine ⟨cr_rat X _ hX, cr_condMean X _, fun t ht => ⟨call_diff_nonneg X _ t, ?_⟩, ?_⟩
  · rw [hY]
    have hup : 0 ≤ upperMoment (cellReplace X (KR X (A43 x) (B43 x) (D43 x))) t := by
      unfold upperMoment
      exact Finset.sum_nonneg fun y hy => mul_nonneg ((cellReplace X (KR X (A43 x) (B43 x) (D43 x))).nonneg _)
        (x_nonneg _ (Finset.mem_filter.1 hy).1)
    have hmean := mean_nonneg' X
    refine cert X _ t hmono (by positivity) ?_
    intro z hz x1 hx1 hk hzt htx hmax
    have hzx : z < x1 := lt_of_le_of_lt hzt htx
    obtain ⟨kA, kB, kD⟩ := (KR_mono X (A43 x) (B43 x) (D43 x) hzx.le).2 hk
    have hA4 : mean X * N * 2 ^ R ≤ x1 → mean X * N * 2 ^ R ≤ z := by
      have := kA (mq X * N * 2 ^ (RK K).length) (by simp [A43, eN, eK, em])
      rw [sR, List.length_range] at this
      push_cast [hmc] at this; exact this
    have key := pair43 X N Q K a R V H m hN0 hQ hQN hK ha hR hm hV hH hz hx1 hzx
      (fun u hu j hj => by
        have := kA (mq X / Q / 2 ^ (u + 1) * (1 + (j : ℚ) / m u))
          (List.mem_append_left _ (List.mem_map.2 ⟨_, mUJ u hu j hj, rfl⟩))
        push_cast [hmc] at this; exact this)
      (fun i hi => by
        have := kA (mq X / Q * (1 + 1 / (a : ℚ)) ^ i)
          (List.mem_append_right _ (List.mem_append_left _
            (List.mem_map.2 ⟨i, by rw [eV]; exact List.mem_range.2 hi, rfl⟩)))
        push_cast [hmc] at this; exact this)
      (fun u hu j hj => by
        have := kA (mq X * N * 2 ^ u * (1 + (j : ℚ) / m u))
          (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
            (List.mem_map.2 ⟨_, mUJ u hu j hj, rfl⟩))))
        push_cast [hmc] at this; exact this)
      hA4
      (fun i hi => by
        have := kB (mq X / Q * ((1 + (a : ℚ) / K) ^ (i + 1) - 1))
          (List.mem_map.2 ⟨i, by rw [eH]; exact List.mem_range.2 hi, rfl⟩)
        push_cast [hmc] at this; exact this)
      (fun u hu j hj => by
        have := kD (mq X / Q / 2 ^ (u + 1), mq X / Q / 2 ^ u, ((j : ℚ) + 1) / m u)
          (List.mem_append_left _ (List.mem_map.2 ⟨_, mUJ u hu j hj, rfl⟩))
        push_cast [hmc] at this; exact this)
      (fun u hu j hj => by
        have := kD (mq X * N * 2 ^ u, mq X * N * 2 ^ (u + 1), ((j : ℚ) + 1) / m u / (N * 2 ^ u))
          (List.mem_append_right _ (List.mem_map.2 ⟨_, mUJ u hu j hj, rfl⟩))
        push_cast [hmc] at this; exact this)
    rcases key with key | key
    · refine (cell_b1 X _ t hzt htx hmax).trans ?_
      rw [mass_split X hzx.le]
      refine key.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have b1 := upper_ge X _ t hmono hx1 htx hmax
      have b2 : z / N ≤ t / N := div_le_div_of_nonneg_right hzt hN'.le
      linarith
    · refine (cell_b2 X _ t ht hx1).trans ?_
      have x0 : 0 < x1 := lt_of_le_of_lt (x_nonneg X hz) hzx
      have hmu : 0 < mean X := mean_pos X hx1 x0
      have hall : ∀ y ∈ X.w.support, KR X (A43 x) (B43 x) (D43 x) y =
          KR X (A43 x) (B43 x) (D43 x) x1 → mean X * N * 2 ^ R ≤ y := by
        intro y hy hyk
        rcases le_total z y with h | h
        · exact key.trans h
        · have := ((KR_mono X (A43 x) (B43 x) (D43 x) h).2 (hyk.trans hk.symm)).1
            (mq X * N * 2 ^ (RK K).length) (by simp [A43, eN, eK, em])
          rw [sR, List.length_range] at this
          push_cast [hmc] at this; exact this key
      have hM := markov X (fun y => KR X (A43 x) (B43 x) (D43 x) y =
          KR X (A43 x) (B43 x) (D43 x) x1) hall
      set p := ∑ y ∈ X.w.support with KR X (A43 x) (B43 x) (D43 x) y =
          KR X (A43 x) (B43 x) (D43 x) x1, X.w y
      have hp0 : 0 ≤ p := Finset.sum_nonneg fun y _ => X.nonneg y
      have hR' : (K : ℝ) ≤ 2 ^ R := by exact_mod_cast hR
      have hp : p * (N * K) ≤ 1 := by
        have : p * (N * K) * mean X ≤ 1 * mean X := by
          calc _ = p * (mean X * N * K) := by ring
            _ ≤ p * (mean X * N * 2 ^ R) := by gcongr
            _ ≤ _ := by rw [one_mul]; convert hM
        exact le_of_mul_le_mul_right this hmu
      have h5 : t * p ≤ 1 / K * (t / N) := by
        have : p ≤ 1 / (N * K) := by rw [le_div_iff₀ (by positivity)]; exact hp
        calc t * p ≤ t * (1 / (N * K)) := mul_le_mul_of_nonneg_left this ht
          _ = _ := by field_simp
      refine h5.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have : 0 ≤ mean X / Q := by positivity
      linarith
  · rw [hY]
    refine (KR_card X _ _ _).trans ?_
    have l1 : (A43 x).length = (UJ K).length + (V + ((UJ K).length + 1)) := by
      unfold A43; simp [eV, eK]
    have l2 : (B43 x).length = H := by unfold B43; simp [eH]
    have l3 : (D43 x).length = (UJ K).length + (UJ K).length := by unfold D43; simp [eK]
    rw [l1, l2, l3]
    omega

end params43
section ex
variable {n d : ℕ}

/-- expectation over independent coordinates -/
noncomputable def EX (X : Fin n → Law) (F : (Fin n → ℝ) → ℝ) : ℝ :=
  ∑ x ∈ Fintype.piFinset (fun j => (X j).w.support), (∏ j, (X j).w (x j)) * F x

lemma W_nonneg (X : Fin n → Law) (x : Fin n → ℝ) : 0 ≤ ∏ j, (X j).w (x j) :=
  Finset.prod_nonneg fun j _ => (X j).nonneg _

lemma EX_mono (X : Fin n → Law) {F F' : (Fin n → ℝ) → ℝ}
    (h : ∀ x, (∀ j, x j ∈ (X j).w.support) → F x ≤ F' x) : EX X F ≤ EX X F' :=
  Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h x (Fintype.mem_piFinset.1 hx)) (W_nonneg X x)

lemma EX_add (X : Fin n → Law) (F F' : (Fin n → ℝ) → ℝ) :
    EX X (fun x => F x + F' x) = EX X F + EX X F' := by
  unfold EX; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => mul_add _ _ _

lemma EX_mul (X : Fin n → Law) (c : ℝ) (F : (Fin n → ℝ) → ℝ) :
    EX X (fun x => c * F x) = c * EX X F := by
  unfold EX; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

lemma EX_sum (X : Fin n → Law) (F : Fin n → (Fin n → ℝ) → ℝ) :
    EX X (fun x => ∑ i, F i x) = ∑ i, EX X (F i) := by
  unfold EX; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _

lemma EX_one (X : Fin n → Law) (i : Fin n) (f : ℝ → ℝ) :
    EX X (fun x => f (x i)) = ∑ x ∈ (X i).w.support, (X i).w x * f x := by
  have h : ∀ x : Fin n → ℝ, (∏ j, (X j).w (x j)) * f (x i) =
      ∏ j, ((X j).w (x j) * (if j = i then f (x j) else 1)) := by
    intro x
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i (fun j => f (x j))]
    simp
  unfold EX
  rw [Finset.sum_congr rfl fun x _ => h x,
    ← Finset.prod_univ_sum (fun j => (X j).w.support) (fun j y => (X j).w y * (if j = i then f y else 1)),
    Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp [hj, (X j).sum_one]
  · simp

lemma EX_const (X : Fin n → Law) (c : ℝ) : EX X (fun _ => c) = c := by
  unfold EX
  rw [← Finset.sum_mul, ← Finset.prod_univ_sum (fun j => (X j).w.support) (fun j y => (X j).w y)]
  simp [fun j => (X j).sum_one]

lemma cm_mem (X : Law) (key : ℝ → ℤ) {x : ℝ} (hx : x ∈ X.w.support) :
    cm X key x ∈ (cellReplace X key).w.support := by
  rw [cr_w, Finsupp.mem_support_iff, WW_apply]
  have : 0 < ∑ y ∈ X.w.support, X.w y * (if cm X key y = cm X key x then (1 : ℝ) else 0) := by
    refine lt_of_lt_of_le (w_pos X hx) ?_
    have := Finset.single_le_sum (f := fun y => X.w y * (if cm X key y = cm X key x then (1 : ℝ) else 0))
      (fun y _ => mul_nonneg (X.nonneg y) (by split_ifs <;> norm_num)) hx
    simpa using this
  exact this.ne'

lemma EX_push (X : Fin n → Law) (key : Fin n → ℝ → ℤ) (F : (Fin n → ℝ) → ℝ) :
    EX (fun j => cellReplace (X j) (key j)) F = EX X (fun x => F fun j => cm (X j) (key j) (x j)) := by
  have hw : ∀ y : Fin n → ℝ, ∏ j, (cellReplace (X j) (key j)).w (y j) =
      ∑ x ∈ Fintype.piFinset (fun j => (X j).w.support),
        (∏ j, (X j).w (x j)) * (if (fun j => cm (X j) (key j) (x j)) = y then 1 else 0) := by
    intro y
    have h1 : ∀ j, (cellReplace (X j) (key j)).w (y j) =
        ∑ x ∈ (X j).w.support, (X j).w x * (if cm (X j) (key j) x = y j then 1 else 0) := fun j => by
      rw [cr_w, WW_apply]
    rw [Finset.prod_congr rfl fun j _ => h1 j,
      Finset.prod_univ_sum (fun j => (X j).w.support)
        (fun j x => (X j).w x * (if cm (X j) (key j) x = y j then 1 else 0))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_ite_zero]
    simp [funext_iff]
  unfold EX
  rw [Finset.sum_congr rfl fun y _ => by rw [hw y, Finset.sum_mul], Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_eq_single (fun j => cm (X j) (key j) (x j))]
  · simp
  · intro y _ hy; rw [if_neg (fun h => hy h.symm)]; ring
  · intro h
    exact absurd (Fintype.mem_piFinset.2 fun j => cm_mem (X j) (key j) (Fintype.mem_piFinset.1 hx j)) h

variable {g : (Fin d → ℝ) → ℝ} (hg : IsMonotoneNorm g)
include hg

lemma g_zero : g 0 = 0 := by simpa using hg.2.1 0 0
lemma g_neg (x : Fin d → ℝ) : g (-x) = g x := by simpa using hg.2.1 (-1) x
lemma g_nonneg (x : Fin d → ℝ) : 0 ≤ g x := by
  have h := hg.2.2.1 x (-x)
  rw [add_neg_cancel, g_zero hg, g_neg hg] at h; linarith
lemma g_smul {c : ℝ} (hc : 0 ≤ c) (x : Fin d → ℝ) : g (c • x) = c * g x := by
  rw [hg.2.1, abs_of_nonneg hc]
lemma g_sum {ι : Type*} (s : Finset ι) (f : ι → Fin d → ℝ) : g (∑ i ∈ s, f i) ≤ ∑ i ∈ s, g (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [g_zero hg]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hg.2.2.1 _ _).trans (by linarith)

/-- Jensen's inequality for coordinatewise conditional means -/
theorem jens (X : Fin n → Law) (a : Fin n → Fin d → ℝ) (κ : Fin n → ℝ → ℤ) (u v : Fin n → ℝ → ℝ)
    (hu : ∀ j, ∀ x ∈ (X j).w.support, ∀ y ∈ (X j).w.support, κ j x = κ j y → u j x = u j y)
    (h0 : ∀ j, ∀ x0 ∈ (X j).w.support,
      ∑ x ∈ (X j).w.support with κ j x = κ j x0, (X j).w x * (v j x - u j x) = 0) :
    EX X (fun x => g (∑ j, u j (x j) • a j)) ≤ EX X (fun x => g (∑ j, v j (x j) • a j)) := by
  unfold EX
  set S := Fintype.piFinset (fun j => (X j).w.support) with hS
  let κ' : (Fin n → ℝ) → (Fin n → ℤ) := fun x j => κ j (x j)
  rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := S.image κ') (g := κ')
      (fun x hx => Finset.mem_image_of_mem κ' hx),
    ← Finset.sum_fiberwise_of_maps_to (s := S) (t := S.image κ') (g := κ')
      (fun x hx => Finset.mem_image_of_mem κ' hx)]
  refine Finset.sum_le_sum fun c hc => ?_
  obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.1 hc
  have hx0' := Fintype.mem_piFinset.1 hx0
  have hC : S.filter (fun x => κ' x = κ' x0) =
      Fintype.piFinset (fun j => (X j).w.support.filter fun y => κ j y = κ j (x0 j)) := by
    ext x
    simp only [hS, Finset.mem_filter, Fintype.mem_piFinset, κ', funext_iff]
    exact ⟨fun h j => ⟨h.1 j, h.2 j⟩, fun h => ⟨fun j => (h j).1, fun j => (h j).2⟩⟩
  rw [hC]
  set C := Fintype.piFinset (fun j => (X j).w.support.filter fun y => κ j y = κ j (x0 j))
  have hU : ∀ x ∈ C, (∑ j, u j (x j) • a j) = ∑ j, u j (x0 j) • a j := by
    intro x hx
    refine Finset.sum_congr rfl fun j _ => ?_
    have := Finset.mem_filter.1 (Fintype.mem_piFinset.1 hx j)
    rw [hu j _ this.1 _ (hx0' j) this.2]
  have hz : ∑ x ∈ C, (∏ j, (X j).w (x j)) • ((∑ j, v j (x j) • a j) - ∑ j, u j (x j) • a j) = 0 := by
    have h1 : ∀ x : Fin n → ℝ, (∏ j, (X j).w (x j)) • ((∑ j, v j (x j) • a j) - ∑ j, u j (x j) • a j) =
        ∑ i, ((∏ j, (X j).w (x j)) * (v i (x i) - u i (x i))) • a i := by
      intro x
      rw [← Finset.sum_sub_distrib, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [← sub_smul, smul_smul]
    rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_smul]
    have h2 : ∀ x : Fin n → ℝ, (∏ j, (X j).w (x j)) * (v i (x i) - u i (x i)) =
        ∏ j, ((X j).w (x j) * (if j = i then v j (x j) - u j (x j) else 1)) := by
      intro x
      rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i (fun j => v j (x j) - u j (x j))]
      simp
    rw [Finset.sum_congr rfl fun x _ => h2 x,
      ← Finset.prod_univ_sum (fun j => (X j).w.support.filter fun y => κ j y = κ j (x0 j))
        (fun j y => (X j).w y * (if j = i then v j y - u j y else 1)),
      Finset.prod_eq_zero (Finset.mem_univ i), zero_smul]
    simp only [if_true]
    exact h0 i _ (hx0' i)
  have hP : 0 ≤ ∑ x ∈ C, ∏ j, (X j).w (x j) := Finset.sum_nonneg fun x _ => W_nonneg X x
  calc ∑ x ∈ C, (∏ j, (X j).w (x j)) * g (∑ j, u j (x j) • a j)
      = (∑ x ∈ C, ∏ j, (X j).w (x j)) * g (∑ j, u j (x0 j) • a j) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x hx => by rw [hU x hx]
    _ = g ((∑ x ∈ C, ∏ j, (X j).w (x j)) • ∑ j, u j (x0 j) • a j) := (g_smul hg hP _).symm
    _ = g (∑ x ∈ C, (∏ j, (X j).w (x j)) • ∑ j, v j (x j) • a j) := by
        congr 1
        rw [Finset.sum_smul, ← sub_eq_zero, ← neg_eq_zero, ← Finset.sum_sub_distrib,
          ← Finset.sum_neg_distrib]
        refine Eq.trans (Finset.sum_congr rfl fun x hx => ?_) hz
        rw [hU x hx, smul_sub]; abel
    _ ≤ ∑ x ∈ C, g ((∏ j, (X j).w (x j)) • ∑ j, v j (x j) • a j) := g_sum hg _ _
    _ = _ := Finset.sum_congr rfl fun x _ => g_smul hg (W_nonneg X x) _

omit hg in
lemma expNorm_eq (X : Fin n → Law) (a : Fin n → Fin d → ℝ) :
    expNorm g X a = EX X (fun x => g (∑ j, x j • a j)) := rfl

/-- the lower half of the contract -/
theorem contract_low (X : Fin n → Law) (a : Fin n → Fin d → ℝ) (key : Fin n → ℝ → ℤ) :
    expNorm g (fun j => cellReplace (X j) (key j)) a ≤ expNorm g X a := by
  rw [expNorm_eq, EX_push X key (fun x => g (∑ j, x j • a j)), expNorm_eq]
  refine jens hg X a key (fun j x => cm (X j) (key j) x) (fun j x => x)
    (fun j x _ y _ h => cm_congr (X j) (key j) h) fun j x0 hx0 => ?_
  refine Eq.trans (Finset.sum_congr rfl fun x hx => ?_) (orth_cell (X j) (key j) hx0)
  rw [cm_congr (X j) (key j) (Finset.mem_filter.1 hx).2]

/-- sums of norms of nonnegative vectors spanning a space of dimension at most `q` -/
theorem rank_sum (c : Fin n → Fin d → ℝ) (hc : ∀ j, 0 ≤ c j) (q : ℕ)
    (hq : Module.finrank ℝ (Submodule.span ℝ (Set.range c)) ≤ q) :
    ∑ j, g (c j) ≤ 2 * q * g (∑ j, c j) := by
  set V := Submodule.span ℝ (Set.range c) with hV
  set G := g (∑ j, c j)
  have hG : 0 ≤ G := g_nonneg hg _
  let cV : Fin n → V := fun j => ⟨c j, Submodule.subset_span ⟨j, rfl⟩⟩
  let sg : Bool → ℝ := fun b => if b then 1 else -1
  let U : (Fin n → Bool) → V := fun s => ∑ j, sg (s j) • cV j
  have hUg : ∀ s, g (U s : Fin d → ℝ) ≤ 2 * G := by
    intro s
    have e : ((U s : V) : Fin d → ℝ) = (∑ j, (if s j then (1 : ℝ) else 0) • c j) +
        -(∑ j, (if s j then (0 : ℝ) else 1) • c j) := by
      rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      simp only [U, Submodule.coe_sum, Submodule.coe_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← sub_smul]
      cases s j <;> simp [sg, cV]
    have hb : ∀ r : Fin n → ℝ, (∀ j, 0 ≤ r j) → (∀ j, r j ≤ 1) → g (∑ j, r j • c j) ≤ G := by
      intro r h0 h1
      refine hg.2.2.2 _ _ (Finset.sum_nonneg fun j _ => smul_nonneg (h0 j) (hc j))
        (Finset.sum_le_sum fun j _ => ?_)
      intro i
      have := hc j i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at *
      nlinarith [h1 j]
    rw [e]
    refine (hg.2.2.1 _ _).trans ?_
    rw [g_neg hg]
    have h1 := hb (fun j => if s j then 1 else 0) (fun j => by split_ifs <;> norm_num)
      (fun j => by split_ifs <;> norm_num)
    have h2 := hb (fun j => if s j then 0 else 1) (fun j => by split_ifs <;> norm_num)
      (fun j => by split_ifs <;> norm_num)
    linarith
  set k := Module.finrank ℝ V with hk
  let B : Module.Basis (Fin k) ℝ V := Module.finBasis ℝ V
  -- the signed sums span
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range U) := by
    have h1 : ∀ j, cV j ∈ Submodule.span ℝ (Set.range U) := by
      intro j
      have h2 : U (fun _ => true) - U (fun i => decide (i ≠ j)) = (2 : ℝ) • cV j := by
        simp only [U]
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
        · simp [sg]; module
        · intro i _ hi; simp [sg, hi]
        · simp
      have h3 : cV j = (2 : ℝ)⁻¹ • (U (fun _ => true) - U (fun i => decide (i ≠ j))) := by
        rw [h2, smul_smul]; norm_num
      rw [h3]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span ⟨_, rfl⟩)
        (Submodule.subset_span ⟨_, rfl⟩))
    have h4 : Submodule.span ℝ (Set.range cV) = ⊤ := by
      have := Submodule.span_span_coe_preimage (R := ℝ) (s := Set.range c)
      rw [← this]
      congr 1
      ext v
      constructor
      · rintro ⟨j, rfl⟩; exact ⟨j, rfl⟩
      · rintro ⟨j, hj⟩; exact ⟨j, Subtype.ext hj⟩
    rw [← h4]
    exact Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact h1 j)
  obtain ⟨e0, he0⟩ : ∃ e : Fin k → (Fin n → Bool), B.det (fun i => U (e i)) ≠ 0 := by
    obtain ⟨ι, f, hf, -, hbs⟩ : ∃ (ι : Type) (f : ι → (Fin n → Bool)), Function.Injective f ∧
        True ∧ ∃ b' : Module.Basis ι ℝ V, ∀ i, b' i = U (f i) := by
      obtain ⟨s, hs1, hs2, hs3⟩ := exists_linearIndependent ℝ (Set.range U)
      choose f hf using fun i : s => hs1 i.2
      have hli : LinearIndependent ℝ (fun i : s => (i : V)) := hs3
      have htop : ⊤ ≤ Submodule.span ℝ (Set.range fun i : s => (i : V)) := by
        rw [Subtype.range_coe, hs2]; exact hspan
      let b' := Module.Basis.mk hli htop
      have hfin : Finite s := Set.Finite.subset (Set.finite_range U) hs1
      obtain ⟨m, ⟨em⟩⟩ := Finite.exists_equiv_fin s
      refine ⟨Fin m, fun i => f (em.symm i), fun i i' h => ?_, trivial, b'.reindex em, fun i => ?_⟩
      · have := congrArg U h
        rw [hf, hf] at this
        exact em.symm.injective (Subtype.ext this)
      · rw [Module.Basis.reindex_apply, Module.Basis.mk_apply, hf]
    obtain ⟨b', hb'⟩ := hbs
    have : Fintype ι := FiniteDimensional.fintypeBasisIndex b'
    have ecard : Fintype.card ι = k := (Module.finrank_eq_card_basis b').symm
    let em : ι ≃ Fin k := Fintype.equivFinOfCardEq ecard
    refine ⟨fun i => f (em.symm i), ?_⟩
    have h1 : (fun i => U (f (em.symm i))) = b'.reindex em := by
      funext i; rw [Module.Basis.reindex_apply, hb']
    rw [h1]
    exact ((Module.Basis.is_basis_iff_det B).1 ⟨(b'.reindex em).linearIndependent,
      (b'.reindex em).span_eq⟩).ne_zero
  obtain ⟨e, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin k → (Fin n → Bool)))
    (fun e => |B.det (fun i => U (e i))|) ⟨e0, Finset.mem_univ _⟩
  set D := B.det (fun i => U (e i)) with hD
  have hD0 : D ≠ 0 := by
    have := hmax e0 (Finset.mem_univ _)
    intro h
    rw [h, abs_zero] at this
    exact he0 (abs_nonpos_iff.1 this)
  have hbas := (Module.Basis.is_basis_iff_det B).2 (isUnit_iff_ne_zero.2 hD0)
  let b : Module.Basis (Fin k) ℝ V := Module.Basis.mk hbas.1 hbas.2.ge
  have hb : ∀ i, b i = U (e i) := fun i => Module.Basis.mk_apply _ _ _
  have hco : ∀ v i, D * b.repr v i = B.det (Function.update (fun i => U (e i)) i v) := by
    intro v i
    have h1 := Module.Basis.det_smul_mk_coord_eq_det_update (e := B) hbas.1 hbas.2.ge i
    exact LinearMap.congr_fun h1 v
  have hle : ∀ s i, |b.repr (U s) i| ≤ 1 := by
    intro s i
    have h1 := hmax (Function.update e i s) (Finset.mem_univ _)
    have h2 : (fun i' => U (Function.update e i s i')) = Function.update (fun i => U (e i)) i (U s) := by
      funext i'
      by_cases h : i' = i
      · subst h; simp
      · simp [h]
    simp only [h2] at h1
    rw [← hco, abs_mul] at h1
    exact (mul_le_iff_le_one_right (abs_pos.2 hD0)).1 h1
  have hsum : ∀ i, ∑ j, |b.repr (cV j) i| ≤ 1 := by
    intro i
    have h1 := hle (fun j => decide (0 ≤ b.repr (cV j) i)) i
    have h2 : b.repr (U fun j => decide (0 ≤ b.repr (cV j) i)) i = ∑ j, |b.repr (cV j) i| := by
      simp only [U, map_sum, map_smul, Finsupp.finset_sum_apply, Finsupp.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : 0 ≤ b.repr (cV j) i
      · simp [sg, h, abs_of_nonneg h]
      · simp [sg, h, abs_of_neg (not_le.1 h)]
    rw [h2] at h1
    exact (le_abs_self _).trans h1
  have hcj : ∀ j, g (c j) ≤ ∑ i, |b.repr (cV j) i| * (2 * G) := by
    intro j
    have h1 : c j = ∑ i, b.repr (cV j) i • ((U (e i) : V) : Fin d → ℝ) := by
      have := congrArg (Subtype.val) (b.sum_repr (cV j))
      simp only [Submodule.coe_sum, Submodule.coe_smul, hb] at this
      exact this.symm
    conv_lhs => rw [h1]
    refine (g_sum hg _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [hg.2.1]
    exact mul_le_mul_of_nonneg_left (hUg _) (abs_nonneg _)
  calc ∑ j, g (c j) ≤ ∑ j, ∑ i, |b.repr (cV j) i| * (2 * G) := Finset.sum_le_sum fun j _ => hcj j
    _ = ∑ i, (∑ j, |b.repr (cV j) i|) * (2 * G) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ _i : Fin k, 1 * (2 * G) := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (hsum i) (by linarith)
    _ = k * (2 * G) := by simp
    _ ≤ q * (2 * G) := mul_le_mul_of_nonneg_right (by exact_mod_cast hq) (by linarith)
    _ = _ := by ring

end ex
section lc

lemma star {f : ℕ → ℝ} (h0 : ∀ j, 0 ≤ f j) (hz : ∀ j, f j = 0 → f (j + 1) = 0)
    (hlc : ∀ j, f j * f (j + 2) ≤ f (j + 1) ^ 2) (a m : ℕ) :
    f (a + m + 1) * f a ≤ f (a + m) * f (a + 1) := by
  induction m with
  | zero => simp only [add_zero]; exact (mul_comm _ _).le
  | succ m ih =>
    rcases (h0 (a + m)).eq_or_lt with h | h
    · have h1 := hz _ h.symm
      have h2 := hz _ h1
      rw [show a + (m + 1) + 1 = a + m + 1 + 1 by ring, h2, zero_mul]
      exact mul_nonneg (h0 _) (h0 _)
    · have h1 := hlc (a + m)
      rw [show a + (m + 1) + 1 = a + m + 2 by ring, show a + (m + 1) = a + m + 1 by ring]
      refine le_of_mul_le_mul_left ?_ h
      calc f (a + m) * (f (a + m + 2) * f a) = (f (a + m) * f (a + m + 2)) * f a := by ring
        _ ≤ f (a + m + 1) ^ 2 * f a := mul_le_mul_of_nonneg_right h1 (h0 _)
        _ = f (a + m + 1) * (f (a + m + 1) * f a) := by ring
        _ ≤ f (a + m + 1) * (f (a + m) * f (a + 1)) := mul_le_mul_of_nonneg_left ih (h0 _)
        _ = _ := by ring

lemma num_bound (r : ℕ) (hr : 2 ≤ r) :
    (3 * (r : ℝ) + 2) * Real.exp (-(5 / 6 * (3 * r - 1))) ≤ 2 * (2⁻¹ : ℝ) ^ r := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have e1 : (12 : ℝ) ≤ Real.exp (5 / 2) := by
    have h1 : Real.exp (5 / 2) ^ 2 = Real.exp 1 ^ 5 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
    have h2 : (2.718 : ℝ) ^ 5 ≤ Real.exp 1 ^ 5 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 5
    have h3 : (144 : ℝ) ≤ Real.exp (5 / 2) ^ 2 := by rw [h1]; refine le_trans ?_ h2; norm_num
    nlinarith [Real.exp_pos (5 / 2)]
  have e2 : Real.exp (5 / 6) ≤ 2.75 := by
    have : Real.exp (5 / 6) ≤ Real.exp 1 := Real.exp_le_exp.2 (by norm_num)
    linarith [Real.exp_one_lt_d9]
  have e3 : Real.exp (-(5 / 6 * (3 * r - 1))) * Real.exp (5 / 2) ^ r = Real.exp (5 / 6) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  have e4 : (12 : ℝ) ^ r ≤ Real.exp (5 / 2) ^ r := pow_le_pow_left₀ (by norm_num) e1 r
  have e5 : Real.exp (-(5 / 6 * (3 * r - 1))) * 12 ^ r ≤ 2.75 := by
    refine le_trans (mul_le_mul_of_nonneg_left e4 (Real.exp_pos _).le) ?_
    rw [e3]; exact e2
  have e6 : 1 + (r : ℝ) * 5 ≤ 6 ^ r := by
    have := one_add_mul_le_pow (a := (5 : ℝ)) (by norm_num) r
    norm_num at this; exact this
  have h12 : (0 : ℝ) < 12 ^ r := by positivity
  refine le_of_mul_le_mul_right ?_ h12
  have e7 : 2 * (2⁻¹ : ℝ) ^ r * 12 ^ r = 2 * 6 ^ r := by
    rw [mul_assoc, ← mul_pow]; norm_num
  rw [e7, mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left e5 (by linarith)) ?_
  linarith

theorem lc_tail {τ : ℕ → ℝ} (H : ℕ) (h1 : τ 0 = 1) (h0 : ∀ j, 0 ≤ τ j) (hz : ∀ j, H ≤ j → τ j = 0)
    (hanti : ∀ j, τ (j + 1) ≤ τ j) (hlc : ∀ j, τ j * τ (j + 2) ≤ τ (j + 1) ^ 2) (r k : ℕ) (hr : 2 ≤ r)
    (hk1 : 3 * (∑ j ∈ Finset.range H, τ j) * r ≤ k) (hk2 : (k : ℝ) < 3 * (∑ j ∈ Finset.range H, τ j) * r + 1) :
    k * τ (k - 1) + ∑ j ∈ Finset.Ico k H, τ j ≤ 2 * (2⁻¹ : ℝ) ^ r * ∑ j ∈ Finset.range H, τ j := by
  set n := ∑ j ∈ Finset.range H, τ j with hn
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hz' : ∀ j, τ j = 0 → τ (j + 1) = 0 := fun j h => le_antisymm (h ▸ hanti j) (h0 _)
  have hH : 0 < H := by
    rcases Nat.eq_zero_or_pos H with h | h
    · have := hz 0 h.le; rw [h1] at this; norm_num at this
    · exact h
  have hn1 : 1 ≤ n := by
    rw [← h1]; exact Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_range.2 hH)
  have hanti' : Antitone τ := antitone_nat_of_succ_le hanti
  -- submultiplicativity
  have hsub : ∀ i j, τ (i + j) ≤ τ i * τ j := by
    intro i j
    induction j with
    | zero => simp [h1]
    | succ j ih =>
      rcases (h0 j).eq_or_lt with h | h
      · have a1 : τ (i + j) = 0 := le_antisymm (ih.trans (by rw [← h, mul_zero])) (h0 _)
        rw [← add_assoc, hz' _ a1]; exact mul_nonneg (h0 _) (h0 _)
      · have a1 := star h0 hz' hlc j i
        refine le_of_mul_le_mul_right ?_ h
        calc τ (i + (j + 1)) * τ j = τ (j + i + 1) * τ j := by congr 2; ring
          _ ≤ τ (j + i) * τ (j + 1) := a1
          _ ≤ (τ i * τ j) * τ (j + 1) := by
              rw [add_comm j i]; exact mul_le_mul_of_nonneg_right ih (h0 _)
          _ = _ := by ring
  have hle : ∀ (s : Finset ℕ), ∑ j ∈ s, τ j ≤ n := by
    intro s
    have : ∑ j ∈ s, τ j = ∑ j ∈ s.filter (· < H), τ j := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with h
      · rfl
      · exact hz j (not_lt.1 h)
    rw [this]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j _ _ => h0 j
    exact Finset.mem_range.2 (Finset.mem_filter.1 hj).2
  have htail : ∑ j ∈ Finset.Ico k H, τ j ≤ τ k * n := by
    rw [Finset.sum_Ico_eq_sum_range]
    calc _ ≤ ∑ j ∈ Finset.range (H - k), τ k * τ j := Finset.sum_le_sum fun j _ => hsub k j
      _ = τ k * ∑ j ∈ Finset.range (H - k), τ j := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hle _) (h0 _)
  have hk6 : 6 * n ≤ k := by nlinarith
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h => ?_
    rw [h] at hk6; norm_num at hk6; linarith
  have hm0 : m ≠ 0 := by rintro rfl; norm_num at hk6; linarith
  rw [Nat.add_sub_cancel]
  push_cast at hk1 hk2 hk6 ⊢
  -- the key bound
  have hpw : ∀ j, τ (j + 1) ^ j ≤ τ j ^ (j + 1) := by
    intro j
    induction j with
    | zero => simp [h1]
    | succ j ih =>
      rcases (h0 (j + 1)).eq_or_lt with h | h
      · rw [hz' _ h.symm, zero_pow (Nat.succ_ne_zero j)]; exact pow_nonneg (h0 _) _
      · have hj : 0 < τ (j + 1) ^ j := pow_pos h _
        refine le_of_mul_le_mul_right ?_ hj
        calc τ (j + 1 + 1) ^ (j + 1) * τ (j + 1) ^ j ≤ τ (j + 1 + 1) ^ (j + 1) * τ j ^ (j + 1) :=
              mul_le_mul_of_nonneg_left ih (pow_nonneg (h0 _) _)
          _ = (τ j * τ (j + 2)) ^ (j + 1) := by rw [← mul_pow, mul_comm]
          _ ≤ (τ (j + 1) ^ 2) ^ (j + 1) := pow_le_pow_left₀ (mul_nonneg (h0 _) (h0 _)) (hlc j) _
          _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; ring
  have hτ1 : ∀ j, τ j ≤ 1 := fun j => h1 ▸ hanti' (Nat.zero_le j)
  have hexp : τ m ≤ Real.exp (-(5 / 6 * (3 * r - 1))) := by
    rcases (h0 m).eq_or_lt with h | h
    · rw [← h]; exact (Real.exp_pos _).le
    have hpos : ∀ j ≤ m, 0 < τ j := fun j hj => lt_of_lt_of_le h (hanti' hj)
    set c := τ m ^ ((m : ℝ)⁻¹) with hc
    have hc0 : 0 < c := Real.rpow_pos_of_pos h _
    have hcm : c ^ m = τ m := Real.rpow_inv_natCast_pow (h0 m) hm0
    have hroot : ∀ i, i < m → ∀ j, j + i = m → c ^ j ≤ τ j := by
      intro i
      induction i with
      | zero => intro _ j hj; simp only [add_zero] at hj; rw [hj, hcm]
      | succ i ih =>
        intro hi j hj
        have a1 := ih (by omega) (j + 1) (by omega)
        have hj0 : j ≠ 0 := by omega
        have a2 := hpw j
        have a3 : (c ^ j) ^ (j + 1) ≤ τ j ^ (j + 1) := by
          calc (c ^ j) ^ (j + 1) = (c ^ (j + 1)) ^ j := by rw [← pow_mul, ← pow_mul, mul_comm]
            _ ≤ τ (j + 1) ^ j := pow_le_pow_left₀ (by positivity) a1 _
            _ ≤ _ := a2
        exact (pow_le_pow_iff_left₀ (by positivity) (h0 _) (Nat.succ_ne_zero j)).1 a3
    have hge : ∀ j ∈ Finset.range (m + 1), c ^ j ≤ τ j := by
      intro j hj
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp [h1]
      · have := Finset.mem_range.1 hj
        exact hroot (m - j) (by omega) j (by omega)
    have hsum : ∑ j ∈ Finset.range (m + 1), c ^ j ≤ n := (Finset.sum_le_sum hge).trans (hle _)
    have hc1 : c ≤ 1 := Real.rpow_le_one (h0 _) (hτ1 m) (by positivity)
    have hgeo := geom_sum_mul_neg c (m + 1)
    have hcm1 : c ^ (m + 1) ≤ τ m := by
      rw [pow_succ, hcm]; exact mul_le_of_le_one_right (h0 m) hc1
    have hmark : τ m * (m + 1) ≤ n := by
      calc τ m * (m + 1) = ∑ j ∈ Finset.range (m + 1), τ m := by simp [mul_comm]
        _ ≤ ∑ j ∈ Finset.range (m + 1), τ j := Finset.sum_le_sum fun j hj =>
            hanti' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
        _ ≤ n := hle _
    have hτ6 : τ m ≤ 1 / 6 := by
      have : τ m * (6 * n) ≤ n := (mul_le_mul_of_nonneg_left hk6 (h0 m)).trans hmark
      nlinarith
    have h56 : 5 / 6 ≤ n * (1 - c) := by
      have : (∑ j ∈ Finset.range (m + 1), c ^ j) * (1 - c) ≤ n * (1 - c) :=
        mul_le_mul_of_nonneg_right hsum (by linarith)
      linarith
    have hcle : c ≤ Real.exp (-(5 / 6 / n)) := by
      have a1 := Real.add_one_le_exp (-(5 / 6 / n))
      have a2 : 5 / 6 / n ≤ 1 - c := by rw [div_le_iff₀ (by linarith)]; linarith
      linarith
    rw [← hcm]
    calc c ^ m ≤ Real.exp (-(5 / 6 / n)) ^ m := pow_le_pow_left₀ hc0.le hcle m
      _ = Real.exp (m * (-(5 / 6 / n))) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        have a1 : 3 * (r : ℝ) - 1 ≤ m / n := by
          rw [le_div_iff₀ (by linarith)]; nlinarith
        have a2 : (m : ℝ) * (-(5 / 6 / n)) = -(5 / 6 * (m / n)) := by ring
        rw [a2]; linarith
  have hb := num_bound r hr
  have hkm : τ (m + 1) ≤ τ m := hanti m
  calc ((m : ℝ) + 1) * τ m + ∑ j ∈ Finset.Ico (m + 1) H, τ j ≤ (m + 1) * τ m + τ m * n := by
        have := mul_le_mul_of_nonneg_right hkm (show (0 : ℝ) ≤ n by linarith)
        linarith
    _ = (m + 1 + n) * τ m := by ring
    _ ≤ (n * (3 * r + 2)) * τ m := mul_le_mul_of_nonneg_right (by nlinarith) (h0 _)
    _ ≤ (n * (3 * r + 2)) * Real.exp (-(5 / 6 * (3 * r - 1))) :=
        mul_le_mul_of_nonneg_left hexp (by nlinarith)
    _ = n * ((3 * r + 2) * Real.exp (-(5 / 6 * (3 * r - 1)))) := by ring
    _ ≤ n * (2 * (2⁻¹ : ℝ) ^ r) := mul_le_mul_of_nonneg_left hb (by linarith)
    _ = _ := by ring

lemma abel (P : ℕ → ℝ) (M : ℕ) : ∀ (e k : ℕ), k + e = M →
    ∑ i ∈ Finset.Ico k M, (i : ℝ) * P i = k * ∑ i ∈ Finset.Ico k M, P i +
      ∑ i ∈ Finset.Ico (k + 1) M, ∑ l ∈ Finset.Ico i M, P l := by
  intro e
  induction e with
  | zero => intro k hk; simp only [add_zero] at hk; subst hk; simp
  | succ e ih =>
    intro k hk
    have hkM : k < M := by omega
    rw [Finset.sum_eq_sum_Ico_succ_bot hkM, ih (k + 1) (by omega),
      Finset.sum_eq_sum_Ico_succ_bot hkM (fun i => P i)]
    rcases Nat.lt_or_ge (k + 1) M with h | h
    · rw [Finset.sum_eq_sum_Ico_succ_bot h (fun i => ∑ l ∈ Finset.Ico i M, P l)]
      push_cast; ring
    · have : k + 1 = M := by omega
      subst this; simp

/-- tail moment of a log-concave sequence on `0, …, h` beyond `3 r` times the conditional mean -/
theorem lc_moment (P : ℕ → ℝ) (h : ℕ) (hh : 1 ≤ h) (hpos : ∀ i ≤ h, 0 < P i) (hz : ∀ i, h < i → P i = 0)
    (hlc : ∀ i, P i * P (i + 2) ≤ P (i + 1) ^ 2) (r : ℕ) (hr : 2 ≤ r) :
    ∑ i ∈ (Finset.Ico 1 (h + 1)).filter (fun i : ℕ => 3 * ((∑ i ∈ Finset.Ico 1 (h + 1), (i : ℝ) * P i) /
        ∑ i ∈ Finset.Ico 1 (h + 1), P i) * r ≤ (i : ℝ)), (i : ℝ) * P i ≤
      2 * (2⁻¹ : ℝ) ^ r * ∑ i ∈ Finset.Ico 1 (h + 1), (i : ℝ) * P i := by
  set S : ℕ → ℝ := fun i => ∑ l ∈ Finset.Ico i (h + 1), P l with hS
  have hP0 : ∀ i, 0 ≤ P i := fun i => by
    rcases Nat.lt_or_ge h i with hi | hi
    · rw [hz i hi]
    · exact (hpos i hi).le
  have hS0 : ∀ i, 0 ≤ S i := fun i => Finset.sum_nonneg fun l _ => hP0 l
  have hSs : ∀ i, S i = P i + S (i + 1) := by
    intro i
    rcases Nat.lt_or_ge i (h + 1) with hi | hi
    · exact Finset.sum_eq_sum_Ico_succ_bot hi _
    · simp only [hS]
      rw [Finset.Ico_eq_empty (by omega), Finset.Ico_eq_empty (by omega), hz i (by omega)]; simp
  have hS1 : 0 < S 1 := lt_of_lt_of_le (hpos 1 hh)
    (by rw [hSs 1]; linarith [hS0 2])
  have hPz : ∀ j, P j = 0 → P (j + 1) = 0 := by
    intro j hj
    rcases Nat.lt_or_ge h j with hi | hi
    · exact hz _ (by omega)
    · exact absurd hj (hpos j hi).ne'
  have hSlc : ∀ i, S i * S (i + 2) ≤ S (i + 1) ^ 2 := by
    intro i
    have h1 : P i * S (i + 2) ≤ P (i + 1) * S (i + 1) := by
      have e : S (i + 2) = ∑ l ∈ Finset.Ico (i + 1) (h + 1), P (l + 1) := by
        have := Finset.sum_Ico_add' P (i + 1) (h + 1) 1
        rw [this]
        simp only [hS]
        rcases Nat.lt_or_ge (i + 1) (h + 1) with hi | hi
        · rw [Finset.sum_Ico_succ_top (a := i + 1 + 1) (b := h + 1) (by omega) P, hz (h + 1) (by omega), add_zero]
        · rw [Finset.Ico_eq_empty_of_le (show h + 1 ≤ i + 2 by omega),
            Finset.Ico_eq_empty_of_le (show h + 1 + 1 ≤ i + 1 + 1 by omega)]
      rw [e, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun l hl => ?_
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_Ico.1 hl).1
      have := star hP0 hPz hlc i (m + 1)
      rw [show i + 1 + m = i + (m + 1) by ring]
      linarith
    have h2 := hSs i
    have h3 := hSs (i + 1)
    rw [h2]
    calc (P i + S (i + 1)) * S (i + 2) = P i * S (i + 2) + S (i + 1) * S (i + 2) := by ring
      _ ≤ P (i + 1) * S (i + 1) + S (i + 1) * S (i + 2) := by linarith
      _ = S (i + 1) * (P (i + 1) + S (i + 1 + 1)) := by ring
      _ = _ := by rw [← h3]; ring
  set τ : ℕ → ℝ := fun j => S (j + 1) / S 1 with hτ
  have hSz : ∀ i, h < i → S i = 0 := fun i hi => by
    simp only [hS]; rw [Finset.Ico_eq_empty (by omega)]; simp
  have hsumτ : ∀ k, ∑ j ∈ Finset.Ico k h, τ j = (∑ i ∈ Finset.Ico (k + 1) (h + 1), S i) / S 1 := by
    intro k
    rw [Finset.sum_div, ← Finset.sum_Ico_add' (fun i => S i / S 1) k h 1]
  have hmom : ∑ i ∈ Finset.Ico 1 (h + 1), (i : ℝ) * P i = ∑ i ∈ Finset.Ico 1 (h + 1), S i := by
    have h1 := abel P (h + 1) h 1 (by omega)
    rw [h1, Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < h + 1) (fun i => S i)]
    simp [hS]
  have hn : (∑ i ∈ Finset.Ico 1 (h + 1), (i : ℝ) * P i) / S 1 = ∑ j ∈ Finset.range h, τ j := by
    rw [hmom, Finset.range_eq_Ico, hsumτ 0]
  set n := ∑ j ∈ Finset.range h, τ j with hnn
  have hn' : (∑ i ∈ Finset.Ico 1 (h + 1), (i : ℝ) * P i) = S 1 * n := by
    rw [← hn]; field_simp
  change ∑ i ∈ (Finset.Ico 1 (h + 1)).filter (fun i : ℕ => 3 * ((∑ i ∈ Finset.Ico 1 (h + 1), (i : ℝ) * P i) / S 1) * r
    ≤ (i : ℝ)), (i : ℝ) * P i ≤ _
  rw [hn, hn']
  have hτ0 : ∀ j, 0 ≤ τ j := fun j => div_nonneg (hS0 _) hS1.le
  have hτ1 : τ 0 = 1 := div_self hS1.ne'
  have hn1 : 1 ≤ n := by
    rw [← hτ1]; exact Finset.single_le_sum (fun j _ => hτ0 j) (Finset.mem_range.2 hh)
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  set k := ⌈3 * n * r⌉₊ with hk
  have hk1 : 3 * n * r ≤ k := Nat.le_ceil _
  have hk2 : (k : ℝ) < 3 * n * r + 1 := Nat.ceil_lt_add_one (by nlinarith)
  have hk0 : 1 ≤ k := by
    have : (1 : ℝ) ≤ k := by nlinarith
    exact_mod_cast this
  have key := lc_tail (τ := τ) h hτ1 hτ0 (fun j hj => by simp only [hτ]; rw [hSz _ (by omega)]; simp)
    (fun j => by
      simp only [hτ]
      refine div_le_div_of_nonneg_right ?_ hS1.le
      rw [hSs (j + 1)]; linarith [hP0 (j + 1)])
    (fun j => by
      simp only [hτ]
      rw [div_mul_div_comm, div_pow, ← sq]
      exact div_le_div_of_nonneg_right (hSlc (j + 1)) (by positivity)) r k hr hk1 hk2
  have hfil : (Finset.Ico 1 (h + 1)).filter (fun i : ℕ => 3 * n * r ≤ (i : ℝ)) = Finset.Ico k (h + 1) := by
    ext i
    rw [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ico, hk, Nat.ceil_le]
    constructor
    · rintro ⟨⟨_, a⟩, b⟩; exact ⟨b, a⟩
    · rintro ⟨a, b⟩
      have : k ≤ i := Nat.ceil_le.2 a
      exact ⟨⟨by omega, b⟩, a⟩
  rw [hfil]
  rcases Nat.lt_or_ge (h + 1) k with hkh | hkh
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    have : 0 ≤ S 1 * n := mul_nonneg hS1.le (by linarith)
    positivity
  · rw [abel P (h + 1) (h + 1 - k) k (by omega)]
    have a1 : S k = S 1 * τ (k - 1) := by
      simp only [hτ]; rw [Nat.sub_add_cancel hk0]; field_simp
    have a2 : ∑ i ∈ Finset.Ico (k + 1) (h + 1), S i = S 1 * ∑ j ∈ Finset.Ico k h, τ j := by
      rw [hsumτ k]; field_simp
    change (k : ℝ) * S k + ∑ i ∈ Finset.Ico (k + 1) (h + 1), S i ≤ _
    rw [a1, a2]
    calc (k : ℝ) * (S 1 * τ (k - 1)) + S 1 * ∑ j ∈ Finset.Ico k h, τ j
        = S 1 * (k * τ (k - 1) + ∑ j ∈ Finset.Ico k h, τ j) := by ring
      _ ≤ S 1 * (2 * (2⁻¹ : ℝ) ^ r * n) := mul_le_mul_of_nonneg_left key hS1.le
      _ = _ := by ring

end lc
section job
variable (X : Law)

lemma law_ext {X Y : Law} (h : X.w = Y.w) : X = Y := by
  cases X; cases Y; simp only at h; subst h; rfl

lemma supp_nonempty : X.w.support.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have := X.sum_one
  rw [h, Finset.sum_empty] at this
  exact zero_ne_one this

/-- a point mass is not changed -/
lemma cr_point (key : ℝ → ℤ) (h : X.w.support.card ≤ 1) : cellReplace X key = X := by
  obtain ⟨x0, hx0⟩ := supp_nonempty X
  have hs : X.w.support = {x0} :=
    Finset.eq_singleton_iff_unique_mem.2 ⟨hx0, fun y hy => Finset.card_le_one.1 h y hy x0 hx0⟩
  have hc : cm X key x0 = x0 := by
    refine le_antisymm (cm_le X key hx0 fun y hy _ => ?_) (cm_ge X key hx0 fun y hy _ => ?_) <;>
    · rw [hs, Finset.mem_singleton] at hy; first | exact hy.le | exact hy.ge
  apply law_ext
  rw [cr_w]
  unfold WW
  rw [hs, Finset.sum_singleton, hc]
  ext y
  rw [Finsupp.single_apply]
  split_ifs with h1
  · rw [h1]
  · refine (Finsupp.notMem_support_iff.1 ?_).symm
    rw [hs, Finset.mem_singleton]; exact fun h => h1 h.symm

lemma tailMap_eq (r : ℕ) (δ ρ : ℝ) :
    tailMap r δ ρ X = cellReplace X (cellKey r δ ρ (baseline X) (activeMean X (baseline X))) := by
  unfold tailMap
  split_ifs with h
  · exact (cr_point X _ h).symm
  · rfl

lemma base_least : IsLeast (X.w.support : Set ℝ) (baseline X) := by
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image X.w.support id (supp_nonempty X)
  have : IsLeast (X.w.support : Set ℝ) m := ⟨hm, fun y hy => hmin y hy⟩
  unfold baseline
  rwa [this.csInf_eq]

lemma base_le {x : ℝ} (hx : x ∈ X.w.support) : baseline X ≤ x := (base_least X).2 hx
lemma base_nonneg : 0 ≤ baseline X := x_nonneg X (base_least X).1

/-- `E[X - b] = p ν` -/
lemma act_mul : activeMean X (baseline X) * activity X (baseline X) =
    ∑ x ∈ X.w.support, (x - baseline X) * X.w x := by
  unfold activeMean
  by_cases h : activity X (baseline X) = 0
  · rw [h, mul_zero]
    symm
    refine Finset.sum_eq_zero fun x hx => ?_
    by_cases hb : baseline X < x
    · exfalso
      unfold activity at h
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => X.nonneg y)).1 h x
        (Finset.mem_filter.2 ⟨hx, hb⟩)
      exact (w_pos X hx).ne' this
    · rw [le_antisymm (not_lt.1 hb) (base_le X hx)]; ring
  · exact div_mul_cancel₀ _ h

lemma act_nonneg : 0 ≤ activeMean X (baseline X) := by
  unfold activeMean activity
  exact div_nonneg (Finset.sum_nonneg fun x hx => mul_nonneg (sub_nonneg.2 (base_le X hx)) (X.nonneg x))
    (Finset.sum_nonneg fun x _ => X.nonneg x)

lemma act_pos {x : ℝ} (hx : x ∈ X.w.support) (hb : baseline X < x) : 0 < activeMean X (baseline X) := by
  unfold activeMean activity
  refine div_pos ?_ ?_
  · refine lt_of_lt_of_le (mul_pos (sub_pos.2 hb) (w_pos X hx))
      (Finset.single_le_sum (f := fun y => (y - baseline X) * X.w y)
        (fun y hy => mul_nonneg (sub_nonneg.2 (base_le X hy)) (X.nonneg y)) hx)
  · exact lt_of_lt_of_le (w_pos X hx) (Finset.single_le_sum (f := fun y => X.w y)
      (fun y _ => X.nonneg y) (Finset.mem_filter.2 ⟨hx, hb⟩))

/-- the part of an atom beyond `3 r ν` above the baseline -/
noncomputable def Tl (r : ℕ) (x : ℝ) : ℝ :=
  if baseline X < x ∧ 3 * activeMean X (baseline X) * r ≤ x - baseline X then x - baseline X else 0

variable (r : ℕ) (δ : ℝ)

/-- the key of the structured map -/
noncomputable abbrev sK : ℝ → ℤ :=
  cellKey r δ (1 + δ) (baseline X) (activeMean X (baseline X))

/-- the four kinds of cells -/
lemma sK_spec (hδ : 0 < δ) {x : ℝ} (hx : x ∈ X.w.support) :
    (x = baseline X ∧ sK X r δ x = -2) ∨
    (baseline X < x ∧ x - baseline X < δ * activeMean X (baseline X) ∧ sK X r δ x = -1) ∨
    (baseline X < x ∧ δ * activeMean X (baseline X) ≤ x - baseline X ∧
      3 * activeMean X (baseline X) * r ≤ x - baseline X ∧ sK X r δ x = -3) ∨
    (baseline X < x ∧ x - baseline X < 3 * activeMean X (baseline X) * r ∧ ∃ i : ℕ, sK X r δ x = i ∧
      δ * activeMean X (baseline X) * (1 + δ) ^ i ≤ x - baseline X ∧
      x - baseline X < δ * activeMean X (baseline X) * (1 + δ) ^ (i + 1)) := by
  rcases (base_le X hx).eq_or_lt with h | hb
  · left; refine ⟨h.symm, ?_⟩; unfold sK cellKey; rw [if_pos (by linarith)]
  right
  have hν := act_pos X hx hb
  set b := baseline X
  set ν := activeMean X b
  have h1 : ¬ x - b ≤ 0 := by linarith
  by_cases h2 : x - b < δ * ν
  · left; refine ⟨hb, h2, ?_⟩; unfold sK cellKey; rw [if_neg h1, if_pos h2]
  right
  by_cases h3 : 3 * ν * r ≤ x - b
  · left; refine ⟨hb, not_lt.1 h2, h3, ?_⟩; unfold sK cellKey; rw [if_neg h1, if_neg h2, if_pos h3]
  right
  refine ⟨hb, not_le.1 h3, ?_⟩
  have hp : 0 < δ * ν := by positivity
  have hρ : 1 < 1 + δ := by linarith
  have hq : 0 < (x - b) / (δ * ν) := div_pos (by linarith) hp
  have h0 : 0 ≤ ⌊Real.logb (1 + δ) ((x - b) / (δ * ν))⌋ := by
    refine Int.floor_nonneg.2 (Real.logb_nonneg hρ ?_)
    rw [one_le_div hp]; exact not_lt.1 h2
  obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le h0
  refine ⟨i, ?_, ?_, ?_⟩
  · unfold sK cellKey; rw [if_neg h1, if_neg h2, if_neg h3]; exact hi
  · have a1 := Int.floor_le (Real.logb (1 + δ) ((x - b) / (δ * ν)))
    rw [hi, Real.le_logb_iff_rpow_le hρ hq] at a1
    rw [Int.cast_natCast, Real.rpow_natCast, le_div_iff₀ hp] at a1
    linarith
  · have a1 := Int.lt_floor_add_one (Real.logb (1 + δ) ((x - b) / (δ * ν)))
    rw [hi, Real.logb_lt_iff_lt_rpow hρ hq] at a1
    have e : (((i : ℤ) : ℝ) + 1) = ((i + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [e, Real.rpow_natCast, div_lt_iff₀ hp] at a1
    linarith

variable (hδ : 0 < δ)
include hδ

lemma sK_base {x : ℝ} (hx : x ∈ X.w.support) : sK X r δ x = -2 ↔ x = baseline X := by
  rcases sK_spec X r δ hδ hx with h | h | h | ⟨h, _, i, h2, _⟩
  · exact ⟨fun _ => h.1, fun _ => h.2⟩
  · exact ⟨fun e => by rw [h.2.2] at e; omega, fun e => absurd h.1 (by rw [e]; exact lt_irrefl _)⟩
  · exact ⟨fun e => by rw [h.2.2.2] at e; omega, fun e => absurd h.1 (by rw [e]; exact lt_irrefl _)⟩
  · exact ⟨fun e => by rw [h2] at e; omega, fun e => absurd h (by rw [e]; exact lt_irrefl _)⟩

lemma cm_base {x : ℝ} (hx : x ∈ X.w.support) (h : x = baseline X) :
    cm X (sK X r δ) x = baseline X := by
  have hk := (sK_base X r δ hδ hx).2 h
  have : ∀ y ∈ X.w.support, sK X r δ y = sK X r δ x → y = baseline X := fun y hy e =>
    (sK_base X r δ hδ hy).1 (e.trans hk)
  exact le_antisymm (cm_le X _ hx fun y hy e => (this y hy e).le)
    (cm_ge X _ hx fun y hy e => (this y hy e).ge)

lemma cm_gt_base {x : ℝ} (hx : x ∈ X.w.support) : baseline X < cm X (sK X r δ) x ↔ baseline X < x := by
  constructor
  · intro h
    by_contra hc
    rw [cm_base X r δ hδ hx (le_antisymm (not_lt.1 hc) (base_le X hx))] at h
    exact lt_irrefl _ h
  · intro h
    refine cm_gt X _ hx fun y hy e => lt_of_le_of_ne (base_le X hy) fun h' => ?_
    have := (sK_base X r δ hδ hy).2 h'.symm
    rw [this] at e
    exact absurd ((sK_base X r δ hδ hx).1 e.symm) h.ne'

omit hδ in
lemma cm_base_le {x : ℝ} (key : ℝ → ℤ) (hx : x ∈ X.w.support) : baseline X ≤ cm X key x :=
  cm_ge X key hx fun y hy _ => base_le X hy

/-- pointwise domination of an atom -/
lemma dom {x : ℝ} (hx : x ∈ X.w.support) :
    x ≤ (1 + δ) * cm X (sK X r δ) x +
      δ * (if baseline X < x then activeMean X (baseline X) else 0) + Tl X r x := by
  have hb0 := base_nonneg X
  have hcm := cm_base_le X (sK X r δ) hx
  have hν := act_nonneg X
  have hT : 0 ≤ Tl X r x := by
    unfold Tl; split_ifs with h
    · linarith [h.1]
    · exact le_rfl
  rcases sK_spec X r δ hδ hx with h | h | h | ⟨h, _, i, h2, h3, h4⟩
  · rw [if_neg (by rw [h.1]; exact lt_irrefl _), cm_base X r δ hδ hx h.1]
    nlinarith [h.1]
  · rw [if_pos h.1]
    nlinarith [h.2.1]
  · have : Tl X r x = x - baseline X := by unfold Tl; rw [if_pos ⟨h.1, h.2.2.1⟩]
    rw [if_pos h.1, this]
    nlinarith [mul_nonneg hδ.le hν]
  · rw [if_pos h]
    have h5 : baseline X + δ * activeMean X (baseline X) * (1 + δ) ^ i ≤ cm X (sK X r δ) x := by
      refine cm_ge X _ hx fun y hy e => ?_
      rcases sK_spec X r δ hδ hy with g | g | g | ⟨g, _, j, g2, g3, g4⟩
      · rw [g.2, h2] at e; omega
      · rw [g.2.2, h2] at e; omega
      · rw [g.2.2.2, h2] at e; omega
      · rw [g2, h2] at e
        have : j = i := by exact_mod_cast e
        subst this; linarith
    have h6 : (1 + δ) * (baseline X + δ * activeMean X (baseline X) * (1 + δ) ^ i) ≤
        (1 + δ) * cm X (sK X r δ) x := mul_le_mul_of_nonneg_left h5 (by linarith)
    rw [pow_succ] at h4
    nlinarith [mul_nonneg hδ.le hν]

lemma sum_act : ∑ x ∈ X.w.support with baseline X < x,
    X.w x * (cm X (sK X r δ) x - baseline X - activeMean X (baseline X)) = 0 := by
  have h1 := orth X (sK X r δ) (fun y => if baseline X < y then 1 else 0)
  have h2 := act_mul X
  have h3 : ∑ x ∈ X.w.support, (x - baseline X) * X.w x =
      ∑ x ∈ X.w.support with baseline X < x, X.w x * (x - baseline X) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x hx => ?_
    split_ifs with h
    · ring
    · rw [le_antisymm (not_lt.1 h) (base_le X hx)]; ring
  have h4 : ∑ x ∈ X.w.support with baseline X < x, X.w x * (x - cm X (sK X r δ) x) = 0 := by
    rw [Finset.sum_filter]
    refine Eq.trans (Finset.sum_congr rfl fun x hx => ?_) h1
    by_cases h : baseline X < x
    · rw [if_pos h, if_pos ((cm_gt_base X r δ hδ hx).2 h), mul_one]
    · rw [if_neg h, if_neg (fun h' => h ((cm_gt_base X r δ hδ hx).1 h')), mul_zero]
  have h5 : ∑ x ∈ X.w.support with baseline X < x, X.w x * (x - baseline X) -
      ∑ x ∈ X.w.support with baseline X < x, X.w x * (x - cm X (sK X r δ) x) -
      activeMean X (baseline X) * activity X (baseline X) = 0 := by rw [h4, h2, h3]; ring
  unfold activity at h5
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib] at h5
  refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) h5
  ring

end job

section lattice

lemma sum_push' {ι κ : Type*} [DecidableEq ι] (s : Finset κ) (g : κ → ι) (w : κ → ℝ) (F : ι → ℝ) :
    ∑ z ∈ (∑ x ∈ s, Finsupp.single (g x) (w x)).support, (∑ x ∈ s, Finsupp.single (g x) (w x)) z * F z
      = ∑ x ∈ s, w x * F (g x) := by
  have h := Finsupp.sum_finsetSum_index (s := s) (g := fun x => Finsupp.single (g x) (w x))
    (h := fun (z : ι) (a : ℝ) => a * F z) (by simp) (by intros; ring)
  refine Eq.trans h.symm ?_
  exact Finset.sum_congr rfl fun x _ => Finsupp.sum_single_index (by simp)

variable {X : Law} {b Δ : ℚ} {h : ℕ} {p : ℕ → ℚ} (hX : IsLatticeRep X b Δ h p)
include hX

lemma lat_sum (F : ℝ → ℝ) : ∑ x ∈ X.w.support, X.w x * F x =
    ∑ i ∈ Finset.range (h + 1), (p i : ℝ) * F ((b : ℝ) + i * (Δ : ℝ)) := by
  have := sum_push' (Finset.range (h + 1)) (fun i : ℕ => (b : ℝ) + i * (Δ : ℝ)) (fun i => (p i : ℝ)) F
  rw [← hX.2.2.2.2] at this
  exact this

lemma lat_supp {x : ℝ} (hx : x ∈ X.w.support) : ∃ i ≤ h, x = (b : ℝ) + i * (Δ : ℝ) := by
  by_contra hc
  push Not at hc
  refine Finsupp.mem_support_iff.1 hx ?_
  rw [hX.2.2.2.2, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Finsupp.single_apply, if_neg (fun e => hc i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) e.symm)]

lemma lat_rat : IsRatLaw X := by
  intro x hx
  constructor
  · obtain ⟨i, _, rfl⟩ := lat_supp hX hx
    exact ⟨b + i * Δ, by push_cast; ring⟩
  · have : X.w x ∈ (Rat.castHom ℝ).fieldRange := by
      rw [hX.2.2.2.2, Finsupp.finsetSum_apply]
      refine sum_mem fun i _ => ?_
      rw [Finsupp.single_apply]
      split_ifs
      · exact ⟨p i, rfl⟩
      · exact zero_mem _
    obtain ⟨q, hq⟩ := this; exact ⟨q, hq⟩

lemma lat_base : baseline X = b := by
  have hΔ : (0 : ℝ) < Δ := by exact_mod_cast hX.2.1
  have hmem : (b : ℝ) ∈ X.w.support := by
    rw [Finsupp.mem_support_iff, hX.2.2.2.2, Finsupp.finsetSum_apply]
    have h1 : (0 : ℝ) < ∑ i ∈ Finset.range (h + 1),
        (Finsupp.single ((b : ℝ) + i * (Δ : ℝ)) (p i : ℝ)) (b : ℝ) := by
      have hpi : ∀ i ∈ Finset.range (h + 1),
          (0 : ℝ) ≤ (Finsupp.single ((b : ℝ) + i * (Δ : ℝ)) (p i : ℝ)) (b : ℝ) := by
        intro i hi
        rw [Finsupp.single_apply]
        split_ifs
        · exact_mod_cast (hX.2.2.1 i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).le
        · exact le_rfl
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum hpi (Finset.mem_range.2 (Nat.succ_pos h)))
      simp only [Nat.cast_zero, zero_mul, add_zero, Finsupp.single_eq_same]
      exact_mod_cast hX.2.2.1 0 (Nat.zero_le _)
    exact h1.ne'
  refine le_antisymm (base_le X hmem) ?_
  obtain ⟨i, _, hi⟩ := lat_supp hX (base_least X).1
  rw [hi]
  have : (0 : ℝ) ≤ i * Δ := by positivity
  linarith

/-- the tail moment of a lattice-log-concave law -/
theorem lat_tail (hp : IsLCSeq h p) (r : ℕ) (hr : 2 ≤ r) :
    ∑ x ∈ X.w.support, X.w x * Tl X r x ≤
      2 * (2⁻¹ : ℝ) ^ r * ∑ x ∈ X.w.support, X.w x * (x - baseline X) := by
  have hΔ : (0 : ℝ) < Δ := by exact_mod_cast hX.2.1
  have hb := lat_base hX
  rcases Nat.eq_zero_or_pos h with h0 | h0
  · have hall : ∀ x ∈ X.w.support, x = baseline X := by
      intro x hx
      obtain ⟨i, hi, hxi⟩ := lat_supp hX hx
      have : i = 0 := by omega
      rw [hxi, hb, this]; simp
    rw [Finset.sum_eq_zero, Finset.sum_eq_zero, mul_zero]
    · intro x hx; rw [sub_eq_zero.2 (hall x hx), mul_zero]
    · intro x hx
      have : Tl X r x = 0 := by unfold Tl; rw [if_neg (fun h => h.1.ne' (hall x hx))]
      rw [this, mul_zero]
  set P : ℕ → ℝ := fun i => if i ≤ h then (p i : ℝ) else 0 with hP
  have hPp : ∀ i ≤ h, P i = p i := fun i hi => if_pos hi
  have key := lc_moment P h h0 (fun i hi => by rw [hPp i hi]; exact_mod_cast hX.2.2.1 i hi)
    (fun i hi => if_neg (not_le.2 hi)) (fun i => by
      by_cases hi : i + 2 ≤ h
      · rw [hPp i (by omega), hPp _ hi, hPp (i + 1) (by omega)]
        have := hp (i + 1) (Nat.succ_pos i) (by omega)
        rw [Nat.add_sub_cancel] at this
        exact_mod_cast this
      · have : P (i + 2) = 0 := if_neg hi
        rw [this, mul_zero]; positivity) r hr
  have hsum : ∀ F : ℕ → ℝ, F 0 = 0 → ∑ i ∈ Finset.range (h + 1), (p i : ℝ) * F i =
      ∑ i ∈ Finset.Ico 1 (h + 1), P i * F i := by
    intro F hF
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos h), hF, mul_zero, zero_add]
    exact Finset.sum_congr rfl fun i hi => by
      rw [hPp i (Nat.lt_succ_iff.1 (Finset.mem_Ico.1 hi).2)]
  have hiff : ∀ i : ℕ, (baseline X < (b : ℝ) + i * (Δ : ℝ)) ↔ 1 ≤ i := by
    intro i
    rw [hb, lt_add_iff_pos_right, mul_pos_iff_of_pos_right hΔ, Nat.cast_pos]; exact Iff.rfl
  have hS1 : activity X (baseline X) = ∑ i ∈ Finset.Ico 1 (h + 1), P i := by
    unfold activity
    have := lat_sum hX (fun x => if baseline X < x then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter] at this
    rw [this, Finset.sum_filter]
    have h2 := hsum (fun i => if 1 ≤ i then 1 else 0) (by simp)
    simp only [mul_ite, mul_one, mul_zero] at h2
    rw [Finset.sum_congr rfl fun i _ => if_congr (hiff i) rfl rfl, h2]
    exact Finset.sum_congr rfl fun i hi => if_pos (Finset.mem_Ico.1 hi).1
  have hM1 : ∑ x ∈ X.w.support, X.w x * (x - baseline X) =
      Δ * ∑ i ∈ Finset.Ico 1 (h + 1), (i : ℝ) * P i := by
    rw [lat_sum hX (fun x => x - baseline X), hsum (fun i => (b : ℝ) + i * (Δ : ℝ) - baseline X)
      (by rw [hb]; simp), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hb]; ring
  set M := ∑ i ∈ Finset.Ico 1 (h + 1), (i : ℝ) * P i
  set S := ∑ i ∈ Finset.Ico 1 (h + 1), P i
  have hν : activeMean X (baseline X) = Δ * (M / S) := by
    unfold activeMean
    rw [hS1, Finset.sum_congr rfl fun x _ => mul_comm (x - baseline X) (X.w x), hM1]; ring
  have hT : ∑ x ∈ X.w.support, X.w x * Tl X r x =
      Δ * ∑ i ∈ Finset.Ico 1 (h + 1) with 3 * (M / S) * r ≤ ((i : ℕ) : ℝ), (i : ℝ) * P i := by
    rw [lat_sum hX (Tl X r), hsum (fun i => Tl X r ((b : ℝ) + i * (Δ : ℝ))) (by
      unfold Tl; rw [if_neg]; rintro ⟨h1, -⟩; exact absurd ((hiff 0).1 h1) (by norm_num)),
      Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h1 : baseline X < (b : ℝ) + i * (Δ : ℝ) := (hiff i).2 (Finset.mem_Ico.1 hi).1
    have h2 : (3 * activeMean X (baseline X) * r ≤ (b : ℝ) + i * (Δ : ℝ) - baseline X) ↔
        3 * (M / S) * r ≤ (i : ℝ) := by
      rw [hν, hb, show 3 * ((Δ : ℝ) * (M / S)) * r = 3 * (M / S) * r * Δ by ring,
        show (b : ℝ) + i * (Δ : ℝ) - b = i * Δ by ring]
      exact mul_le_mul_iff_of_pos_right hΔ
    unfold Tl
    by_cases h3 : 3 * (M / S) * r ≤ (i : ℝ)
    · rw [if_pos ⟨h1, h2.2 h3⟩, if_pos h3, hb]; ring
    · rw [if_neg (fun h => h3 (h2.1 h.2)), if_neg h3]; ring
  rw [hT, hM1]
  have hS : S = ∑ i ∈ Finset.Ico 1 (h + 1), P i := rfl
  calc _ ≤ (Δ : ℝ) * (2 * (2⁻¹ : ℝ) ^ r * M) := mul_le_mul_of_nonneg_left key hΔ.le
    _ = _ := by ring

end lattice

section contract
variable {n d : ℕ} {g : (Fin d → ℝ) → ℝ}

/-- the upper half of the contract -/
theorem contract_up (hg : IsMonotoneNorm g) (X : Fin n → Law) (a : Fin n → Fin d → ℝ) (ha : ∀ j, 0 ≤ a j)
    (hL : ∀ j, IsLatticeLC (X j)) (r : ℕ) (hr : 2 ≤ r) (δ : ℝ) (hδ : 0 < δ)
    (hT : 2 * (2⁻¹ : ℝ) ^ r * ∑ j, g ((∑ x ∈ (X j).w.support, (X j).w x * (x - baseline (X j))) • a j) ≤
      2 * δ * g (∑ j, mean (X j) • a j)) :
    expNorm g X a ≤ (1 + 4 * δ) * expNorm g (fun j => cellReplace (X j) (sK (X j) r δ)) a := by
  set key : Fin n → ℝ → ℤ := fun j => sK (X j) r δ
  set ν : Fin n → ℝ := fun j => activeMean (X j) (baseline (X j))
  set Y := EX X (fun x => g (∑ j, cm (X j) (key j) (x j) • a j)) with hY
  have e1 : expNorm g (fun j => cellReplace (X j) (sK (X j) r δ)) a = Y := by
    rw [expNorm_eq, EX_push X key (fun x => g (∑ j, x j • a j))]
  rw [e1, expNorm_eq]
  have hT0 : ∀ j x, 0 ≤ Tl (X j) r x := fun j x => by
    unfold Tl; split_ifs with h
    · linarith [h.1]
    · exact le_rfl
  -- mean term
  have hmean : g (∑ j, mean (X j) • a j) ≤ Y := by
    have h1 := jens hg X a (fun _ _ => 0) (fun j _ => mean (X j)) (fun j x => cm (X j) (key j) x)
      (fun _ _ _ _ _ _ => rfl) (fun j x0 _ => by
        have h2 := orth (X j) (key j) (fun _ => 1)
        have h3 : ∑ x ∈ (X j).w.support, (X j).w x * mean (X j) = mean (X j) := by
          rw [← Finset.sum_mul, (X j).sum_one, one_mul]
        have h4 := mean_eq (X j)
        simp only [Finset.filter_true, mul_one, mul_sub, Finset.sum_sub_distrib] at h2 ⊢
        rw [h3]; linarith)
    rw [EX_const] at h1; exact h1
  -- activity term
  have hact : EX X (fun x => g (∑ j, (if baseline (X j) < x j then ν j else 0) • a j)) ≤ Y := by
    refine (jens hg X a (fun j x => if baseline (X j) < x then 1 else 0)
      (fun j x => if baseline (X j) < x then ν j else 0)
      (fun j x => cm (X j) (key j) x - baseline (X j)) ?_ ?_).trans ?_
    · intro j x _ y _ h
      by_cases h1 : baseline (X j) < x <;> by_cases h2 : baseline (X j) < y <;> simp [h1, h2] at h ⊢
    · intro j x0 hx0
      by_cases h1 : baseline (X j) < x0
      · refine Eq.trans ?_ (sum_act (X j) r δ hδ)
        rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases h2 : baseline (X j) < x
        · simp only [h1, h2, if_true]; rfl
        · simp [h1, h2]
      · refine Finset.sum_eq_zero fun x hx => ?_
        rw [Finset.mem_filter] at hx
        by_cases h2 : baseline (X j) < x
        · exact absurd hx.2 (by simp [h1, h2])
        · rw [if_neg h2]
          have : x = baseline (X j) := le_antisymm (not_lt.1 h2) (base_le (X j) hx.1)
          have h3 := cm_base (X j) r δ hδ hx.1 this
          change (X j).w x * (cm (X j) (sK (X j) r δ) x - baseline (X j) - 0) = 0
          rw [h3]; ring
    · refine EX_mono X fun x hx => hg.2.2.2 _ _ ?_ ?_
      · exact Finset.sum_nonneg fun j _ => smul_nonneg
          (sub_nonneg.2 (cm_base_le (X j) (key j) (hx j))) (ha j)
      · refine Finset.sum_le_sum fun j _ => ?_
        exact smul_le_smul_of_nonneg_right (sub_le_self _ (base_nonneg (X j))) (ha j)
  -- tail term
  have htail : ∑ j, (∑ x ∈ (X j).w.support, (X j).w x * Tl (X j) r x) * g (a j) ≤ 2 * δ * Y := by
    refine le_trans ?_ (hT.trans (mul_le_mul_of_nonneg_left hmean (by linarith)))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    obtain ⟨b, Δ, h, p, hrep, hlc⟩ := hL j
    have h1 := lat_tail hrep hlc r hr
    have h2 : 0 ≤ ∑ x ∈ (X j).w.support, (X j).w x * (x - baseline (X j)) :=
      Finset.sum_nonneg fun x hx => mul_nonneg ((X j).nonneg x) (sub_nonneg.2 (base_le (X j) hx))
    rw [g_smul hg h2, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 (g_nonneg hg _)
  -- pointwise domination
  have hpt : EX X (fun x => g (∑ j, x j • a j)) ≤
      EX X (fun x => ((1 + δ) * g (∑ j, cm (X j) (key j) (x j) • a j) +
        δ * g (∑ j, (if baseline (X j) < x j then ν j else 0) • a j)) +
        ∑ j, Tl (X j) r (x j) * g (a j)) := by
    refine EX_mono X fun x hx => ?_
    have hx0 : 0 ≤ ∑ j, x j • a j :=
      Finset.sum_nonneg fun j _ => smul_nonneg (x_nonneg (X j) (hx j)) (ha j)
    have h1 : ∑ j, x j • a j ≤ ((1 + δ) • ∑ j, cm (X j) (key j) (x j) • a j) +
        (δ • ∑ j, (if baseline (X j) < x j then ν j else 0) • a j) + ∑ j, Tl (X j) r (x j) • a j := by
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [smul_smul, smul_smul, ← add_smul, ← add_smul]
      exact smul_le_smul_of_nonneg_right (dom (X j) r δ hδ (hx j)) (ha j)
    refine (hg.2.2.2 _ _ hx0 h1).trans ((hg.2.2.1 _ _).trans (add_le_add ((hg.2.2.1 _ _).trans ?_) ?_))
    · rw [g_smul hg (by linarith), g_smul hg hδ.le]
    · refine (g_sum hg _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
      exact g_smul hg (hT0 j _) _
  refine hpt.trans ?_
  rw [EX_add, EX_add, EX_mul, EX_mul, EX_sum]
  have h5 : ∑ i, EX X (fun x => Tl (X i) r (x i) * g (a i)) =
      ∑ j, (∑ x ∈ (X j).w.support, (X j).w x * Tl (X j) r x) * g (a j) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [EX_one X i (fun y => Tl (X i) r y * g (a i)), Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [h5]
  have h6 := mul_le_mul_of_nonneg_left hact hδ.le
  linarith

/-- summing the tails: horizon or rank -/
theorem tail_sum (hg : IsMonotoneNorm g) (X : Fin n → Law) (a : Fin n → Fin d → ℝ) (ha : ∀ j, 0 ≤ a j) :
    let c : Fin n → Fin d → ℝ := fun j => (∑ x ∈ (X j).w.support, (X j).w x * (x - baseline (X j))) • a j
    (∑ j, g (c j) ≤ n * g (∑ j, mean (X j) • a j)) ∧
    (∑ j, g (c j) ≤ 2 * dirRank a * g (∑ j, mean (X j) • a j)) := by
  intro c
  have hs0 : ∀ j, 0 ≤ ∑ x ∈ (X j).w.support, (X j).w x * (x - baseline (X j)) := fun j =>
    Finset.sum_nonneg fun x hx => mul_nonneg ((X j).nonneg x) (sub_nonneg.2 (base_le (X j) hx))
  have hc0 : ∀ j, 0 ≤ c j := fun j => smul_nonneg (hs0 j) (ha j)
  have hcm : ∀ j, c j ≤ mean (X j) • a j := by
    intro j
    refine smul_le_smul_of_nonneg_right ?_ (ha j)
    rw [mean_eq]
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ ((X j).nonneg x)
    linarith [base_nonneg (X j)]
  have hm0 : ∀ j, 0 ≤ mean (X j) • a j := fun j => (hc0 j).trans (hcm j)
  constructor
  · calc ∑ j, g (c j) ≤ ∑ _j : Fin n, g (∑ j, mean (X j) • a j) := by
          refine Finset.sum_le_sum fun j _ => hg.2.2.2 _ _ (hc0 j) ((hcm j).trans ?_)
          exact Finset.single_le_sum (f := fun j => mean (X j) • a j) (fun i _ => hm0 i)
            (Finset.mem_univ j)
      _ = _ := by simp
  · have h1 := rank_sum hg c hc0 (dirRank a) (by
      unfold dirRank
      refine Submodule.finrank_mono (Submodule.span_le.2 ?_)
      rintro _ ⟨j, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
    refine h1.trans (mul_le_mul_of_nonneg_left (hg.2.2.2 _ _ (Finset.sum_nonneg fun j _ => hc0 j)
      (Finset.sum_le_sum fun j _ => hcm j)) (by positivity))

lemma two_logb {y : ℝ} (hy : 0 < y) : (2⁻¹ : ℝ) ^ ⌈Real.logb 2 y⌉₊ ≤ 1 / y := by
  have h1 : y ≤ 2 ^ ⌈Real.logb 2 y⌉₊ := by
    have := Nat.le_ceil (Real.logb 2 y)
    rw [Real.logb_le_iff_le_rpow (by norm_num) hy, Real.rpow_natCast] at this
    exact this
  rw [inv_pow, ← one_div]
  exact one_div_le_one_div_of_le hy h1

lemma logb_ge {y : ℝ} (k : ℕ) (hy : 2 ^ k ≤ y) : k ≤ ⌈Real.logb 2 y⌉₊ := by
  have h0 : (0 : ℝ) < 2 ^ k := by positivity
  have h1 : (k : ℝ) ≤ Real.logb 2 y := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (lt_of_lt_of_le h0 hy), Real.rpow_natCast]; exact hy
  exact_mod_cast h1.trans (Nat.le_ceil _)

/-- **Proposition 7.3, contract** -/
theorem struct_contract (ε : ℚ) (h0 : 0 < ε) (h1 : ε ≤ 1) (R : Resource)
    (hR1 : ∀ N : ℕ, R = .horizon N → 1 ≤ N) (hR2 : ∀ q : ℕ, R = .rank q → 2 ≤ q)
    (hR3 : ∀ N q : ℕ, R = .both N q → 1 ≤ N ∧ 2 ≤ q) :
    Contract (structMap ε R) R IsLatticeLC (1 + ε) := by
  intro d n X a hX ha hadm g hg
  have hε : (0 : ℝ) < ε := by exact_mod_cast h0
  have hε1 : (ε : ℝ) ≤ 1 := by exact_mod_cast h1
  set δ : ℝ := (ε : ℝ) / 4 with hδd
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 4 := by rw [hδd]; linarith
  have e1 : ∀ j, structMap ε R (X j) = cellReplace (X j) (sK (X j) (structR ε R) δ) := fun j =>
    tailMap_eq (X j) _ _ _
  have e2 : (fun j => structMap ε R (X j)) = fun j => cellReplace (X j) (sK (X j) (structR ε R) δ) :=
    funext e1
  rw [e2]
  refine ⟨contract_low hg X a (fun j => sK (X j) (structR ε R) δ), ?_⟩
  have e3 : (1 : ℝ) + ε = 1 + 4 * δ := by rw [hδd]; ring
  rw [e3]
  obtain ⟨t1, t2⟩ := tail_sum hg X a ha
  have hG : 0 ≤ g (∑ j, mean (X j) • a j) := g_nonneg hg _
  set G := g (∑ j, mean (X j) • a j)
  set s := ∑ j, g ((∑ x ∈ (X j).w.support, (X j).w x * (x - baseline (X j))) • a j)
  -- horizon estimate
  have hhor : ∀ N : ℕ, 1 ≤ N → n ≤ N → 2 ≤ ⌈Real.logb 2 (N / δ)⌉₊ ∧
      2 * (2⁻¹ : ℝ) ^ ⌈Real.logb 2 (N / δ)⌉₊ * s ≤ 2 * δ * G := by
    intro N hN hnN
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hnN' : (n : ℝ) ≤ N := by exact_mod_cast hnN
    refine ⟨logb_ge 2 ?_, ?_⟩
    · rw [le_div_iff₀ hδ]; nlinarith
    · have a1 := two_logb (y := N / δ) (by positivity)
      rw [one_div_div] at a1
      have a2 : s ≤ N * G := t1.trans (mul_le_mul_of_nonneg_right hnN' hG)
      calc _ ≤ 2 * (2⁻¹ : ℝ) ^ ⌈Real.logb 2 (N / δ)⌉₊ * (N * G) :=
            mul_le_mul_of_nonneg_left a2 (by positivity)
        _ ≤ 2 * (δ / N) * (N * G) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by field_simp
  have hrank : ∀ q : ℕ, 2 ≤ q → dirRank a ≤ q → 2 ≤ 2 * ⌈Real.logb 2 (12 * q / δ)⌉₊ ∧
      2 * (2⁻¹ : ℝ) ^ (2 * ⌈Real.logb 2 (12 * q / δ)⌉₊) * s ≤ 2 * δ * G := by
    intro q hq hrk
    have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have hrk' : (dirRank a : ℝ) ≤ q := by exact_mod_cast hrk
    have hge : 1 ≤ ⌈Real.logb 2 (12 * q / δ)⌉₊ := logb_ge 1 (by rw [le_div_iff₀ hδ]; nlinarith)
    refine ⟨by omega, ?_⟩
    have a1 := two_logb (y := 12 * q / δ) (by positivity)
    rw [one_div_div] at a1
    have a3 : (2⁻¹ : ℝ) ^ (2 * ⌈Real.logb 2 (12 * q / δ)⌉₊) ≤ (δ / (12 * q)) ^ 2 := by
      rw [mul_comm, pow_mul]; exact pow_le_pow_left₀ (by positivity) a1 2
    have a2 : s ≤ 2 * q * G := t2.trans (by gcongr)
    calc _ ≤ 2 * (2⁻¹ : ℝ) ^ (2 * ⌈Real.logb 2 (12 * q / δ)⌉₊) * (2 * q * G) :=
          mul_le_mul_of_nonneg_left a2 (by positivity)
      _ ≤ 2 * (δ / (12 * q)) ^ 2 * (2 * q * G) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 2 * δ * G * (δ / (72 * q)) := by field_simp; ring
      _ ≤ 2 * δ * G * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_one (by positivity)]; linarith
      _ = _ := by ring
  have hfin : 2 ≤ structR ε R ∧ 2 * (2⁻¹ : ℝ) ^ structR ε R * s ≤ 2 * δ * G := by
    cases R with
    | horizon N => exact hhor N (hR1 N rfl) hadm
    | rank q => exact hrank q (hR2 q rfl) hadm
    | both N q =>
      have a1 := hhor N (hR3 N q rfl).1 hadm.1
      have a2 := hrank q (hR3 N q rfl).2 hadm.2
      change 2 ≤ min _ _ ∧ 2 * (2⁻¹ : ℝ) ^ min _ _ * s ≤ 2 * δ * G
      rcases min_choice (⌈Real.logb 2 (N / ((ε : ℝ) / 4))⌉₊)
        (2 * ⌈Real.logb 2 (12 * q / ((ε : ℝ) / 4))⌉₊) with h | h
      · rw [h]; exact a1
      · rw [h]; exact a2
  exact contract_up hg X a ha (fun j => (hX j).2) _ hfin.1 δ hδ hfin.2

/-- **Proposition 7.3, output and number of atoms** -/
theorem struct_out (ε : ℚ) (h0 : 0 < ε) (R : Resource) (X : Law) (hX : IsLatticeLC X) :
    IsGoodOutput X (structMap ε R X) ∧ ((structMap ε R X).w.support.card : ℝ) ≤
      3 + ⌈Real.logb (1 + (ε : ℝ) / 4) (3 * structR ε R / ((ε : ℝ) / 4))⌉₊ := by
  have hε : (0 : ℝ) < ε := by exact_mod_cast h0
  set δ : ℝ := (ε : ℝ) / 4 with hδd
  have hδ : 0 < δ := by positivity
  set r := structR ε R
  have e1 : structMap ε R X = cellReplace X (sK X r δ) := tailMap_eq X _ _ _
  rw [e1]
  obtain ⟨b, Δ, h, p, hrep, hlc⟩ := hX
  refine ⟨⟨cr_rat X _ (lat_rat hrep), cr_condMean X _, cr_mean X _, fun t ht => ?_⟩, ?_⟩
  · rw [cr_point X _ (by rw [ht]; exact (Finset.card_le_card Finsupp.support_single_subset).trans (by simp))]
    exact ht
  · set L := ⌈Real.logb (1 + δ) (3 * r / δ)⌉₊
    have hsub : X.w.support.image (sK X r δ) ⊆
        ({-2, -1, -3} : Finset ℤ) ∪ (Finset.range L).image (fun i : ℕ => (i : ℤ)) := by
      intro k hk
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hk
      rw [Finset.mem_union]
      rcases sK_spec X r δ hδ hx with g | g | g | ⟨g, g1, i, g2, g3, g4⟩
      · left; rw [g.2]; simp
      · left; rw [g.2.2]; simp
      · left; rw [g.2.2.2]; simp
      · right
        rw [g2]
        refine Finset.mem_image_of_mem _ (Finset.mem_range.2 ?_)
        have hν := act_pos X hx g
        have a1 : (1 + δ) ^ i < 3 * r / δ := by
          rw [lt_div_iff₀ hδ]
          have a2 := lt_of_le_of_lt g3 g1
          have a3 : ((1 + δ) ^ i * δ) * activeMean X (baseline X) < (3 * r) * activeMean X (baseline X) := by
            linarith
          exact lt_of_mul_lt_mul_right a3 hν.le
        have a4 : (i : ℝ) < Real.logb (1 + δ) (3 * r / δ) := by
          rw [Real.lt_logb_iff_rpow_lt (by linarith) (lt_trans (by positivity) a1), Real.rpow_natCast]
          exact a1
        exact (Nat.cast_lt (α := ℝ)).1 (lt_of_lt_of_le a4 (Nat.le_ceil _))
    have hc : (cellReplace X (sK X r δ)).w.support.card ≤ 3 + L := by
      refine (cr_card X _).trans ((Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_))
      refine add_le_add Finset.card_le_three ?_
      exact Finset.card_image_le.trans (by simp)
    exact_mod_cast hc

end contract
section cutsS
variable (X : Law)

lemma cr_congr (k1 k2 : ℝ → ℤ)
    (h : ∀ x ∈ X.w.support, ∀ y ∈ X.w.support, (k1 x = k1 y ↔ k2 x = k2 y)) :
    cellReplace X k1 = cellReplace X k2 := by
  apply law_ext
  rw [cr_w, cr_w]
  unfold WW
  refine Finset.sum_congr rfl fun x hx => ?_
  have hf : X.w.support.filter (fun y => k1 y = k1 x) = X.w.support.filter (fun y => k2 y = k2 x) := by
    ext y
    simp only [Finset.mem_filter]
    exact and_congr_right fun hy => h y hy x hx
  have : cm X k1 x = cm X k2 x := by unfold cm cellMean; rw [hf]
  rw [this]

lemma Gr_base : Gr X (baseline X) = activity X (baseline X) := rfl

lemma Gr_lt_act {x : ℝ} (hx : x ∈ X.w.support) (hb : baseline X < x) :
    Gr X x < activity X (baseline X) := by
  unfold Gr activity
  refine Finset.sum_lt_sum_of_subset (i := x) (fun y hy => ?_) (Finset.mem_filter.2 ⟨hx, hb⟩)
    (fun h => lt_irrefl _ (Finset.mem_filter.1 h).2) (w_pos X hx) fun y _ _ => X.nonneg y
  rw [Finset.mem_filter] at hy ⊢
  exact ⟨hy.1, hb.trans hy.2⟩

/-- the cut lists reproduce the cells of the structured map -/
theorem cuts_struct (r : ℕ) (δ : ℝ) (hδ : 0 < δ) (A : List ℚ) (I : List ℕ) (b p top : ℚ)
    (hb : (b : ℝ) = baseline X) (hp : (p : ℝ) = activity X (baseline X))
    (htop : (top : ℝ) = baseline X + max (δ * activeMean X (baseline X)) (3 * activeMean X (baseline X) * r))
    (hA : ∀ c ∈ A, c = top ∨ ∃ i ∈ I, (c : ℝ) = baseline X + δ * activeMean X (baseline X) * (1 + δ) ^ i)
    (hA' : top ∈ A) (hA'' : ∀ i ∈ I, ∃ c ∈ A, (c : ℝ) =
      baseline X + δ * activeMean X (baseline X) * (1 + δ) ^ i)
    (hI : ∀ i, i ∈ I ↔ (1 + δ) ^ i * δ < 3 * r) :
    cellReplace X (KR X A [] [(b, b + 1, p)]) = cellReplace X (sK X r δ) := by
  set β := baseline X
  set ν := activeMean X β
  have hρ : (1 : ℝ) ≤ 1 + δ := by linarith
  -- truth of the cuts above the baseline
  have T1 : ∀ x ∈ X.w.support, β < x → ((top : ℝ) ≤ x ↔ sK X r δ x = -3) := by
    intro x hx hbx
    have hν : 0 < ν := act_pos X hx hbx
    rw [htop]
    rcases sK_spec X r δ hδ hx with g | g | g | ⟨g, g1, i, g2, g3, g4⟩
    · exact absurd g.1 hbx.ne'
    · rw [g.2.2]
      refine ⟨fun h => ?_, fun h => by omega⟩
      have := le_max_left (δ * ν) (3 * ν * r)
      linarith [g.2.1]
    · rw [g.2.2.2]
      refine ⟨fun _ => rfl, fun _ => ?_⟩
      have := max_le g.2.1 g.2.2.1
      linarith
    · rw [g2]
      refine ⟨fun h => ?_, fun h => by omega⟩
      have := le_max_right (δ * ν) (3 * ν * r)
      linarith
  have T2 : ∀ x ∈ X.w.support, β < x → ∀ i ∈ I, (β + δ * ν * (1 + δ) ^ i ≤ x ↔
      (sK X r δ x = -3 ∨ (i : ℤ) ≤ sK X r δ x)) := by
    intro x hx hbx i hi
    have hν : 0 < ν := act_pos X hx hbx
    have hi' := (hI i).1 hi
    have hp1 : 1 ≤ (1 + δ) ^ i := one_le_pow₀ hρ
    have hδν : 0 < δ * ν := by positivity
    rcases sK_spec X r δ hδ hx with g | g | g | ⟨g, g1, j, g2, g3, g4⟩
    · exact absurd g.1 hbx.ne'
    · rw [g.2.2]
      refine ⟨fun h => ?_, fun h => by omega⟩
      nlinarith [g.2.1]
    · rw [g.2.2.2]
      refine ⟨fun _ => Or.inl rfl, fun _ => ?_⟩
      have h1 : δ * ν * (1 + δ) ^ i ≤ 3 * ν * r := by nlinarith
      linarith [g.2.2.1]
    · rw [g2]
      constructor
      · intro h
        right
        by_contra hc
        have hij : j + 1 ≤ i := by omega
        have h1 : (1 + δ) ^ (j + 1) ≤ (1 + δ) ^ i := pow_le_pow_right₀ hρ hij
        have := mul_le_mul_of_nonneg_left h1 hδν.le
        linarith
      · rintro (h | h)
        · omega
        · have hij : i ≤ j := by omega
          have h1 : (1 + δ) ^ i ≤ (1 + δ) ^ j := pow_le_pow_right₀ hρ hij
          have := mul_le_mul_of_nonneg_left h1 hδν.le
          linarith
  have T3 : ∀ x ∈ X.w.support, ((((b + 1 : ℚ) : ℝ) ≤ x ∨ ((b : ℝ) ≤ x ∧ Gr X x < (p : ℝ))) ↔ β < x) := by
    intro x hx
    push_cast
    rw [hb, hp]
    constructor
    · rintro (h | ⟨h, h'⟩)
      · linarith
      · refine lt_of_le_of_ne h fun e => ?_
        rw [← e] at h'
        exact lt_irrefl _ h'
    · intro h; exact Or.inr ⟨h.le, Gr_lt_act X hx h⟩
  have key : ∀ x ∈ X.w.support, ∀ y ∈ X.w.support, x ≤ y →
      (KR X A [] [(b, b + 1, p)] x = KR X A [] [(b, b + 1, p)] y ↔ sK X r δ x = sK X r δ y) := by
    intro x hx y hy hxy
    constructor
    · intro e
      obtain ⟨kA, -, kD⟩ := (KR_mono X A [] [(b, b + 1, p)] hxy).2 e
      by_cases hby : β < y
      · have hbx : β < x := (T3 x hx).1 (kD _ (List.mem_singleton.2 rfl) ((T3 y hy).2 hby))
        have hν : 0 < ν := act_pos X hx hbx
        have hδν : 0 < δ * ν := by positivity
        rcases sK_spec X r δ hδ hy with g | g | g | ⟨g, g1, j, g2, g3, g4⟩
        · exact absurd g.1 hby.ne'
        · rcases sK_spec X r δ hδ hx with f | f | f | ⟨f, f1, i, f2, f3, f4⟩
          · exact absurd f.1 hbx.ne'
          · rw [f.2.2, g.2.2]
          · linarith [f.2.1, g.2.1]
          · have hp1 : 1 ≤ (1 + δ) ^ i := one_le_pow₀ hρ
            nlinarith [g.2.1]
        · rw [g.2.2.2]
          exact (T1 x hx hbx).1 (kA _ hA' ((T1 y hy hby).2 g.2.2.2))
        · have hjI : j ∈ I := by
            rw [hI]
            have h1 : ((1 + δ) ^ j * δ) * ν < (3 * r) * ν := by
              have : δ * ν * (1 + δ) ^ j < 3 * ν * r := lt_of_le_of_lt g3 g1
              linarith
            exact lt_of_mul_lt_mul_right h1 hν.le
          obtain ⟨c, hc, hc'⟩ := hA'' j hjI
          have h1 := kA c hc (by rw [hc']; exact (T2 y hy hby j hjI).2 (Or.inr (by rw [g2])))
          rw [hc'] at h1
          rcases sK_spec X r δ hδ hx with f | f | f | ⟨f, f1, i, f2, f3, f4⟩
          · exact absurd f.1 hbx.ne'
          · have hp1 : 1 ≤ (1 + δ) ^ j := one_le_pow₀ hρ
            nlinarith [f.2.1]
          · linarith [f.2.2.1]
          · rw [f2, g2]
            rcases (T2 x hx hbx j hjI).1 h1 with h2 | h2
            · rw [f2] at h2; omega
            · rw [f2] at h2
              by_contra hne
              have hij : j + 1 ≤ i := by omega
              have h3 : (1 + δ) ^ (j + 1) ≤ (1 + δ) ^ i := pow_le_pow_right₀ hρ hij
              have := mul_le_mul_of_nonneg_left h3 hδν.le
              linarith
      · have h1 : y = β := le_antisymm (not_lt.1 hby) (base_le X hy)
        have h2 : x = β := le_antisymm (hxy.trans h1.le) (base_le X hx)
        rw [h1, h2]
    · intro e
      by_cases hbx : β < x
      · have hby : β < y := lt_of_lt_of_le hbx hxy
        have c1 : A.countP (fun c : ℚ => decide ((c : ℝ) ≤ x)) = A.countP (fun c : ℚ => decide ((c : ℝ) ≤ y)) := by
          refine List.countP_congr fun c hc => ?_
          simp only [decide_eq_true_eq]
          rcases hA c hc with rfl | ⟨i, hi, hc'⟩
          · rw [T1 x hx hbx, T1 y hy hby, e]
          · rw [hc', T2 x hx hbx i hi, T2 y hy hby i hi, e]
        have c2 : [(b, b + 1, p)].countP (fun d : ℚ × ℚ × ℚ =>
              decide ((d.2.1 : ℝ) ≤ x ∨ ((d.1 : ℝ) ≤ x ∧ Gr X x < d.2.2))) =
            [(b, b + 1, p)].countP (fun d : ℚ × ℚ × ℚ =>
              decide ((d.2.1 : ℝ) ≤ y ∨ ((d.1 : ℝ) ≤ y ∧ Gr X y < d.2.2))) := by
          refine List.countP_congr fun c hc => ?_
          rw [List.mem_singleton] at hc
          subst hc
          simp only [decide_eq_true_eq]
          rw [T3 x hx, T3 y hy]
          exact ⟨fun _ => hby, fun _ => hbx⟩
        unfold KR
        rw [c1, c2]; simp
      · have h2 : x = β := le_antisymm (not_lt.1 hbx) (base_le X hx)
        have h3 := (sK_base X r δ hδ hx).2 h2
        rw [h3] at e
        have h4 := (sK_base X r δ hδ hy).1 e.symm
        rw [h2, h4]
  refine cr_congr X _ _ fun x hx y hy => ?_
  rcases le_total x y with h | h
  · exact key x hx y hy h
  · rw [eq_comm, key y hy x hx h, eq_comm]

end cutsS

section statsS
open Turing.MultiTapeTM ComputableInPolyTime

def Lq (l : List (ℚ × ℚ)) (x : ℚ) : ℚ := ((l.filter fun z => decide (z.1 < x)).map fun z => z.2).sum
def bq (l : List (ℚ × ℚ)) : ℚ :=
  ((l.filter fun z => decide (Lq l z.1 = 0)).map fun z => z.1 * z.2).sum /
    ((l.filter fun z => decide (Lq l z.1 = 0)).map fun z => z.2).sum
def pq (l : List (ℚ × ℚ)) : ℚ := Gq l (bq l)
def nq (l : List (ℚ × ℚ)) : ℚ := (muq l - bq l) / pq l

lemma Lq_cast {l : List (ℚ × ℚ)} {X : Law} (hl : IsListRep l X) (x : ℚ) :
    ∑ y ∈ X.w.support with y < (x : ℝ), X.w y = Lq l x := by
  have h1 := LI hl (fun y => if y < (x : ℝ) then 1 else 0)
  simp only [mul_ite, mul_zero, mul_one, ← Finset.sum_filter] at h1
  unfold Lq
  rw [h1, cast_sum, sum_filter_map]
  congr 1
  refine List.map_congr_left fun z hz => ?_
  simp only [Rat.cast_lt, decide_eq_true_eq]

lemma bq_cast {l : List (ℚ × ℚ)} {X : Law} (hl : IsListRep l X) : (bq l : ℝ) = baseline X := by
  set φ : ℝ → Prop := fun x => ∑ y ∈ X.w.support with y < x, X.w y = 0
  have hφ : ∀ x ∈ X.w.support, φ x ↔ x = baseline X := by
    intro x hx
    constructor
    · intro h
      by_contra hne
      have hb : baseline X < x := lt_of_le_of_ne (base_le X hx) (Ne.symm hne)
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => X.nonneg y)).1 h (baseline X)
        (Finset.mem_filter.2 ⟨(base_least X).1, hb⟩)
      exact (w_pos X (base_least X).1).ne' this
    · intro h
      refine Finset.sum_eq_zero fun y hy => ?_
      rw [Finset.mem_filter] at hy
      exact absurd (base_le X hy.1) (not_le.2 (h ▸ hy.2))
  have hz : ∀ z : ℚ × ℚ, (φ z.1 ↔ Lq l z.1 = 0) := by
    intro z
    simp only [φ]
    rw [Lq_cast hl]; exact_mod_cast Iff.rfl
  have hbs := (base_least X).1
  have h1 : (((l.filter fun z => decide (Lq l z.1 = 0)).map fun z => z.1 * z.2).sum : ℚ) =
      baseline X * X.w (baseline X) := by
    have h2 := LI hl (fun x => if φ x then x else 0)
    rw [cast_sum, sum_filter_map]
    have h3 : (l.map fun z => if decide (Lq l z.1 = 0) = true then ((z.1 * z.2 : ℚ) : ℝ) else 0) =
        l.map fun z => (z.2 : ℝ) * (if φ z.1 then (z.1 : ℝ) else 0) := by
      refine List.map_congr_left fun z _ => ?_
      simp only [decide_eq_true_eq, hz z]
      split_ifs <;> push_cast <;> ring
    rw [h3, ← h2, Finset.sum_eq_single (baseline X)]
    · rw [if_pos ((hφ _ hbs).2 rfl)]; ring
    · intro x hx hne; rw [if_neg (fun h => hne ((hφ x hx).1 h)), mul_zero]
    · intro h; exact absurd hbs h
  have h1' : (((l.filter fun z => decide (Lq l z.1 = 0)).map fun z => z.2).sum : ℚ) =
      X.w (baseline X) := by
    have h2 := LI hl (fun x => if φ x then 1 else 0)
    rw [cast_sum, sum_filter_map]
    have h3 : (l.map fun z => if decide (Lq l z.1 = 0) = true then (z.2 : ℝ) else 0) =
        l.map fun z => (z.2 : ℝ) * (if φ z.1 then 1 else 0) := by
      refine List.map_congr_left fun z _ => ?_
      simp only [decide_eq_true_eq, hz z]
      split_ifs <;> ring
    rw [h3, ← h2, Finset.sum_eq_single (baseline X)]
    · rw [if_pos ((hφ _ hbs).2 rfl)]; ring
    · intro x hx hne; rw [if_neg (fun h => hne ((hφ x hx).1 h)), mul_zero]
    · intro h; exact absurd hbs h
  unfold bq
  rw [Rat.cast_div, h1, h1', mul_div_cancel_right₀ _ (w_pos X hbs).ne']

lemma pq_cast {l : List (ℚ × ℚ)} {X : Law} (hl : IsListRep l X) :
    (pq l : ℝ) = activity X (baseline X) := by
  unfold pq; rw [← Gq_cast hl, bq_cast hl]; rfl

lemma nq_cast {l : List (ℚ × ℚ)} {X : Law} (hl : IsListRep l X) :
    (nq l : ℝ) = activeMean X (baseline X) := by
  unfold nq activeMean
  rw [Rat.cast_div, Rat.cast_sub, pq_cast hl, bq_cast hl, ← muq_cast hl]
  congr 1
  simp only [sub_mul, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, X.sum_one, mul_one]; rfl

/-- ceiling of the binary logarithm of a nonnegative rational -/
def lgq (y : ℚ) : ℕ := ((List.range (sz y)).filter fun i => decide ((2 : ℚ) ^ i < y)).length

lemma lt_two_sz {y : ℚ} (hy : 0 ≤ y) : y < 2 ^ sz y := by
  have h1 : y ≤ y.num.natAbs := by
    have h2 : (0 : ℤ) ≤ y.num := Rat.num_nonneg.2 hy
    have h3 : ((y.num.natAbs : ℤ) : ℚ) = (y.num : ℚ) := by rw [Int.natAbs_of_nonneg h2]
    have h4 : ((y.num.natAbs : ℕ) : ℚ) = (y.num : ℚ) := by rw [← h3]; simp
    rw [h4]
    conv_lhs => rw [← Rat.num_div_den y]
    refine div_le_self (by exact_mod_cast h2) ?_
    exact_mod_cast y.pos
  refine lt_of_le_of_lt h1 ?_
  have : sz y = (y.num.natAbs).size := by unfold sz; rw [Nat.size_eq_bits_len]
  rw [this]; exact_mod_cast Nat.lt_size_self _

lemma lgq_eq {y : ℚ} (hy : 0 ≤ y) : lgq y = ⌈Real.logb 2 (y : ℝ)⌉₊ := by
  obtain ⟨m, h1, h2, h3⟩ := seg (fun i => (2 : ℚ) ^ i < y) (sz y)
    (fun i j hij h => lt_of_le_of_lt (pow_le_pow_right₀ (by norm_num) hij) h)
    (not_lt.2 (lt_two_sz hy).le)
  have e : lgq y = m := by unfold lgq; rw [h1, List.length_range]
  rw [e]
  have h2' : (y : ℝ) ≤ 2 ^ m := by exact_mod_cast not_lt.1 h2
  rcases hy.eq_or_lt with h | h
  · subst h
    have : m = 0 := by
      by_contra hc
      have := h3 0 (Nat.pos_of_ne_zero hc)
      norm_num at this
    simp [this]
  · have h' : (0 : ℝ) < y := by exact_mod_cast h
    refine le_antisymm ?_ ?_
    · by_contra hc
      push Not at hc
      have a1 := h3 _ hc
      have a2 := Nat.le_ceil (Real.logb 2 (y : ℝ))
      rw [Real.logb_le_iff_le_rpow (by norm_num) h', Real.rpow_natCast] at a2
      have a3 : (2 : ℝ) ^ ⌈Real.logb 2 (y : ℝ)⌉₊ < y := by exact_mod_cast a1
      linarith
    · rw [Nat.ceil_le, Real.logb_le_iff_le_rpow (by norm_num) h', Real.rpow_natCast]; exact h2'

/-- the truncation level from the parameter list -/
def rq (ps : List ℚ) : ℕ :=
  if ps.getD 1 0 = 0 then lgq (ps.getD 2 0 / (ps.getD 0 0 / 4))
  else if ps.getD 1 0 = 1 then 2 * lgq (12 * ps.getD 2 0 / (ps.getD 0 0 / 4))
  else min (lgq (ps.getD 2 0 / (ps.getD 0 0 / 4))) (2 * lgq (12 * ps.getD 3 0 / (ps.getD 0 0 / 4)))

lemma rq_eq (ε : ℚ) (h0 : 0 < ε) (R : Resource) : rq (ε :: R.params) = structR ε R := by
  have a1 : ∀ N : ℕ, lgq ((N : ℚ) / (ε / 4)) = ⌈Real.logb 2 (N / ((ε : ℝ) / 4))⌉₊ := fun N => by
    rw [lgq_eq (by positivity)]; push_cast; rfl
  have a2 : ∀ q : ℕ, lgq (12 * (q : ℚ) / (ε / 4)) = ⌈Real.logb 2 (12 * q / ((ε : ℝ) / 4))⌉₊ := fun q => by
    rw [lgq_eq (by positivity)]; push_cast; rfl
  cases R with
  | horizon N => simp only [rq, Resource.params, structR, List.getD_cons_succ, List.getD_cons_zero]; simp [a1]
  | rank q => simp only [rq, Resource.params, structR, List.getD_cons_succ, List.getD_cons_zero]; simp [a2]
  | both N q =>
    simp only [rq, Resource.params, structR, List.getD_cons_succ, List.getD_cons_zero]
    rw [if_neg (by norm_num), if_neg (by norm_num), a1, a2]

abbrev InS := List ℚ × ℕ × List (ℚ × ℚ)
def dl (x : InS) : ℚ := x.1.getD 0 0 / 4
def IS (x : InS) : List ℕ := (List.range (4 * x.2.1 * sz (3 * rq x.1 / dl x))).filter fun i =>
  decide ((1 + dl x) ^ i * dl x < 3 * rq x.1)
def topS (x : InS) : ℚ := bq x.2.2 + max (dl x * nq x.2.2) (3 * nq x.2.2 * rq x.1)
def AS (x : InS) : List ℚ := topS x :: (IS x).map fun i => bq x.2.2 + dl x * nq x.2.2 * (1 + dl x) ^ i
def DS (x : InS) : List (ℚ × ℚ × ℚ) := [(bq x.2.2, bq x.2.2 + 1, pq x.2.2)]
def FS (x : InS) : List (ℚ × ℚ) :=
  if 0 < x.1.getD 0 0 ∧ x.1.getD 0 0 ≤ 1 then outL x.2.2 (AS x) [] (DS x) else x.2.2

theorem FS_rep (ε : ℚ) (h0 : 0 < ε) (h1 : ε ≤ 1) (R : Resource) {l : List (ℚ × ℚ)} {X : Law}
    (hl : IsListRep l X) : IsListRep (FS (ε :: R.params, ⌈1 / ε⌉₊, l)) (structMap ε R X) := by
  set x : InS := (ε :: R.params, ⌈1 / ε⌉₊, l) with hx
  have eε : x.1.getD 0 0 = ε := rfl
  have ed : dl x = ε / 4 := rfl
  have er : rq x.1 = structR ε R := rq_eq ε h0 R
  have hε : (0 : ℝ) < ε := by exact_mod_cast h0
  have hδ : (0 : ℝ) < (ε : ℝ) / 4 := by positivity
  have hδq : 0 < ε / 4 := by positivity
  have edr : (dl x : ℝ) = (ε : ℝ) / 4 := by rw [ed]; push_cast; rfl
  have e1 : structMap ε R X = cellReplace X (sK X (structR ε R) ((ε : ℝ) / 4)) := tailMap_eq X _ _ _
  have hFS : FS x = outL l (AS x) [] (DS x) := by
    unfold FS; rw [if_pos (by rw [eε]; exact ⟨h0, h1⟩)]
  rw [hFS, e1]
  have hrep := outL_rep hl (AS x) [] (DS x)
  have hcut := cuts_struct X (structR ε R) ((ε : ℝ) / 4) hδ (AS x) (IS x) (bq l) (pq l) (topS x)
    (bq_cast hl) (pq_cast hl) (by
      unfold topS
      rw [Rat.cast_add, Rat.cast_max]
      push_cast
      rw [edr, er]
      change (bq l : ℝ) + max ((ε : ℝ) / 4 * (nq l : ℝ)) (3 * (nq l : ℝ) * (structR ε R : ℝ)) = _
      rw [bq_cast hl, nq_cast hl])
    (fun c hc => by
      unfold AS at hc
      rcases List.mem_cons.1 hc with h | h
      · exact Or.inl h
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
        refine Or.inr ⟨i, hi, ?_⟩
        push_cast
        rw [edr]
        change (bq l : ℝ) + (ε : ℝ) / 4 * (nq l : ℝ) * _ = _
        rw [bq_cast hl, nq_cast hl])
    List.mem_cons_self
    (fun i hi => by
      refine ⟨_, List.mem_cons_of_mem _ (List.mem_map.2 ⟨i, hi, rfl⟩), ?_⟩
      push_cast
      rw [edr]
      change (bq l : ℝ) + (ε : ℝ) / 4 * (nq l : ℝ) * _ = _
      rw [bq_cast hl, nq_cast hl])
    (fun i => by
      have hiff : ((1 + ε / 4) ^ i * (ε / 4) < 3 * (structR ε R : ℚ)) ↔
          ((1 + (ε : ℝ) / 4) ^ i * ((ε : ℝ) / 4) < 3 * (structR ε R : ℝ)) := by
        rw [← Rat.cast_lt (K := ℝ)]; push_cast; exact Iff.rfl
      unfold IS
      rw [List.mem_filter, List.mem_range, decide_eq_true_eq, ed, er, hiff]
      refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      by_contra hc
      push Not at hc
      set y : ℚ := 3 * (structR ε R : ℚ) / (ε / 4) with hy
      have hy0 : 0 ≤ y := by positivity
      have b1 := two_le_pow (x := (ε : ℝ) / 4) (n := 4 * ⌈1 / ε⌉₊) hδ.le (by
        have h1 : 1 / ε ≤ (⌈1 / ε⌉₊ : ℚ) := Nat.le_ceil _
        rw [div_le_iff₀ h0] at h1
        have h2 : (1 : ℝ) ≤ (⌈1 / ε⌉₊ : ℝ) * ε := by exact_mod_cast h1
        push_cast; linarith) (sz y)
      have b2 : (1 + (ε : ℝ) / 4) ^ (4 * ⌈1 / ε⌉₊ * sz y) ≤ (1 + (ε : ℝ) / 4) ^ i :=
        pow_le_pow_right₀ (by linarith) hc
      have b3 : (y : ℝ) < 2 ^ sz y := by exact_mod_cast lt_two_sz hy0
      have b4 : (y : ℝ) * ((ε : ℝ) / 4) = 3 * (structR ε R : ℝ) := by
        rw [hy]; push_cast; field_simp
      have b5 : (y : ℝ) * ((ε : ℝ) / 4) < (1 + (ε : ℝ) / 4) ^ i * ((ε : ℝ) / 4) :=
        mul_lt_mul_of_pos_right (by linarith) hδ
      rw [b4] at b5
      linarith)
  rw [← hcut]
  exact hrep

section polyS
variable {γ : Type} {e : γ ↪ List Bool}

lemma pt_req {f g : γ → ℚ} (hf : PT f e rE) (hg : PT g e rE) :
    PT (fun x => decide (f x = g x)) e encBool := by
  have h := decide_and (rat_le' hf hg) (rat_le' hg hf)
  refine h.of_enc_eq fun x => congrArg encBool ?_
  rw [decide_eq_decide]; exact le_antisymm_iff

lemma pt_Lq {l : γ → List (ℚ × ℚ)} {x : γ → ℚ} (hl : PT l e eLaw) (hx : PT x e rE) :
    PT (fun a => Lq (l a) (x a)) e rE :=
  pt_sf (test := fun a z => decide (z.1 < x a)) hl
    (rat_lt' (snd _ _).fst' (hx.comp (fst _ _))) (snd _ _)

lemma pt_bq {l : γ → List (ℚ × ℚ)} (hl : PT l e eLaw) : PT (fun a => bq (l a)) e rE := by
  have ht : PT (fun p : γ × (ℚ × ℚ) => decide (Lq (l p.1) p.2.1 = 0)) (encPair e (encPair rE rE)) encBool :=
    pt_req (pt_Lq (hl.comp (fst _ _)) (snd _ _).fst') pt_c
  exact rat_div' (pt_sf (test := fun a z => decide (Lq (l a) z.1 = 0)) hl ht pt_F1)
    (pt_sf (test := fun a z => decide (Lq (l a) z.1 = 0)) hl ht (snd _ _))

lemma pt_pq {l : γ → List (ℚ × ℚ)} (hl : PT l e eLaw) : PT (fun a => pq (l a)) e rE :=
  pt_Gq hl (pt_bq hl)

lemma pt_nq {l : γ → List (ℚ × ℚ)} (hl : PT l e eLaw) : PT (fun a => nq (l a)) e rE :=
  rat_div' (rat_sub' (pt_muq hl) (pt_bq hl)) (pt_pq hl)

lemma pt_lgq {y : γ → ℚ} (hy : PT y e rE) : PT (fun a => lgq (y a)) e encUnary :=
  pt_len (filterWithInput (test := fun a (i : ℕ) => decide ((2 : ℚ) ^ i < y a)) (unary_range' (pt_sz hy))
    (rat_lt' (rat_two_pow' (snd _ _)) (hy.comp (fst _ _))))

lemma pt_rq {ps : γ → List ℚ} (hp : PT ps e (encList rE)) : PT (fun a => rq (ps a)) e encUnary := by
  have g := fun i => pt_get hp i
  have h1 : PT (fun a => lgq ((ps a).getD 2 0 / ((ps a).getD 0 0 / 4))) e encUnary :=
    pt_lgq (rat_div' (g 2) (rat_div' (g 0) pt_c))
  have h2 : ∀ i, PT (fun a => 2 * lgq (12 * (ps a).getD i 0 / ((ps a).getD 0 0 / 4))) e encUnary := fun i =>
    pt_umul (const 2) (pt_lgq (rat_div' (rat_mul' pt_c (g i)) (rat_div' (g 0) pt_c)))
  exact ite_decide (pt_req (g 1) pt_c) h1 (ite_decide (pt_req (g 1) pt_c) (h2 2)
    ((ComputableTidilyInPolyTime.unary_min.computableInPolyTime).comp (h1.prod (h2 3))))
end polyS

theorem p_FS : PT FS eIn eLaw := by
  have i1 : PT (fun x : InS => x.1) eIn (encList rE) := fst _ _
  have i2 : PT (fun x : InS => x.2.1) eIn encUnary := (snd _ _).fst'
  have i3 : PT (fun x : InS => x.2.2) eIn eLaw := (snd _ _).snd'
  have hε : PT (fun x : InS => x.1.getD 0 0) eIn rE := pt_get i1 0
  have hd : PT dl eIn rE := rat_div' hε pt_c
  have hr : PT (fun x : InS => rq x.1) eIn encUnary := pt_rq i1
  have hrq : PT (fun x : InS => (rq x.1 : ℚ)) eIn rE := pt_cast hr
  have hb := pt_bq i3
  have hn := pt_nq i3
  have hI : PT IS eIn (encList encUnary) :=
    filterWithInput (test := fun x (i : ℕ) => decide ((1 + dl x) ^ i * dl x < 3 * (rq x.1 : ℚ)))
      (unary_range' (pt_umul (pt_umul (const 4) i2) (pt_sz (rat_div' (rat_mul' pt_c hrq) hd))))
      (rat_lt' (rat_mul' (pt_pow (rat_add' pt_c (hd.comp (fst _ _))) (snd _ _)) (hd.comp (fst _ _)))
        (rat_mul' pt_c (hrq.comp (fst _ _))))
  have htop : PT topS eIn rE :=
    rat_add' hb (rat_max' (rat_mul' hd hn) (rat_mul' (rat_mul' pt_c hn) hrq))
  have hA : PT AS eIn (encList rE) := by
    have h1 : PT (fun x : InS => (IS x).map fun i => bq x.2.2 + dl x * nq x.2.2 * (1 + dl x) ^ i) eIn
        (encList rE) :=
      pt_map (f := fun (x : InS) (i : ℕ) => bq x.2.2 + dl x * nq x.2.2 * (1 + dl x) ^ i) hI
        (rat_add' (hb.comp (fst _ _)) (rat_mul' ((rat_mul' hd hn).comp (fst _ _))
          (pt_pow (rat_add' pt_c (hd.comp (fst _ _))) (snd _ _))))
    exact .of_tidy (ComputableTidilyInPolyTime.cons' htop.tidy h1.tidy)
  have hD : PT DS eIn (encList e3) :=
    .of_tidy (ComputableTidilyInPolyTime.cons' (hb.prod ((rat_add' hb pt_c).prod (pt_pq i3))).tidy
      (const (encIn := eIn) (encOut := encList e3) []).tidy)
  exact ite_decide (decide_and (rat_lt' pt_c hε) (rat_le' hε pt_c))
    (pt_outL i3 hA (const []) hD) i3

end statsS

end LLC

theorem solution :
    PolyLawMap (fun p : ℚ × Resource => p.1 :: p.2.params) (fun p => ⌈1 / p.1⌉₊) IsLatticeLC
        (fun p X => if 0 < p.1 ∧ p.1 ≤ 1 then structMap p.1 p.2 X else X) ∧
    ∀ ε : ℚ, 0 < ε → ε ≤ 1 → ∀ R : Resource,
      (∀ N : ℕ, R = .horizon N → 1 ≤ N) → (∀ q : ℕ, R = .rank q → 2 ≤ q) →
      (∀ N q : ℕ, R = .both N q → 1 ≤ N ∧ 2 ≤ q) →
      Contract (structMap ε R) R IsLatticeLC (1 + ε) ∧
      ∀ X : Law, IsLatticeLC X → IsGoodOutput X (structMap ε R X) ∧
        ((structMap ε R X).w.support.card : ℝ) ≤
          3 + ⌈Real.logb (1 + (ε : ℝ) / 4) (3 * structR ε R / ((ε : ℝ) / 4))⌉₊ := by
  refine ⟨⟨fun x => LLC.FS (x.1.1 :: x.1.2.params, ⌈1 / x.1.1⌉₊, x.2), ?_, ?_⟩, ?_⟩
  · exact LLC.poly_bridge (fun p : ℚ × Resource => p.1 :: p.2.params) (fun p => ⌈1 / p.1⌉₊) _ LLC.FS
      LLC.p_FS fun x => rfl
  · rintro ⟨ε, R⟩ l X _ hl
    by_cases h : 0 < ε ∧ ε ≤ 1
    · simp only [if_pos h]
      exact LLC.FS_rep ε h.1 h.2 R hl
    · simp only [if_neg h]
      have : LLC.FS (ε :: R.params, ⌈1 / ε⌉₊, l) = l := if_neg h
      rw [this]; exact hl
  · intro ε h0 h1 R hR1 hR2 hR3
    exact ⟨LLC.struct_contract ε h0 h1 R hR1 hR2 hR3, fun X hX => LLC.struct_out ε h0 R X hX⟩
