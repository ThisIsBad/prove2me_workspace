import Mathlib
import Definitions.Def_EthierKurtz_SDEState
import Definitions.Def_EthierKurtz_IsStandardBrownian
import Definitions.Def_GPhNGIDiffusion_EMError_Diffusion
import Definitions.Def_GPhNGIDiffusion_EMError_Distances
import Definitions.Def_UnifErgHW_Diffusion_Lyapunov
import Definitions.Def_SWSSNet_Diffusion_Network
import Definitions.Def_SWSSNet_Diffusion_Process

open Matrix MeasureTheory
open scoped NNReal ENNReal BigOperators

namespace Fa17


open Matrix
open scoped BigOperators

section

open SWSSNet.Diffusion

lemma bip_adj {I J : ℕ} (adj : Fin I → Fin J → Prop) (a b : Fin I ⊕ Fin J) :
    (bipGraph adj).Adj a b ↔
      (∃ i j, a = Sum.inl i ∧ b = Sum.inr j ∧ adj i j) ∨
      (∃ i j, a = Sum.inr j ∧ b = Sum.inl i ∧ adj i j) := by
  unfold bipGraph
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | ⟨i, j, h1, h2, h3⟩⟩
    · exact Or.inl h
    · exact Or.inr ⟨i, j, h2, h1, h3⟩
  · rintro (⟨i, j, rfl, rfl, h⟩ | ⟨i, j, rfl, rfl, h⟩)
    · exact ⟨by simp, Or.inl ⟨i, j, rfl, rfl, h⟩⟩
    · exact ⟨by simp, Or.inr ⟨i, j, rfl, rfl, h⟩⟩

/-- class indicator -/
noncomputable def ic {I J : ℕ} : Fin I ⊕ Fin J → Fin I → ℝ
  | Sum.inl i => Pi.single i 1
  | Sum.inr _ => 0

/-- pool indicator -/
noncomputable def ip {I J : ℕ} : Fin I ⊕ Fin J → Fin J → ℝ
  | Sum.inl _ => 0
  | Sum.inr j => -Pi.single j 1

@[simp] lemma ic_inl {I J : ℕ} (i : Fin I) : (ic (Sum.inl i : Fin I ⊕ Fin J)) = Pi.single i 1 := rfl
@[simp] lemma ic_inr {I J : ℕ} (j : Fin J) : (ic (Sum.inr j : Fin I ⊕ Fin J)) = 0 := rfl
@[simp] lemma ip_inl {I J : ℕ} (i : Fin I) : (ip (Sum.inl i : Fin I ⊕ Fin J)) = 0 := rfl
@[simp] lemma ip_inr {I J : ℕ} (j : Fin J) : (ip (Sum.inr j : Fin I ⊕ Fin J)) = -Pi.single j 1 := rfl

lemma sum_E_row {I J : ℕ} (i0 i : Fin I) (j0 : Fin J) :
    ∑ j, ((Pi.single i0 1 : Fin I → ℝ) i * (Pi.single j0 1 : Fin J → ℝ) j) = (Pi.single i0 1 : Fin I → ℝ) i := by
  rw [← Finset.mul_sum]; simp

lemma sum_E_col {I J : ℕ} (i0 : Fin I) (j0 j : Fin J) :
    ∑ i, ((Pi.single i0 1 : Fin I → ℝ) i * (Pi.single j0 1 : Fin J → ℝ) j) = (Pi.single j0 1 : Fin J → ℝ) j := by
  rw [← Finset.sum_mul]; simp

lemma walk_flow {I J : ℕ} (adj : Fin I → Fin J → Prop) {a b : Fin I ⊕ Fin J}
    (p : (bipGraph adj).Walk a b) :
    ∃ z : Fin I → Fin J → ℝ, (∀ i j, ¬ adj i j → z i j = 0) ∧
      (∀ i, ∑ j, z i j = ic a i - ic b i) ∧ (∀ j, ∑ i, z i j = ip a j - ip b j) := by
  induction p with
  | nil => exact ⟨0, fun _ _ _ => rfl, fun i => by simp, fun j => by simp⟩
  | @cons u v w h p ih =>
    obtain ⟨z, hz0, hzr, hzc⟩ := ih
    rcases (bip_adj adj u v).1 h with ⟨i0, j0, rfl, rfl, hadj⟩ | ⟨i0, j0, rfl, rfl, hadj⟩
    · refine ⟨fun i j => z i j + (Pi.single i0 1 : Fin I → ℝ) i * (Pi.single j0 1 : Fin J → ℝ) j, ?_, ?_, ?_⟩
      · intro i j hij
        simp only
        rw [hz0 i j hij]
        by_cases hi : i = i0
        · subst hi
          by_cases hj : j = j0
          · subst hj; exact absurd hadj hij
          · simp [Pi.single_apply, hj]
        · simp [Pi.single_apply, hi]
      · intro i
        rw [Finset.sum_add_distrib, hzr i, sum_E_row]
        simp only [ic_inl, ic_inr, Pi.zero_apply]; ring
      · intro j
        rw [Finset.sum_add_distrib, hzc j, sum_E_col]
        simp only [ip_inl, ip_inr, Pi.zero_apply, Pi.neg_apply]; ring
    · refine ⟨fun i j => z i j - (Pi.single i0 1 : Fin I → ℝ) i * (Pi.single j0 1 : Fin J → ℝ) j, ?_, ?_, ?_⟩
      · intro i j hij
        simp only
        rw [hz0 i j hij]
        by_cases hi : i = i0
        · subst hi
          by_cases hj : j = j0
          · subst hj; exact absurd hadj hij
          · simp [Pi.single_apply, hj]
        · simp [Pi.single_apply, hi]
      · intro i
        rw [Finset.sum_sub_distrib, hzr i, sum_E_row]
        simp only [ic_inl, ic_inr, Pi.zero_apply]; ring
      · intro j
        rw [Finset.sum_sub_distrib, hzc j, sum_E_col]
        simp only [ip_inl, ip_inr, Pi.zero_apply, Pi.neg_apply]; ring

lemma acyc_leaf {V : Type*} [Finite V] (H : SimpleGraph V) (h : H.IsAcyclic) {a b : V}
    (hab : H.Adj a b) : ∃ u v, H.Adj u v ∧ ∀ w, H.Adj u w → w = v := by
  have : Nonempty V := ⟨a⟩
  obtain ⟨u, v, p, hp, hmax⟩ := SimpleGraph.Walk.exists_isPath_forall_isPath_length_le_length H
  have hnil : ¬ p.Nil := by
    intro hn
    have h1 := hmax a b (SimpleGraph.Walk.cons hab SimpleGraph.Walk.nil)
      (by simp [SimpleGraph.Walk.isPath_def, hab.ne])
    simp [hn.length_eq_zero] at h1
  refine ⟨u, p.snd, p.adj_snd hnil, fun w hadj => ?_⟩
  apply h.eq_snd_of_adj_start hp hadj
  by_contra hw
  have h2 := hmax w v (SimpleGraph.Walk.cons hadj.symm p) (hp.cons hw)
  simp at h2

lemma circ_zero {I J : ℕ} (adj : Fin I → Fin J → Prop) (hac : (bipGraph adj).IsAcyclic)
    (z : Fin I → Fin J → ℝ) (hz0 : ∀ i j, ¬ adj i j → z i j = 0)
    (hr : ∀ i, ∑ j, z i j = 0) (hc : ∀ j, ∑ i, z i j = 0) : z = 0 := by
  by_contra hz
  obtain ⟨i1, j1, h1⟩ : ∃ i j, z i j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hz (funext fun i => funext fun j => hcon i j)
  let H : SimpleGraph (Fin I ⊕ Fin J) :=
    SimpleGraph.fromRel fun a b => ∃ i j, a = Sum.inl i ∧ b = Sum.inr j ∧ z i j ≠ 0
  have hHadj : ∀ a b, H.Adj a b ↔ (∃ i j, a = Sum.inl i ∧ b = Sum.inr j ∧ z i j ≠ 0) ∨
      (∃ i j, a = Sum.inr j ∧ b = Sum.inl i ∧ z i j ≠ 0) := by
    intro a b
    simp only [H, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨_, h | ⟨i, j, h1, h2, h3⟩⟩
      · exact Or.inl h
      · exact Or.inr ⟨i, j, h2, h1, h3⟩
    · rintro (⟨i, j, rfl, rfl, h⟩ | ⟨i, j, rfl, rfl, h⟩)
      · exact ⟨by simp, Or.inl ⟨i, j, rfl, rfl, h⟩⟩
      · exact ⟨by simp, Or.inr ⟨i, j, rfl, rfl, h⟩⟩
  have hle : H ≤ bipGraph adj := by
    intro a b hab
    rw [bip_adj]
    rcases (hHadj a b).1 hab with ⟨i, j, rfl, rfl, h⟩ | ⟨i, j, rfl, rfl, h⟩
    · exact Or.inl ⟨i, j, rfl, rfl, by by_contra hn; exact h (hz0 i j hn)⟩
    · exact Or.inr ⟨i, j, rfl, rfl, by by_contra hn; exact h (hz0 i j hn)⟩
  have hHac : H.IsAcyclic := hac.anti hle
  have hab : H.Adj (Sum.inl i1) (Sum.inr j1) := (hHadj _ _).2 (Or.inl ⟨i1, j1, rfl, rfl, h1⟩)
  obtain ⟨u, v, huv, huniq⟩ := acyc_leaf H hHac hab
  rcases (hHadj u v).1 huv with ⟨i0, j0, rfl, rfl, h0⟩ | ⟨i0, j0, rfl, rfl, h0⟩
  · have hsum := hr i0
    rw [Finset.sum_eq_single j0] at hsum
    · exact h0 hsum
    · intro j _ hj
      by_contra hne
      have := huniq (Sum.inr j) ((hHadj _ _).2 (Or.inl ⟨i0, j, rfl, rfl, hne⟩))
      exact hj (Sum.inr_injective this)
    · simp
  · have hsum := hc j0
    rw [Finset.sum_eq_single i0] at hsum
    · exact h0 hsum
    · intro i _ hi
      by_contra hne
      have := huniq (Sum.inl i) ((hHadj _ _).2 (Or.inr ⟨i, j0, rfl, rfl, hne⟩))
      exact hi (Sum.inl_injective this)
    · simp

variable {I J : ℕ}

lemma flow_unique (N : TreeNetwork I J) {α : Fin I → ℝ} {β : Fin J → ℝ} {z z' : Fin I → Fin J → ℝ}
    (hz : IsFlow N α β z) (hz' : IsFlow N α β z') : z = z' := by
  have := circ_zero N.adj N.isTree.isAcyclic (z - z')
    (fun i j h => by simp [hz.1 i j h, hz'.1 i j h])
    (fun i => by simp [Finset.sum_sub_distrib, hz.2.1, hz'.2.1])
    (fun j => by simp [Finset.sum_sub_distrib, hz.2.2, hz'.2.2])
  exact sub_eq_zero.1 this

lemma flowMap_eq (N : TreeNetwork I J) {α : Fin I → ℝ} {β : Fin J → ℝ} {z : Fin I → Fin J → ℝ}
    (hz : IsFlow N α β z) : flowMap N α β = z := by
  have h : ∃! z, IsFlow N α β z := ⟨z, hz, fun z' hz' => flow_unique N hz' hz⟩
  unfold flowMap
  rw [dif_pos h]
  exact flow_unique N h.exists.choose_spec hz

lemma flow_exists (N : TreeNetwork I J) (k : Fin I) (ĵ : Fin J) :
    IsFlow N (Pi.single k 1) (Pi.single ĵ 1) (flowMap N (Pi.single k 1) (Pi.single ĵ 1)) := by
  obtain ⟨p⟩ := N.isTree.connected.preconnected (Sum.inl k) (Sum.inr ĵ)
  obtain ⟨z, h0, hr, hc⟩ := walk_flow N.adj p
  have hz : IsFlow N (Pi.single k 1) (Pi.single ĵ 1) z :=
    ⟨h0, fun i => by rw [hr]; simp, fun j => by rw [hc]; simp⟩
  rw [flowMap_eq N hz]; exact hz

lemma flow_lin (N : TreeNetwork I J) (ĵ : Fin J) (α : Fin I → ℝ) :
    IsFlow N α (fun l => (∑ k, α k) * (Pi.single ĵ 1 : Fin J → ℝ) l)
      (fun i j => ∑ k, α k * flowMap N (Pi.single k 1) (Pi.single ĵ 1) i j) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j h
    exact Finset.sum_eq_zero fun k _ => by rw [(flow_exists N k ĵ).1 i j h, mul_zero]
  · intro i
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, (flow_exists N _ ĵ).2.1]
    simp [Pi.single_apply]
  · intro j
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, (flow_exists N _ ĵ).2.2]
    rw [Finset.sum_mul]

lemma drift_const (N : TreeNetwork I J) (hv : Fin I → ℝ) (î : Fin I) (ĵ : Fin J)
    (y : EuclideanSpace ℝ (Fin I)) :
    markovDrift N hv (fun _ => constCtrl î ĵ) y = WithLp.toLp 2
      (hv - B1 N ĵ *ᵥ (fun k => y k - max (∑ l, y l) 0 * (Pi.single î 1 : Fin I → ℝ) k)) := by
  set α : Fin I → ℝ := fun k => y k - max (∑ l, y l) 0 * (Pi.single î 1 : Fin I → ℝ) k with hα
  have hβ : (fun l => -(max (-(∑ k, y k)) 0 * (Pi.single ĵ 1 : Fin J → ℝ) l)) =
      (fun l => (∑ k, α k) * (Pi.single ĵ 1 : Fin J → ℝ) l) := by
    have hs : ∑ k, α k = ∑ l, y l - max (∑ l, y l) 0 := by
      simp [hα, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hs]
    funext l
    rcases le_total 0 (∑ l, y l) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  unfold markovDrift driftH constCtrl
  simp only
  rw [hβ, flowMap_eq N (flow_lin N ĵ α)]
  congr 1
  funext i
  simp only [Pi.sub_apply, mulVec, dotProduct, B1, Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end



open Matrix
open scoped BigOperators

section

variable {I : ℕ}

lemma quad_transpose (M : Matrix (Fin I) (Fin I) ℝ) (x : Fin I → ℝ) :
    x ⬝ᵥ Mᵀ *ᵥ x = x ⬝ᵥ M *ᵥ x := by
  rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]

lemma dot_transpose (M : Matrix (Fin I) (Fin I) ℝ) (x y : Fin I → ℝ) :
    x ⬝ᵥ Mᵀ *ᵥ y = y ⬝ᵥ M *ᵥ x := by
  rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]

lemma abs_dot_le (a v : Fin I → ℝ) : |a ⬝ᵥ v| ≤ (∑ i, |v i|) * ‖a‖ := by
  unfold dotProduct
  calc |∑ i, a i * v i| ≤ ∑ i, |a i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |v i| * ‖a‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul, mul_comm]
        have : |a i| ≤ ‖a‖ := by
          have := norm_le_pi_norm a i
          rwa [Real.norm_eq_abs] at this
        exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
    _ = (∑ i, |v i|) * ‖a‖ := by rw [Finset.sum_mul]

lemma abs_mulVec_le (M : Matrix (Fin I) (Fin I) ℝ) (b : Fin I → ℝ) (i : Fin I) :
    |(M *ᵥ b) i| ≤ (∑ j, |M i j|) * ‖b‖ := by
  have := abs_dot_le b (fun j => M i j)
  simpa [mulVec, dotProduct_comm] using this

lemma abs_quad_le (M : Matrix (Fin I) (Fin I) ℝ) (a b : Fin I → ℝ) :
    |a ⬝ᵥ M *ᵥ b| ≤ (∑ i, ∑ j, |M i j|) * ‖a‖ * ‖b‖ := by
  unfold dotProduct
  calc |∑ i, a i * (M *ᵥ b) i| ≤ ∑ i, |a i * (M *ᵥ b) i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ‖a‖ * ((∑ j, |M i j|) * ‖b‖) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul]
        have h1 : |a i| ≤ ‖a‖ := by
          have := norm_le_pi_norm a i
          rwa [Real.norm_eq_abs] at this
        exact mul_le_mul h1 (abs_mulVec_le M b i) (abs_nonneg _) (norm_nonneg _)
    _ = (∑ i, ∑ j, |M i j|) * ‖a‖ * ‖b‖ := by
        rw [← Finset.mul_sum, ← Finset.sum_mul]; ring

lemma norm_sq_le_dot (x : Fin I → ℝ) : ‖x‖ ^ 2 ≤ x ⬝ᵥ x := by
  have hnn : 0 ≤ x ⬝ᵥ x := by
    unfold dotProduct; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h : ‖x‖ ≤ Real.sqrt (x ⬝ᵥ x) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    apply Real.abs_le_sqrt
    unfold dotProduct
    have := Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg (x j))
      (Finset.mem_univ i)
    simpa [sq] using this
  calc ‖x‖ ^ 2 ≤ (Real.sqrt (x ⬝ᵥ x)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = x ⬝ᵥ x := Real.sq_sqrt hnn

lemma symm_of_posDef {S : Matrix (Fin I) (Fin I) ℝ} (hS : S.PosDef) : Sᵀ = S := by
  have := hS.isHermitian
  rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this

lemma quad_SB_lower {S B : Matrix (Fin I) (Fin I) ℝ} (hSt : Sᵀ = S) {κ : ℝ}
    (hSB : (S * B + Bᵀ * S - (2 * κ) • (1 : Matrix (Fin I) (Fin I) ℝ)).PosDef) (x : Fin I → ℝ) :
    κ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (S * B) *ᵥ x := by
  have h := hSB.posSemidef.dotProduct_mulVec_nonneg x
  rw [star_trivial] at h
  have h2 : Bᵀ * S = (S * B)ᵀ := by rw [transpose_mul, hSt]
  rw [h2, sub_mulVec, add_mulVec, smul_mulVec, one_mulVec x, dotProduct_sub, dotProduct_add,
    quad_transpose, dotProduct_smul, smul_eq_mul] at h
  linarith

lemma quad_Phi {S B : Matrix (Fin I) (Fin I) ℝ} (hSt : Sᵀ = S) (î : Fin I)
    (hΦ : (S * B * (1 - vecMulVec (Pi.single î 1) (fun _ => (1 : ℝ)))
        + (1 - vecMulVec (fun _ => (1 : ℝ)) (Pi.single î 1)) * Bᵀ * S).PosSemidef)
    (x : Fin I → ℝ) :
    0 ≤ x ⬝ᵥ (S * B) *ᵥ (x - (∑ k, x k) • (Pi.single î 1 : Fin I → ℝ)) := by
  have h := hΦ.dotProduct_mulVec_nonneg x
  rw [star_trivial] at h
  have h2 : (1 - vecMulVec (fun _ : Fin I => (1 : ℝ)) (Pi.single î 1)) * Bᵀ * S =
      (S * B * (1 - vecMulVec (Pi.single î 1) (fun _ : Fin I => (1 : ℝ))))ᵀ := by
    rw [transpose_mul, transpose_mul, hSt, transpose_sub, transpose_one, transpose_vecMulVec,
      Matrix.mul_assoc]
  rw [h2, add_mulVec, dotProduct_add, quad_transpose, ← mulVec_mulVec, sub_mulVec, one_mulVec x,
    vecMulVec_mulVec] at h
  have h3 : (fun _ : Fin I => (1 : ℝ)) ⬝ᵥ x = ∑ k, x k := by simp [dotProduct]
  rw [h3, op_smul_eq_smul] at h
  linarith

lemma cross_zero {S B : Matrix (Fin I) (Fin I) ℝ} (hSt : Sᵀ = S) (î : Fin I)
    (hΦ : (S * B * (1 - vecMulVec (Pi.single î 1) (fun _ => (1 : ℝ)))
        + (1 - vecMulVec (fun _ => (1 : ℝ)) (Pi.single î 1)) * Bᵀ * S).PosSemidef)
    (w : Fin I → ℝ) (hw : ∑ k, w k = 0) :
    (Pi.single î 1 : Fin I → ℝ) ⬝ᵥ (S * B) *ᵥ w = 0 := by
  have key : ∀ t : ℝ, 0 ≤ w ⬝ᵥ (S * B) *ᵥ w + t * ((Pi.single î 1 : Fin I → ℝ) ⬝ᵥ (S * B) *ᵥ w) := by
    intro t
    have h := quad_Phi hSt î hΦ (w + t • (Pi.single î 1 : Fin I → ℝ))
    have hs : ∑ k, (w + t • (Pi.single î 1 : Fin I → ℝ)) k = t := by
      simp [Finset.sum_add_distrib, hw, ← Finset.mul_sum]
    rw [hs] at h
    have h4 : w + t • (Pi.single î 1 : Fin I → ℝ) - t • (Pi.single î 1 : Fin I → ℝ) = w := by
      abel
    rw [h4, add_dotProduct, smul_dotProduct, smul_eq_mul] at h
    exact h
  by_contra hne
  set c := (Pi.single î 1 : Fin I → ℝ) ⬝ᵥ (S * B) *ᵥ w
  set a := w ⬝ᵥ (S * B) *ᵥ w
  have := key (-(a + 1) / c)
  rw [div_mul_cancel₀ _ hne] at this
  linarith

lemma drift_bound {S B : Matrix (Fin I) (Fin I) ℝ} (hS : S.PosDef) {κ : ℝ} (hκ : 0 < κ)
    (hSB : (S * B + Bᵀ * S - (2 * κ) • (1 : Matrix (Fin I) (Fin I) ℝ)).PosDef) (î : Fin I)
    (hΦ : (S * B * (1 - vecMulVec (Pi.single î 1) (fun _ => (1 : ℝ)))
        + (1 - vecMulVec (fun _ => (1 : ℝ)) (Pi.single î 1)) * Bᵀ * S).PosSemidef)
    (p : Fin I → ℝ) (ϑ : ℝ) (hϑ : 0 < ϑ) (hη : 0 < ϑ * (p ⬝ᵥ (S *ᵥ Pi.single î 1))) :
    ∃ C0 c : ℝ, 0 ≤ C0 ∧ 0 < c ∧ ∀ x : Fin I → ℝ,
      x ⬝ᵥ S *ᵥ ((-ϑ) • p - B *ᵥ (fun k => x k - max (∑ l, x l) 0 * (Pi.single î 1 : Fin I → ℝ) k))
        ≤ C0 - c * ‖x‖ := by
  have hSt := symm_of_posDef hS
  set Cp := ∑ i, |(S *ᵥ p) i| with hCpdef
  set η := ϑ * (p ⬝ᵥ (S *ᵥ Pi.single î 1)) with hηdef
  set A := ϑ * Cp + 1 with hA
  have hCp0 : 0 ≤ Cp := Finset.sum_nonneg fun i _ => abs_nonneg _
  refine ⟨A ^ 2 / (4 * κ), min 1 η, by positivity, lt_min one_pos hη, fun x => ?_⟩
  have amgm : ∀ t : ℝ, ϑ * Cp * t - κ * t ^ 2 ≤ A ^ 2 / (4 * κ) - t := by
    intro t
    have h : A ^ 2 / (4 * κ) - t - (ϑ * Cp * t - κ * t ^ 2) = κ * (t - A / (2 * κ)) ^ 2 := by
      rw [hA]; field_simp; ring
    have := mul_nonneg hκ.le (sq_nonneg (t - A / (2 * κ)))
    linarith
  have hexp : ∀ u : Fin I → ℝ, x ⬝ᵥ S *ᵥ ((-ϑ) • p - B *ᵥ u) =
      -ϑ * (x ⬝ᵥ S *ᵥ p) - x ⬝ᵥ (S * B) *ᵥ u := by
    intro u
    rw [mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, mulVec_mulVec, smul_eq_mul]
  have hCp : ∀ w : Fin I → ℝ, -ϑ * (w ⬝ᵥ S *ᵥ p) ≤ ϑ * Cp * ‖w‖ := by
    intro w
    have h1 := abs_dot_le w (S *ᵥ p)
    have h2 := neg_abs_le (w ⬝ᵥ S *ᵥ p)
    nlinarith
  have hmin1 := min_le_left 1 η
  have hmin2 := min_le_right 1 η
  have hmin0 : 0 < min 1 η := lt_min one_pos hη
  rcases le_or_gt (∑ l, x l) 0 with hs | hs
  · have hu : (fun k => x k - max (∑ l, x l) 0 * (Pi.single î 1 : Fin I → ℝ) k) = x := by
      funext k; simp [max_eq_right hs]
    rw [hu, hexp]
    have h1 := quad_SB_lower hSt hSB x
    have h2 := norm_sq_le_dot x
    have h4 := amgm ‖x‖
    have h6 := hCp x
    have h5 : min 1 η * ‖x‖ ≤ ‖x‖ := by
      have := norm_nonneg x
      nlinarith
    nlinarith
  · set s := ∑ l, x l with hsdef
    set w : Fin I → ℝ := x - s • (Pi.single î 1 : Fin I → ℝ) with hwdef
    have hu : (fun k => x k - max s 0 * (Pi.single î 1 : Fin I → ℝ) k) = w := by
      funext k; simp [hwdef, max_eq_left hs.le]
    have hw : ∑ k, w k = 0 := by
      simp [hwdef, Finset.sum_sub_distrib, ← Finset.mul_sum, hsdef]
    have hx : x = w + s • (Pi.single î 1 : Fin I → ℝ) := by rw [hwdef]; abel
    rw [hu, hexp]
    have hcross := cross_zero hSt î hΦ w hw
    have hq : x ⬝ᵥ (S * B) *ᵥ w = w ⬝ᵥ (S * B) *ᵥ w := by
      conv_lhs => rw [hx]
      rw [add_dotProduct, smul_dotProduct, hcross, smul_zero, add_zero]
    have hsym : (Pi.single î 1 : Fin I → ℝ) ⬝ᵥ S *ᵥ p = p ⬝ᵥ (S *ᵥ Pi.single î 1) := by
      have := dot_transpose S (Pi.single î 1 : Fin I → ℝ) p
      rwa [hSt] at this
    have hl : x ⬝ᵥ S *ᵥ p = w ⬝ᵥ S *ᵥ p + s * (p ⬝ᵥ (S *ᵥ Pi.single î 1)) := by
      conv_lhs => rw [hx]
      rw [add_dotProduct, smul_dotProduct, hsym, smul_eq_mul]
    have hnx : ‖x‖ ≤ ‖w‖ + s := by
      calc ‖x‖ = ‖w + s • (Pi.single î 1 : Fin I → ℝ)‖ := by rw [← hx]
        _ ≤ ‖w‖ + ‖s • (Pi.single î 1 : Fin I → ℝ)‖ := norm_add_le _ _
        _ = ‖w‖ + s := by rw [norm_smul, Pi.norm_single]; simp [abs_of_pos hs]
    rw [hq, hl]
    have h1 := quad_SB_lower hSt hSB w
    have h2 := norm_sq_le_dot w
    have h4 := amgm ‖w‖
    have h6 := hCp w
    have h7 : min 1 η * ‖x‖ ≤ ‖w‖ + η * s := by
      have hw0 := norm_nonneg w
      have hx0 := norm_nonneg x
      calc min 1 η * ‖x‖ ≤ min 1 η * (‖w‖ + s) := mul_le_mul_of_nonneg_left hnx hmin0.le
        _ = min 1 η * ‖w‖ + min 1 η * s := by ring
        _ ≤ 1 * ‖w‖ + η * s :=
          add_le_add (mul_le_mul_of_nonneg_right hmin1 hw0) (mul_le_mul_of_nonneg_right hmin2 hs.le)
        _ = ‖w‖ + η * s := by ring
    have h8 : -ϑ * (w ⬝ᵥ S *ᵥ p + s * (p ⬝ᵥ (S *ᵥ Pi.single î 1))) =
        -ϑ * (w ⬝ᵥ S *ᵥ p) - η * s := by rw [hηdef]; ring
    rw [h8]
    nlinarith

end



section

noncomputable def FF (ε q : ℝ) : ℝ := Real.exp (ε * q / Real.sqrt (1 + q))

noncomputable def kk (q : ℝ) : ℝ := 1 / (2 * Real.sqrt (1 + q)) + 1 / (2 * Real.sqrt (1 + q) ^ 3)

noncomputable def F1 (ε q : ℝ) : ℝ := FF ε q * (ε * kk q)

noncomputable def F2 (ε q : ℝ) : ℝ :=
  FF ε q * ((ε * kk q) ^ 2 - ε * (1 / (4 * Real.sqrt (1 + q) ^ 3) + 3 / (4 * Real.sqrt (1 + q) ^ 5)))

lemma hasDerivAt_sqrt1 {q : ℝ} (hq : -1 < q) :
    HasDerivAt (fun q => Real.sqrt (1 + q)) (1 / (2 * Real.sqrt (1 + q))) q := by
  have h1 : HasDerivAt (fun q : ℝ => 1 + q) 1 q := (hasDerivAt_id q).const_add 1
  exact h1.sqrt (by linarith)

lemma hasDerivAt_FF (ε : ℝ) {q : ℝ} (hq : -1 < q) : HasDerivAt (FF ε) (F1 ε q) q := by
  have hpos : 0 < 1 + q := by linarith
  have hr : 0 < Real.sqrt (1 + q) := Real.sqrt_pos.2 hpos
  have h2 := hasDerivAt_sqrt1 hq
  have h3 : HasDerivAt (fun q => ε * q / Real.sqrt (1 + q))
      ((ε * 1 * Real.sqrt (1 + q) - ε * q * (1 / (2 * Real.sqrt (1 + q)))) / Real.sqrt (1 + q) ^ 2) q :=
    ((hasDerivAt_id q).const_mul ε).div h2 hr.ne'
  have h4 := h3.exp
  refine h4.congr_deriv ?_
  have hsq : Real.sqrt (1 + q) ^ 2 = 1 + q := Real.sq_sqrt hpos.le
  simp only [F1, kk, FF]
  congr 1
  field_simp
  rw [hsq]
  ring

lemma hasDerivAt_kk {q : ℝ} (hq : -1 < q) :
    HasDerivAt kk (-(1 / (4 * Real.sqrt (1 + q) ^ 3) + 3 / (4 * Real.sqrt (1 + q) ^ 5))) q := by
  have hpos : 0 < 1 + q := by linarith
  have hr : 0 < Real.sqrt (1 + q) := Real.sqrt_pos.2 hpos
  have h2 := hasDerivAt_sqrt1 hq
  have ha : HasDerivAt (fun q => 1 / (2 * Real.sqrt (1 + q)))
      ((0 * (2 * Real.sqrt (1 + q)) - 1 * (2 * (1 / (2 * Real.sqrt (1 + q))))) /
        (2 * Real.sqrt (1 + q)) ^ 2) q :=
    (hasDerivAt_const q (1 : ℝ)).div (h2.const_mul 2) (by positivity)
  have hb : HasDerivAt (fun q => 1 / (2 * Real.sqrt (1 + q) ^ 3))
      ((0 * (2 * Real.sqrt (1 + q) ^ 3) - 1 * (2 * (↑3 * Real.sqrt (1 + q) ^ 2 *
        (1 / (2 * Real.sqrt (1 + q)))))) / (2 * Real.sqrt (1 + q) ^ 3) ^ 2) q :=
    (hasDerivAt_const q (1 : ℝ)).div ((h2.pow 3).const_mul 2) (by positivity)
  have h := ha.add hb
  refine h.congr_deriv ?_
  field_simp
  ring

lemma hasDerivAt_F1 (ε : ℝ) {q : ℝ} (hq : -1 < q) : HasDerivAt (F1 ε) (F2 ε q) q := by
  have h := (hasDerivAt_FF ε hq).mul ((hasDerivAt_kk hq).const_mul ε)
  refine h.congr_deriv ?_
  simp only [F2, F1]
  ring

end



open Matrix

section

variable {I : ℕ}

noncomputable def Qf (S : Matrix (Fin I) (Fin I) ℝ) (y : EuclideanSpace ℝ (Fin I)) : ℝ :=
  WithLp.ofLp y ⬝ᵥ S *ᵥ WithLp.ofLp y

lemma lyap_eq (ε : ℝ) (S : Matrix (Fin I) (Fin I) ℝ) :
    SWSSNet.Diffusion.lyapVS ε S = fun y => FF ε (Qf S y) := rfl

lemma Qf_line (S : Matrix (Fin I) (Fin I) ℝ) (y v : EuclideanSpace ℝ (Fin I)) (t : ℝ) :
    Qf S (y + t • v) = Qf S y + t * (WithLp.ofLp v ⬝ᵥ S *ᵥ WithLp.ofLp y +
      WithLp.ofLp y ⬝ᵥ S *ᵥ WithLp.ofLp v) + t ^ 2 * Qf S v := by
  simp only [Qf, WithLp.ofLp_add, WithLp.ofLp_smul, mulVec_add, mulVec_smul, add_dotProduct,
    dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

lemma contDiff_Qf (S : Matrix (Fin I) (Fin I) ℝ) : ContDiff ℝ 2 (Qf S) := by
  unfold Qf
  simp only [dotProduct, mulVec]
  fun_prop

lemma Qf_nonneg {S : Matrix (Fin I) (Fin I) ℝ} (hS : S.PosSemidef) (y : EuclideanSpace ℝ (Fin I)) :
    0 ≤ Qf S y := by
  have := hS.dotProduct_mulVec_nonneg (WithLp.ofLp y)
  rwa [star_trivial] at this

lemma contDiff_lyap (ε : ℝ) {S : Matrix (Fin I) (Fin I) ℝ} (hS : S.PosSemidef) :
    ContDiff ℝ 2 (SWSSNet.Diffusion.lyapVS ε S) := by
  rw [lyap_eq]
  unfold FF
  have hQ := contDiff_Qf S
  have hsq : ContDiff ℝ 2 fun y => Real.sqrt (1 + Qf S y) :=
    (contDiff_const.add hQ).sqrt (fun y => by have := Qf_nonneg hS y; positivity)
  exact ((contDiff_const.mul hQ).div hsq
    (fun y => (Real.sqrt_pos.2 (by have := Qf_nonneg hS y; positivity)).ne')).exp

lemma fderiv_eq_of_line {f : EuclideanSpace ℝ (Fin I) → ℝ} {y v : EuclideanSpace ℝ (Fin I)} {d : ℝ}
    (hf : DifferentiableAt ℝ f y) (hd : HasDerivAt (fun t : ℝ => f (y + t • v)) d 0) :
    fderiv ℝ f y v = d := by
  have hl : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add y
  have h := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  exact h.unique hd

lemma hasDerivAt_poly (a b c : ℝ) : HasDerivAt (fun t : ℝ => a + t * b + t ^ 2 * c) b 0 := by
  have h := ((hasDerivAt_const (0:ℝ) a).add ((hasDerivAt_id (0:ℝ)).mul_const b)).add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const c)
  refine h.congr_deriv ?_
  simp

lemma fderiv_lyap (ε : ℝ) {S : Matrix (Fin I) (Fin I) ℝ} (hS : S.PosSemidef)
    (y v : EuclideanSpace ℝ (Fin I)) :
    fderiv ℝ (SWSSNet.Diffusion.lyapVS ε S) y v = F1 ε (Qf S y) *
      (WithLp.ofLp v ⬝ᵥ S *ᵥ WithLp.ofLp y + WithLp.ofLp y ⬝ᵥ S *ᵥ WithLp.ofLp v) := by
  have hV := contDiff_lyap ε hS
  apply fderiv_eq_of_line ((hV.differentiable (by norm_num)) y)
  have hF := hasDerivAt_FF ε (q := Qf S y) (by linarith [Qf_nonneg hS y])
  have hc := hF.comp_of_eq 0 (hasDerivAt_poly (Qf S y) (WithLp.ofLp v ⬝ᵥ S *ᵥ WithLp.ofLp y +
      WithLp.ofLp y ⬝ᵥ S *ᵥ WithLp.ofLp v) (Qf S v)) (by simp)
  have hfun : (fun t : ℝ => SWSSNet.Diffusion.lyapVS ε S (y + t • v)) =
      FF ε ∘ (fun t : ℝ => Qf S y + t * (WithLp.ofLp v ⬝ᵥ S *ᵥ WithLp.ofLp y +
      WithLp.ofLp y ⬝ᵥ S *ᵥ WithLp.ofLp v) + t ^ 2 * Qf S v) := by
    funext t
    rw [lyap_eq]
    simp only [Function.comp, Qf_line]
  rw [hfun]
  exact hc

lemma partial2_lyap (ε : ℝ) {S : Matrix (Fin I) (Fin I) ℝ} (hS : S.PosSemidef)
    (y : EuclideanSpace ℝ (Fin I)) (i : Fin I) :
    GPhNGIDiffusion.EMError.partial2 (SWSSNet.Diffusion.lyapVS ε S) i i y =
      F2 ε (Qf S y) * (WithLp.ofLp (EuclideanSpace.single i (1:ℝ)) ⬝ᵥ S *ᵥ WithLp.ofLp y +
        WithLp.ofLp y ⬝ᵥ S *ᵥ WithLp.ofLp (EuclideanSpace.single i (1:ℝ))) ^ 2 +
      F1 ε (Qf S y) * (2 * Qf S (EuclideanSpace.single i (1:ℝ))) := by
  set e : EuclideanSpace ℝ (Fin I) := EuclideanSpace.single i (1:ℝ) with he
  set V := SWSSNet.Diffusion.lyapVS ε S with hVdef
  unfold GPhNGIDiffusion.EMError.partial2
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hV := contDiff_lyap ε hS
  have hD : DifferentiableAt ℝ (fderiv ℝ V) y :=
    ((hV.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) y
  have h1 : fderiv ℝ (fderiv ℝ V) y e e = fderiv ℝ (fun y' => fderiv ℝ V y' e) y e := by
    rw [fderiv_clm_apply hD (differentiableAt_const e)]
    simp
  rw [h1]
  have hgd : DifferentiableAt ℝ (fun y' => fderiv ℝ V y' e) y :=
    hD.clm_apply (differentiableAt_const e)
  apply fderiv_eq_of_line hgd
  set B := WithLp.ofLp e ⬝ᵥ S *ᵥ WithLp.ofLp y + WithLp.ofLp y ⬝ᵥ S *ᵥ WithLp.ofLp e with hB
  have hlin : ∀ t : ℝ, WithLp.ofLp e ⬝ᵥ S *ᵥ WithLp.ofLp (y + t • e) +
      WithLp.ofLp (y + t • e) ⬝ᵥ S *ᵥ WithLp.ofLp e = B + t * (2 * Qf S e) := by
    intro t
    simp only [hB, Qf, WithLp.ofLp_add, WithLp.ofLp_smul, mulVec_add, mulVec_smul,
      add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  have hfun : (fun t : ℝ => fderiv ℝ V (y + t • e) e) =
      fun t : ℝ => (F1 ε ∘ (fun t : ℝ => Qf S y + t * B + t ^ 2 * Qf S e)) t * (B + t * (2 * Qf S e)) := by
    funext t
    rw [hVdef, fderiv_lyap ε hS, hlin, Qf_line]
    rfl
  rw [hfun]
  have hF := (hasDerivAt_F1 ε (q := Qf S y) (by linarith [Qf_nonneg hS y])).comp_of_eq 0
    (hasDerivAt_poly (Qf S y) B (Qf S e)) (by simp)
  have hl : HasDerivAt (fun t : ℝ => B + t * (2 * Qf S e)) (2 * Qf S e) 0 := by
    have := (hasDerivAt_id (0:ℝ)).mul_const (2 * Qf S e) |>.const_add B
    simpa using this
  refine (hF.mul hl).congr_deriv ?_
  simp only [Function.comp]
  simp
  ring

lemma generator_lyap (ε : ℝ) {S : Matrix (Fin I) (Fin I) ℝ} (hS : S.PosSemidef)
    (b : EuclideanSpace ℝ (Fin I) → EuclideanSpace ℝ (Fin I)) (sv : Fin I → ℝ)
    (y : EuclideanSpace ℝ (Fin I)) :
    GPhNGIDiffusion.EMError.generator b (Matrix.diagonal sv) (SWSSNet.Diffusion.lyapVS ε S) y =
      F1 ε (Qf S y) * (WithLp.ofLp (b y) ⬝ᵥ S *ᵥ WithLp.ofLp y + WithLp.ofLp y ⬝ᵥ S *ᵥ WithLp.ofLp (b y))
      + (1 / 2) * ∑ i, sv i ^ 2 * GPhNGIDiffusion.EMError.partial2 (SWSSNet.Diffusion.lyapVS ε S) i i y := by
  unfold GPhNGIDiffusion.EMError.generator
  congr 1
  · rw [gradient, InnerProductSpace.toDual_symm_apply, fderiv_lyap ε hS]
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp [Matrix.diagonal_transpose, sq]
    · intro j _ hj
      simp [Matrix.diagonal_transpose, Matrix.diagonal_apply_ne _ (Ne.symm hj)]
    · simp

end



open Matrix MeasureTheory
open scoped NNReal ENNReal BigOperators

section

variable {I : ℕ}

lemma quad_lower {S : Matrix (Fin I) (Fin I) ℝ} (hS : S.PosDef) (î : Fin I) :
    ∃ m : ℝ, 0 < m ∧ ∀ x : Fin I → ℝ, m * ‖x‖ ^ 2 ≤ x ⬝ᵥ S *ᵥ x := by
  have hcont : Continuous fun x : Fin I → ℝ => x ⬝ᵥ S *ᵥ x := by
    simp only [dotProduct, mulVec]
    fun_prop
  obtain ⟨x0, hx0, hmin⟩ := (isCompact_sphere (0 : Fin I → ℝ) 1).exists_isMinOn
    ⟨Pi.single î 1, by simp [Pi.norm_single]⟩ hcont.continuousOn
  have hx0ne : x0 ≠ 0 := by
    intro h
    rw [h, mem_sphere_zero_iff_norm] at hx0
    simp at hx0
  have hm : 0 < x0 ⬝ᵥ S *ᵥ x0 := by
    have := hS.dotProduct_mulVec_pos hx0ne
    rwa [star_trivial] at this
  refine ⟨x0 ⬝ᵥ S *ᵥ x0, hm, fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hu : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Fin I → ℝ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
  have h1 := isMinOn_iff.1 hmin _ hu
  have h2 : (‖x‖⁻¹ • x) ⬝ᵥ S *ᵥ (‖x‖⁻¹ • x) = ‖x‖⁻¹ ^ 2 * (x ⬝ᵥ S *ᵥ x) := by
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  rw [h2] at h1
  have h3 : ‖x‖ ^ 2 * ‖x‖⁻¹ ^ 2 = 1 := by field_simp
  calc x0 ⬝ᵥ S *ᵥ x0 * ‖x‖ ^ 2 ≤ ‖x‖⁻¹ ^ 2 * (x ⬝ᵥ S *ᵥ x) * ‖x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = x ⬝ᵥ S *ᵥ x := by rw [mul_comm, ← mul_assoc, h3, one_mul]

lemma single_ofLp (i : Fin I) :
    WithLp.ofLp (EuclideanSpace.single i (1:ℝ)) = (Pi.single i 1 : Fin I → ℝ) := rfl

set_option maxHeartbeats 2000000 in
open SWSSNet.Diffusion in
theorem main_7_57 {I J : ℕ} (N : TreeNetwork I J) (p : Fin I → ℝ) (hp : IsPosProb p)
    (hϑ : 0 < swss N p) (î : Fin I) (ĵ : Fin J) (hedge : N.adj î ĵ)
    (S : Matrix (Fin I) (Fin I) ℝ) (κ : ℝ) (hS : S.PosDef) (hκ : 0 < κ)
    (hSB : (S * B1 N ĵ + (B1 N ĵ)ᵀ * S - (2 * κ) • (1 : Matrix (Fin I) (Fin I) ℝ)).PosDef)
    (hΦ : (S * B1 N ĵ * (1 - vecMulVec (Pi.single î 1) (fun _ => (1 : ℝ)))
        + (1 - vecMulVec (fun _ => (1 : ℝ)) (Pi.single î 1)) * (B1 N ĵ)ᵀ * S).PosSemidef)
    (hη : 0 < swss N p * (p ⬝ᵥ (S *ᵥ Pi.single î 1))) :
    ∃ ε κ₀ κ₁ : ℝ, 0 < ε ∧ 0 < κ₀ ∧ 0 < κ₁ ∧ ContDiff ℝ 2 (lyapVS ε S) ∧
      ∀ x : EthierKurtz.SDEState I,
        GPhNGIDiffusion.EMError.generator (markovDrift N (-(swss N p) • p) (fun _ => constCtrl î ĵ)) (Sigma N) (lyapVS ε S) x
          ≤ κ₀ - κ₁ * lyapVS ε S x := by
  obtain ⟨C0, c, hC0, hc, hT⟩ := drift_bound hS hκ hSB î hΦ p (swss N p) hϑ hη
  obtain ⟨m, hm, hQlow⟩ := quad_lower hS î
  have hSt := symm_of_posDef hS
  have hSpsd := hS.posSemidef
  have hsym : ∀ v w : Fin I → ℝ, w ⬝ᵥ S *ᵥ v = v ⬝ᵥ S *ᵥ w := by
    intro v w
    have := dot_transpose S w v
    rwa [hSt] at this
  set ϑ := swss N p with hϑdef
  set CS : ℝ := ∑ i, ∑ j, |S i j| with hCS
  have hCS0 : 0 ≤ CS := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  set Λ : ℝ := ∑ i, N.lam i with hΛ
  have hΛ0 : 0 ≤ Λ := Finset.sum_nonneg fun i _ => (N.lam_pos i).le
  set K : ℝ := 2 * CS ^ 2 * Λ with hK
  have hK0 : 0 ≤ K := by positivity
  set D : ℝ := C0 + Λ * CS with hD
  have hD0 : 0 ≤ D := by positivity
  set ε : ℝ := c * Real.sqrt m / (2 * K + 1) with hεdef
  have hsm0 : 0 < Real.sqrt m := Real.sqrt_pos.2 hm
  have hε : 0 < ε := by positivity
  set κ₁ : ℝ := ε * c / (4 * Real.sqrt (1 + CS)) with hκ₁def
  have hs1 : 0 < Real.sqrt (1 + CS) := Real.sqrt_pos.2 (by linarith)
  have hκ₁ : 0 < κ₁ := by positivity
  set R : ℝ := max 1 (4 * D / c) with hR
  set ER : ℝ := Real.exp (ε * CS * R ^ 2) with hER
  have hER0 : 0 < ER := Real.exp_pos _
  set κ₀ : ℝ := (2 * ε * D + κ₁) * ER with hκ₀def
  have hκ₀ : 0 < κ₀ := by positivity
  refine ⟨ε, κ₀, κ₁, hε, hκ₀, hκ₁, contDiff_lyap ε hSpsd, fun y => ?_⟩
  set x : Fin I → ℝ := WithLp.ofLp y with hx
  have hby : WithLp.ofLp (markovDrift N (-ϑ • p) (fun _ => constCtrl î ĵ) y) =
      (-ϑ) • p - B1 N ĵ *ᵥ (fun k => x k - max (∑ l, x l) 0 * (Pi.single î 1 : Fin I → ℝ) k) := by
    rw [drift_const]
  set by' := WithLp.ofLp (markovDrift N (-ϑ • p) (fun _ => constCtrl î ĵ) y) with hbydef
  have hT' : x ⬝ᵥ S *ᵥ by' ≤ C0 - c * ‖x‖ := by rw [hby]; exact hT x
  have hSig : Sigma N = Matrix.diagonal (fun i => Real.sqrt (2 * N.lam i)) := rfl
  rw [hSig, generator_lyap ε hSpsd]
  simp only [partial2_lyap ε hSpsd]
  rw [lyap_eq]
  beta_reduce
  set q := Qf S y with hqdef
  have hqx : q = x ⬝ᵥ S *ᵥ x := rfl
  have hq0 : 0 ≤ q := Qf_nonneg hSpsd y
  set r := Real.sqrt (1 + q) with hrdef
  have hr1 : 1 ≤ r := by
    have h1 : (1:ℝ) ≤ 1 + q := by linarith
    calc (1:ℝ) = Real.sqrt 1 := by simp
      _ ≤ r := Real.sqrt_le_sqrt h1
  have hr0 : 0 < r := by linarith
  have hr2 : r ^ 2 = 1 + q := Real.sq_sqrt (by linarith)
  set k := kk q with hkdef
  have hk : k = 1 / (2 * r) + 1 / (2 * r ^ 3) := rfl
  have hkpos : 0 < k := by rw [hk]; positivity
  have hkr : k * r = 1 / 2 + 1 / (2 * r ^ 2) := by rw [hk]; field_simp
  have hr2' : 1 ≤ r ^ 2 := one_le_pow₀ hr1
  have hinv : 1 / (2 * r ^ 2) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hinv0 : 0 ≤ 1 / (2 * r ^ 2) := by positivity
  have hkr1 : k * r ≤ 1 := by rw [hkr]; linarith
  have hkr2 : 1 / 2 ≤ k * r := by rw [hkr]; linarith
  have hk1 : k ≤ 1 := le_trans (le_mul_of_one_le_right hkpos.le hr1) hkr1
  have hF0 : 0 < FF ε q := Real.exp_pos _
  have hF1 : F1 ε q = FF ε q * (ε * k) := rfl
  have hF2e : F2 ε q = FF ε q * ((ε * k) ^ 2 - ε * (1 / (4 * r ^ 3) + 3 / (4 * r ^ 5))) := rfl
  have hFle0 : FF ε q ≤ Real.exp (ε * q) := by
    unfold FF
    apply Real.exp_le_exp.2
    rw [← hrdef]
    exact div_le_self (by positivity) hr1
  generalize hFdef : FF ε q = F at hF0 hF1 hF2e hFle0 ⊢
  have hF2 : F2 ε q ≤ F * (ε * k) ^ 2 := by
    rw [hF2e]
    have : 0 ≤ ε * (1 / (4 * r ^ 3) + 3 / (4 * r ^ 5)) := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) hF0.le
  set xn := ‖x‖ with hxn
  have hxn0 : 0 ≤ xn := norm_nonneg _
  have hq_up : q ≤ CS * xn ^ 2 := by
    have h := abs_quad_le S x x
    have h2 := le_abs_self (x ⬝ᵥ S *ᵥ x)
    rw [hqx]
    calc x ⬝ᵥ S *ᵥ x ≤ |x ⬝ᵥ S *ᵥ x| := h2
      _ ≤ CS * xn * xn := h
      _ = CS * xn ^ 2 := by ring
  have hq_low : m * xn ^ 2 ≤ q := hQlow x
  have hsmx : Real.sqrt m * xn ≤ r := by
    refine (pow_le_pow_iff_left₀ (by positivity) hr0.le two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt hm.le]
    linarith
  -- per-coordinate bounds
  have hBi : ∀ i : Fin I, (WithLp.ofLp (EuclideanSpace.single i (1:ℝ)) ⬝ᵥ S *ᵥ x +
      x ⬝ᵥ S *ᵥ WithLp.ofLp (EuclideanSpace.single i (1:ℝ))) ^ 2 ≤ 4 * CS ^ 2 * xn ^ 2 := by
    intro i
    rw [hsym x, single_ofLp]
    have h := abs_quad_le S x (Pi.single i 1)
    rw [Pi.norm_single, norm_one, mul_one] at h
    have h2 : (x ⬝ᵥ S *ᵥ Pi.single i 1) ^ 2 ≤ (CS * xn) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    calc (x ⬝ᵥ S *ᵥ Pi.single i 1 + x ⬝ᵥ S *ᵥ Pi.single i 1) ^ 2
        = 4 * (x ⬝ᵥ S *ᵥ Pi.single i 1) ^ 2 := by ring
      _ ≤ 4 * (CS * xn) ^ 2 := by linarith
      _ = 4 * CS ^ 2 * xn ^ 2 := by ring
  have hCi : ∀ i : Fin I, Qf S (EuclideanSpace.single i (1:ℝ)) ≤ CS := by
    intro i
    have h := abs_quad_le S (Pi.single i 1) (Pi.single i 1)
    rw [Pi.norm_single, norm_one, mul_one, mul_one] at h
    exact (le_abs_self _).trans h
  have hterm : ∀ i : Fin I, Real.sqrt (2 * N.lam i) ^ 2 *
      (F2 ε q * (WithLp.ofLp (EuclideanSpace.single i (1:ℝ)) ⬝ᵥ S *ᵥ x +
        x ⬝ᵥ S *ᵥ WithLp.ofLp (EuclideanSpace.single i (1:ℝ))) ^ 2 +
       F1 ε q * (2 * Qf S (EuclideanSpace.single i (1:ℝ)))) ≤
      2 * N.lam i * (F * (ε * k) ^ 2 * (4 * CS ^ 2 * xn ^ 2) + F * (ε * k) * (2 * CS)) := by
    intro i
    rw [Real.sq_sqrt (by linarith [N.lam_pos i])]
    have hl : 0 ≤ 2 * N.lam i := by linarith [N.lam_pos i]
    apply mul_le_mul_of_nonneg_left _ hl
    have hFk : 0 ≤ F * (ε * k) := by positivity
    have hFk2 : 0 ≤ F * (ε * k) ^ 2 := by positivity
    apply add_le_add
    · calc F2 ε q * _ ≤ F * (ε * k) ^ 2 * _ := mul_le_mul_of_nonneg_right hF2 (sq_nonneg _)
        _ ≤ F * (ε * k) ^ 2 * (4 * CS ^ 2 * xn ^ 2) := mul_le_mul_of_nonneg_left (hBi i) hFk2
    · rw [hF1]
      exact mul_le_mul_of_nonneg_left (by linarith [hCi i]) hFk
  have hsum : (1 / 2) * ∑ i, Real.sqrt (2 * N.lam i) ^ 2 *
      (F2 ε q * (WithLp.ofLp (EuclideanSpace.single i (1:ℝ)) ⬝ᵥ S *ᵥ x +
        x ⬝ᵥ S *ᵥ WithLp.ofLp (EuclideanSpace.single i (1:ℝ))) ^ 2 +
       F1 ε q * (2 * Qf S (EuclideanSpace.single i (1:ℝ)))) ≤
      Λ * (F * (ε * k) ^ 2 * (4 * CS ^ 2 * xn ^ 2) + F * (ε * k) * (2 * CS)) := by
    have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
    rw [← Finset.sum_mul, ← Finset.mul_sum] at h
    rw [hΛ]
    linarith
  have hfirst : F1 ε q * (by' ⬝ᵥ S *ᵥ x + x ⬝ᵥ S *ᵥ by') = F * (ε * k) * (2 * (x ⬝ᵥ S *ᵥ by')) := by
    rw [hF1, hsym x by']; ring
  rw [hfirst]
  -- the bracket
  have hsmall : ε * k * K * xn ^ 2 ≤ c / 2 * xn := by
    have h1 : Real.sqrt m * xn * k ≤ 1 := by
      calc Real.sqrt m * xn * k ≤ r * k := mul_le_mul_of_nonneg_right hsmx hkpos.le
        _ = k * r := by ring
        _ ≤ 1 := hkr1
    have h2 : ε * k * K * xn ^ 2 = c * K / (2 * K + 1) * (Real.sqrt m * xn * k) * xn := by
      rw [hεdef]; field_simp
    have h3 : c * K / (2 * K + 1) ≤ c / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; ring_nf; linarith
    have h4 : 0 ≤ c * K / (2 * K + 1) := by positivity
    rw [h2]
    calc c * K / (2 * K + 1) * (Real.sqrt m * xn * k) * xn ≤ c * K / (2 * K + 1) * 1 * xn := by
          apply mul_le_mul_of_nonneg_right _ hxn0
          exact mul_le_mul_of_nonneg_left h1 h4
      _ ≤ c / 2 * xn := by rw [mul_one]; exact mul_le_mul_of_nonneg_right h3 hxn0
  have hgen : F * (ε * k) * (2 * (x ⬝ᵥ S *ᵥ by')) +
      Λ * (F * (ε * k) ^ 2 * (4 * CS ^ 2 * xn ^ 2) + F * (ε * k) * (2 * CS)) ≤
      2 * F * ε * k * (D - c / 2 * xn) := by
    have hW : x ⬝ᵥ S *ᵥ by' + Λ * CS + ε * k * K * xn ^ 2 ≤ D - c / 2 * xn := by
      rw [hD]; linarith
    have hpos : 0 ≤ 2 * F * ε * k := by positivity
    have := mul_le_mul_of_nonneg_left hW hpos
    have heq : F * (ε * k) * (2 * (x ⬝ᵥ S *ᵥ by')) +
      Λ * (F * (ε * k) ^ 2 * (4 * CS ^ 2 * xn ^ 2) + F * (ε * k) * (2 * CS)) =
        2 * F * ε * k * (x ⬝ᵥ S *ᵥ by' + Λ * CS + ε * k * K * xn ^ 2) := by
      rw [hK]; ring
    rw [heq]; exact this
  -- final case split
  have hmain : 2 * F * ε * k * (D - c / 2 * xn) ≤ κ₀ - κ₁ * F := by
    rcases le_or_gt R xn with hRx | hRx
    · have hx1 : 1 ≤ xn := le_trans (le_max_left _ _) hRx
      have hx2 : 4 * D / c ≤ xn := le_trans (le_max_right _ _) hRx
      have hDx : D ≤ c / 4 * xn := by
        rw [div_le_iff₀ hc] at hx2; linarith
      have hr_up : r ≤ Real.sqrt (1 + CS) * xn := by
        have hx1sq : 1 ≤ xn ^ 2 := one_le_pow₀ hx1
        have h1 : r ^ 2 ≤ (1 + CS) * xn ^ 2 := by linarith
        refine (pow_le_pow_iff_left₀ hr0.le (by positivity) two_ne_zero).1 ?_
        rw [mul_pow, Real.sq_sqrt (show (0:ℝ) ≤ 1 + CS by linarith)]
        exact h1
      have hkx : 1 ≤ 2 * Real.sqrt (1 + CS) * (k * xn) := by
        have : k * r ≤ k * (Real.sqrt (1 + CS) * xn) := mul_le_mul_of_nonneg_left hr_up hkpos.le
        linarith
      have h1 : 2 * F * ε * k * (D - c / 2 * xn) ≤ -(F * ε * c / 2) * (k * xn) := by
        have : D - c / 2 * xn ≤ -(c / 4 * xn) := by linarith
        have hp : 0 ≤ 2 * F * ε * k := by positivity
        calc 2 * F * ε * k * (D - c / 2 * xn) ≤ 2 * F * ε * k * (-(c / 4 * xn)) :=
              mul_le_mul_of_nonneg_left this hp
          _ = -(F * ε * c / 2) * (k * xn) := by ring
      have h2 : -(F * ε * c / 2) * (k * xn) ≤ -(κ₁ * F) := by
        have ha : κ₁ * F ≤ κ₁ * F * (2 * Real.sqrt (1 + CS) * (k * xn)) :=
          le_mul_of_one_le_right (by positivity) hkx
        have hb : κ₁ * F * (2 * Real.sqrt (1 + CS) * (k * xn)) = (F * ε * c / 2) * (k * xn) := by
          rw [hκ₁def]; field_simp; ring
        linarith
      linarith
    · have hFle : F ≤ ER := by
        refine hFle0.trans ?_
        rw [hER]
        apply Real.exp_le_exp.2
        have h2 : ε * q ≤ ε * (CS * xn ^ 2) := mul_le_mul_of_nonneg_left hq_up hε.le
        have h3 : xn ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hxn0 hRx.le 2
        have h4 : ε * (CS * xn ^ 2) ≤ ε * CS * R ^ 2 := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left h3 (by positivity)
        linarith
      have h1 : 2 * F * ε * k * (D - c / 2 * xn) ≤ 2 * F * ε * D := by
        have hp : 0 ≤ 2 * F * ε := by positivity
        have hX : D - c / 2 * xn ≤ D := by
          have : 0 ≤ c / 2 * xn := by positivity
          linarith
        have : k * (D - c / 2 * xn) ≤ D := by
          rcases le_total 0 (D - c / 2 * xn) with h0 | h0
          · exact le_trans (mul_le_of_le_one_left h0 hk1) hX
          · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hkpos.le h0) hD0
        calc 2 * F * ε * k * (D - c / 2 * xn) = 2 * F * ε * (k * (D - c / 2 * xn)) := by ring
          _ ≤ 2 * F * ε * D := mul_le_mul_of_nonneg_left this hp
      have h2 : 2 * F * ε * D ≤ 2 * ER * ε * D := by
        have : 0 ≤ ε * D := by positivity
        calc 2 * F * ε * D = 2 * (ε * D) * F := by ring
          _ ≤ 2 * (ε * D) * ER := mul_le_mul_of_nonneg_left hFle (by positivity)
          _ = 2 * ER * ε * D := by ring
      have h3 : κ₁ * F ≤ κ₁ * ER := mul_le_mul_of_nonneg_left hFle hκ₁.le
      rw [hκ₀def]
      linarith
  linarith [hsum, hgen, hmain]

end


end Fa17

open SWSSNet.Diffusion

theorem solution {I J : ℕ} (N : TreeNetwork I J) (p : Fin I → ℝ) (hp : IsPosProb p)
    (hϑ : 0 < swss N p) (î : Fin I) (ĵ : Fin J) (hedge : N.adj î ĵ)
    (S : Matrix (Fin I) (Fin I) ℝ) (κ : ℝ) (hS : S.PosDef) (hκ : 0 < κ)
    (hSB : (S * B1 N ĵ + (B1 N ĵ)ᵀ * S - (2 * κ) • (1 : Matrix (Fin I) (Fin I) ℝ)).PosDef)
    (hΦ : (S * B1 N ĵ * (1 - vecMulVec (Pi.single î 1) (fun _ => (1 : ℝ)))
        + (1 - vecMulVec (fun _ => (1 : ℝ)) (Pi.single î 1)) * (B1 N ĵ)ᵀ * S).PosSemidef)
    (hη : 0 < swss N p * (p ⬝ᵥ (S *ᵥ Pi.single î 1))) :
    ∃ ε κ₀ κ₁ : ℝ, 0 < ε ∧ 0 < κ₀ ∧ 0 < κ₁ ∧ ContDiff ℝ 2 (lyapVS ε S) ∧
      ∀ x : EthierKurtz.SDEState I,
        GPhNGIDiffusion.EMError.generator (markovDrift N (-(swss N p) • p) (fun _ => constCtrl î ĵ)) (Sigma N) (lyapVS ε S) x
          ≤ κ₀ - κ₁ * lyapVS ε S x :=
  Fa17.main_7_57 N p hp hϑ î ĵ hedge S κ hS hκ hSB hΦ hη
