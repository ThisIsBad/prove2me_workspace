import Mathlib
import Definitions.Def_PrefixMixLearn_Proper_TwoPaths
import Theorems.Thm_PrefixMixLearn_Proper_two_path_implementation
import Theorems.Thm_PrefixMixLearn_Proper_high_signal_candidate
import Theorems.Thm_PrefixMixLearn_Proper_lemma_f_1
import Theorems.Thm_PrefixMixLearn_Proper_theorem_c_3
import Theorems.Thm_PrefixMixLearn_Proper_lemma_a_2
import Definitions.Def_PrefixMixLearn_Proper_Machine
import Definitions.Def_PrefixMixLearn_Proper_Ledger

/-
The analysis of the two-path learner (all sections up to `TwoPaths.explicit_learner`) is the proof
of Theorem 3.1 by wurtle, submission 607d4bfa-1f29-4145-9aff-c6e99f1b9cdd, including the parts
credited there to other authors. Two lemma statements are changed so that the leading
coefficient `2^128/α^7` stays explicit. The input adapter and the reduction are new.
-/
set_option autoImplicit false
set_option linter.all false
set_option synthInstance.maxSize 1024

section
open PrefixMixLearn.Proper Finset
namespace TwoPaths
noncomputable section
open scoped Classical
def ProdUpper : Prop := ∀ {d : ℕ} {α : ℝ}, 0 < α → α < 1/2 → ∀ p q : Fin d → ℝ,
  InBox α p → InBox α q → α * tv (prodLaw p) (prodLaw q) ≤ l2 (fun i => p i - q i)

end
end TwoPaths
end

section
-- Adapted from wurtle D2 7c19e268-a6eb-4564-9638-11768e1781c7.
-- Finite-cube identities and mass lemmas from the proof of Lemma D.1 by mrfancypants
-- (e80b6b50-e29a-4fa4-acfd-57630dbbb569).
namespace PMLaux
open PrefixMixLearn.Proper

def sub {n : ℕ} (F : Cube (n+1) → ℝ) (b : Bool) : Cube n → ℝ := fun x => F (Fin.cons b x)

lemma sum_cube_succ {n : ℕ} (F : Cube (n+1) → ℝ) :
    ∑ x, F x = ∑ x, sub F true x + ∑ x, sub F false x := by
  rw [← (Fin.consEquiv (fun _ => Bool)).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

lemma prefMass_zero {n : ℕ} (F : Cube n → ℝ) (x : Cube n) : prefMass F x 0 = ∑ y, F y := by
  simp [prefMass]

lemma prefMass_cons {n : ℕ} (F : Cube (n+1) → ℝ) (b : Bool) (x : Cube n) (t : ℕ) :
    prefMass F (Fin.cons b x) (t+1) = prefMass (sub F b) x t := by
  unfold prefMass
  rw [sum_cube_succ]
  have key : ∀ c : Bool, ∀ y : Cube n,
      (∀ i : Fin (n+1), i.val < t+1 → (Fin.cons c y : Cube (n+1)) i = (Fin.cons b x : Cube (n+1)) i)
        ↔ (c = b ∧ ∀ i : Fin n, i.val < t → y i = x i) := by
    intro c y
    constructor
    · intro h
      refine ⟨by simpa using h 0 (by simp), fun i hi => by simpa using h i.succ (by simpa using hi)⟩
    · rintro ⟨h0, h⟩ i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using h0
      · intro hi; simpa using h i (by simpa using hi)
  unfold sub
  simp only [key]
  cases b <;> simp

lemma condOne_cons_zero {n : ℕ} (F : Cube (n+1) → ℝ) (b : Bool) (x : Cube n) :
    condOne F (Fin.cons b x) 0 = (∑ y, sub F true y) / ∑ y, F y := by
  unfold condOne
  rw [Fin.update_cons_zero]
  simp only [Fin.val_zero, prefMass_zero]
  rw [show (0+1:ℕ) = 0+1 from rfl, prefMass_cons, prefMass_zero]

lemma condOne_cons_succ {n : ℕ} (F : Cube (n+1) → ℝ) (b : Bool) (x : Cube n) (i : Fin n) :
    condOne F (Fin.cons b x) i.succ = condOne (sub F b) x i := by
  unfold condOne
  rw [← Fin.cons_update]
  simp only [Fin.val_succ, prefMass_cons]
section
variable {Ω : Type*} [Fintype Ω]

lemma massOf_compl (R : Ω → ℝ) (S : Set Ω) : massOf R S + massOf R Sᶜ = ∑ x, R x := by
  classical
  unfold massOf; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : x ∈ S <;> simp [h]

lemma massOf_inter (R : Ω → ℝ) (hR : ∀ x, 0 ≤ R x) (S T : Set Ω) :
    massOf R S + massOf R T - ∑ x, R x ≤ massOf R (S ∩ T) := by
  classical
  unfold massOf; rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have := hR x
  by_cases h : x ∈ S <;> by_cases h' : x ∈ T <;> simp [h, h', this]

lemma massOf_mono (R : Ω → ℝ) (hR : ∀ x, 0 ≤ R x) {S T : Set Ω} (hST : S ⊆ T) :
    massOf R S ≤ massOf R T := by
  classical
  unfold massOf
  refine Finset.sum_le_sum fun x _ => ?_
  have := hR x
  by_cases h : x ∈ S
  · simp [h, hST h]
  · by_cases h' : x ∈ T <;> simp [h, h', this]

lemma massOf_nonneg (R : Ω → ℝ) (hR : ∀ x, 0 ≤ R x) (S : Set Ω) : 0 ≤ massOf R S := by
  classical
  unfold massOf
  exact Finset.sum_nonneg fun x _ => by split_ifs <;> simp [hR x]

lemma massOf_univ (R : Ω → ℝ) : massOf R Set.univ = ∑ x, R x := by
  simp [massOf]

lemma massOf_tv (P M : Ω → ℝ) (h : ∑ x, P x = ∑ x, M x) (S : Set Ω) :
    massOf M S - tv P M ≤ massOf P S := by
  classical
  have h1 : massOf M S - massOf P S ≤ massOf (fun x => |P x - M x|) S := by
    unfold massOf; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs
    · show M x - P x ≤ |P x - M x|
      rw [abs_sub_comm]; exact le_abs_self _
    · simp
  have h2 : massOf P Sᶜ - massOf M Sᶜ ≤ massOf (fun x => |P x - M x|) Sᶜ := by
    unfold massOf; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs
    · exact le_abs_self _
    · simp
  have h3 : massOf (fun x => |P x - M x|) S + massOf (fun x => |P x - M x|) Sᶜ
      = ∑ x, |P x - M x| := massOf_compl _ S
  have h4 := massOf_compl P S
  have h5 := massOf_compl M S
  unfold tv
  linarith

lemma tv_symm (P M : Ω → ℝ) : tv P M = tv M P := by
  unfold tv; congr 1; exact Finset.sum_congr rfl fun x _ => abs_sub_comm _ _

lemma tv_tri (P M R : Ω → ℝ) : tv P R ≤ tv P M + tv M R := by
  unfold tv; rw [← mul_add, ← Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => abs_sub_le _ _ _) (by norm_num)

lemma tv_nonneg (P M : Ω → ℝ) : 0 ≤ tv P M := by
  unfold tv; exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => abs_nonneg _)

lemma sum_abs_eq (P M : Ω → ℝ) : ∑ x, |P x - M x| = 2 * tv P M := by unfold tv; ring

lemma eq_of_tv {P M : Ω → ℝ} (h : tv P M = 0) : P = M := by
  have := sum_abs_eq P M
  rw [h, mul_zero, Finset.sum_eq_zero_iff_of_nonneg (fun x _ => abs_nonneg _)] at this
  funext x; have := this x (Finset.mem_univ _); rwa [abs_eq_zero, sub_eq_zero] at this
end
lemma sub_prodLaw {n : ℕ} (μ : Fin (n+1) → ℝ) (b : Bool) :
    sub (prodLaw μ) b = fun x => (if b then μ 0 else 1 - μ 0) * prodLaw (Fin.tail μ) x := by
  funext x
  unfold sub prodLaw
  rw [Fin.prod_univ_succ]
  simp [Fin.tail]

lemma sum_prodLaw : ∀ {n : ℕ} (μ : Fin n → ℝ), ∑ x, prodLaw μ x = 1
  | 0, μ => by simp [prodLaw]
  | n+1, μ => by
      rw [sum_cube_succ, sub_prodLaw, sub_prodLaw, ← Finset.mul_sum, ← Finset.mul_sum,
        sum_prodLaw]; simp

lemma prodLaw_pos {n : ℕ} {μ : Fin n → ℝ} (hμ : ∀ i, 0 < μ i ∧ μ i < 1) (x : Cube n) :
    0 < prodLaw μ x :=
  Finset.prod_pos fun i _ => by split_ifs <;> linarith [hμ i]

lemma prodLaw_nonneg {n : ℕ} {μ : Fin n → ℝ} (hμ : ∀ i, 0 ≤ μ i ∧ μ i ≤ 1) (x : Cube n) :
    0 ≤ prodLaw μ x :=
  Finset.prod_nonneg fun i _ => by split_ifs <;> linarith [hμ i]

lemma prefMass_smul {n : ℕ} (c : ℝ) (F : Cube n → ℝ) (x : Cube n) (t : ℕ) :
    prefMass (fun y => c * F y) x t = c * prefMass F x t := by
  unfold prefMass; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by split_ifs <;> simp

lemma prefMass_add {n : ℕ} (F G : Cube n → ℝ) (x : Cube n) (t : ℕ) :
    prefMass (fun y => F y + G y) x t = prefMass F x t + prefMass G x t := by
  unfold prefMass; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => by split_ifs <;> simp

lemma condOne_smul {n : ℕ} {c : ℝ} (hc : c ≠ 0) (F : Cube n → ℝ) (x : Cube n) (i : Fin n) :
    condOne (fun y => c * F y) x i = condOne F x i := by
  unfold condOne; rw [prefMass_smul, prefMass_smul, mul_div_mul_left _ _ hc]

lemma prefMass_pos {n : ℕ} {F : Cube n → ℝ} (hF : ∀ x, 0 < F x) (x : Cube n) (t : ℕ) :
    0 < prefMass F x t := by
  unfold prefMass
  refine Finset.sum_pos' (fun y _ => by split_ifs <;> simp [(hF y).le]) ⟨x, Finset.mem_univ _, ?_⟩
  simp [hF x]

lemma condOne_prodLaw : ∀ {n : ℕ} (μ : Fin n → ℝ) (_ : ∀ i, 0 < μ i ∧ μ i < 1) (x : Cube n)
    (i : Fin n), condOne (prodLaw μ) x i = μ i
  | 0, μ, h, x, i => i.elim0
  | n+1, μ, h, x, i => by
      rw [← Fin.cons_self_tail x]
      refine Fin.cases ?_ (fun i => ?_) i
      · rw [condOne_cons_zero, sum_prodLaw, sub_prodLaw, ← Finset.mul_sum, sum_prodLaw]; simp
      · rw [condOne_cons_succ, sub_prodLaw, condOne_smul]
        · exact condOne_prodLaw _ (fun i => h i.succ) _ _
        · have := h 0; split_ifs <;> linarith
end PMLaux
end

section
open PrefixMixLearn.Proper Finset PMLaux
set_option maxHeartbeats 800000
namespace TwoPaths
noncomputable section
open scoped Classical

variable {a b : ℕ}
lemma mix_law {d : ℕ} {w : ℝ} (hw : 0≤w) (hw' : w≤1) (ν μ : Fin d → ℝ)
    (p : IsLaw (prodLaw ν)) (q : IsLaw (prodLaw μ)) : IsLaw (mixLaw w ν μ) := by
  refine ⟨fun x => add_nonneg (mul_nonneg (sub_nonneg.mpr hw') (p.1 x)) (mul_nonneg hw (q.1 x)),?_⟩
  simp [mixLaw,sum_add_distrib,←mul_sum,sum_prodLaw]
lemma law_p {d : ℕ} {α : ℝ} {ν : Fin d → ℝ} (hα : 0<α) (hν : InBox α ν) : IsLaw (prodLaw ν) :=
  ⟨prodLaw_nonneg (fun i => ⟨hα.le.trans (hν i).1,(hν i).2.trans (sub_le_self _ hα.le)⟩),sum_prodLaw _⟩
lemma full_p {d : ℕ} {α : ℝ} {ν : Fin d → ℝ} (hα : 0<α) (hν : InBox α ν) : FullSupport (prodLaw ν) :=
  prodLaw_pos (fun i => ⟨hα.trans_le (hν i).1,lt_of_le_of_lt (hν i).2 (sub_lt_self _ hα)⟩)
lemma marginal_law {Y : Type} [Fintype Y] {P : Cube a × Y → ℝ} (h : IsLaw P) : IsLaw (marginalA P) :=
  ⟨fun x => sum_nonneg (fun y _ => h.1 _),(Fintype.sum_prod_type P).symm.trans h.2⟩
lemma marginal_full {Y : Type} [Fintype Y] [Nonempty Y] {P : Cube a × Y → ℝ} (h : FullSupport P) :
    FullSupport (marginalA P) := fun x => sum_pos (fun _ _ => h _) univ_nonempty
lemma tv_marg {Y : Type} [Fintype Y] (P Q : Cube a × Y → ℝ) :
    tv (marginalA P) (marginalA Q) ≤ tv P Q := by
  unfold tv marginalA;apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Fintype.sum_prod_type];exact sum_le_sum fun i _ => by rw [←sum_sub_distrib];exact abs_sum_le_sum_abs _ _
lemma marg_mix {Y : Type} [Fintype Y] (w : ℝ) (ν μ : Fin a → ℝ) {A B : Y → ℝ} (hA : IsLaw A) (hB : IsLaw B) :
    marginalA (condProdMix w ν μ A B) = mixLaw w ν μ := by
  funext i;simp only [marginalA,condProdMix,sum_add_distrib,←mul_sum,hA.2,hB.2,mul_one,mixLaw]

end
end TwoPaths
end

section
open PrefixMixLearn.Proper Finset
namespace TwoPaths
noncomputable section
open scoped Classical
variable {a b T M B : ℕ} {α τ η w S : ℝ}
def joint (h : a+b=T) (P : Cube T → ℝ) (p : Cube a × Cube b) := P (stitch h p.1 p.2)
def teacher (h : a+b=T) (P : Cube T → ℝ) (u : Cube a) (v : Cube b) :=
  joint h P (u,v) / marginalA (joint h P) u

def Packet.near (u : ℝ) (p q : Packet) :=
  |p.d-q.d| ≤ u ∧ |p.e-q.e| ≤ u ∧ |p.n-q.n| ≤ u ∧ |p.f-q.f| ≤ u

def Packet.divide (z : Packet) (r : ℝ) : Packet := ⟨z.d/r,z.e/r,z.n/r,z.f/r⟩

variable {d : ℕ} {Y : Type} [Fintype Y]
def ideal (P : Cube d × Y → ℝ) (e : Y → ℝ) (x : Cube d) (i : Fin d) : Packet :=
  ⟨prefMass (marginalA P) x i.val, prefMass (testedMass P e) x i.val,
   prefMass (marginalA P) (Function.update x i true) (i.val+1),
   prefMass (testedMass P e) (Function.update x i true) (i.val+1)⟩

def unmix (j : Bool) (P : Cube d × Y → ℝ) (e : Y → ℝ) (a b : ℝ) :=
  if j then unmixN1 P e a b else unmixN0 P e a b

end
end TwoPaths
end

section
open PrefixMixLearn.Proper Finset
namespace TwoPaths
noncomputable section
open scoped Classical
variable {T a b : ℕ} {β : Type}
lemma front_stitch (h : a+b=T) (x : Fin a → β) (y : Fin b → β) : front h (stitch h x y)=x := by
  funext i
  exact dif_pos i.isLt
lemma back_stitch (h : a+b=T) (x : Fin a → β) (y : Fin b → β) : back h (stitch h x y)=y := by
  funext i
  unfold back stitch
  rw [dif_neg (by simp : ¬ a + i.val < a)]
  congr 1
  exact Fin.ext (Nat.add_sub_cancel_left a i.val)
lemma stitch_proj (h : a+b=T) (x : Fin T → β) : stitch h (front h x) (back h x)=x := by
  funext i
  unfold stitch front back
  split_ifs with hi
  · rfl
  · congr 1
    exact Fin.ext (Nat.add_sub_of_le (not_lt.mp hi))

namespace P05
def joinEquiv (h : a+b=T) : Cube a × Cube b ≃ Cube T where
  toFun p := stitch h p.1 p.2
  invFun x := (front h x,back h x)
  left_inv p := Prod.ext (front_stitch h p.1 p.2) (back_stitch h p.1 p.2)
  right_inv x := stitch_proj h x
end P05
lemma split_sum (h : a+b=T) (f : Cube T → ℝ) :
    ∑ x, f x = ∑ u : Cube a, ∑ v : Cube b, f (stitch h u v) := by
  refine (Equiv.sum_comp (P05.joinEquiv h) f).symm.trans ?_
  rw [Fintype.sum_prod_type];rfl
lemma factor (h : a+b=T) (p : Fin T → ℝ) (u : Cube a) (v : Cube b) :
    prodLaw p (stitch h u v) = prodLaw (front h p) u * prodLaw (back h p) v := by
  subst T
  unfold prodLaw
  rw [Fin.prod_univ_add]
  have h₁ (i : Fin a) : stitch rfl u v (Fin.castAdd b i) = u i := congrFun (front_stitch rfl u v) i
  have h₂ (i : Fin b) : stitch rfl u v (Fin.natAdd a i) = v i := congrFun (back_stitch rfl u v) i
  simp only [h₁,h₂]
  rfl
lemma split_l2 (h : a+b=T) (p : Fin T → ℝ) :
    l2 p ^ 2 = l2 (front h p)^2 + l2 (back h p)^2 := by
  subst T
  unfold l2
  rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),Fin.sum_univ_add]
  rfl
lemma split_tv (h : a+b=T) (P Q : Cube T → ℝ) : tv (joint h P) (joint h Q)=tv P Q := by
  unfold tv
  rw [Fintype.sum_prod_type,split_sum h (fun x => |P x - Q x|)]
  rfl

namespace P05
lemma early (h : a+b=T) (x : Cube T) (u : Cube a) (v : Cube b) (l : ℕ) (hl : l ≤ a) :
    (∀ i : Fin T, i.val < l → stitch h u v i = x i) ↔ ∀ i : Fin a,i.val < l → u i=front h x i := by
  constructor
  · intro H i hi
    rw [←front_stitch h u v]
    exact H ⟨i.val,by omega⟩ hi
  · intro H i hi
    rw [stitch,dif_pos (lt_of_lt_of_le hi hl)]
    exact H ⟨i.val,lt_of_lt_of_le hi hl⟩ hi
lemma late (h : a+b=T) (x : Cube T) (u : Cube a) (v : Cube b) (l : ℕ) :
    (∀ i : Fin T, i.val < a+l → stitch h u v i = x i) ↔
    u=front h x ∧ ∀ i : Fin b,i.val < l → v i=back h x i := by
  constructor
  · intro H;constructor
    · funext i;rw [←front_stitch h u v]
      exact H ⟨i.val,by omega⟩ (by dsimp;omega)
    · intro i hi;rw [←back_stitch h u v]
      exact H ⟨a+i.val,by omega⟩ (by dsimp;omega)
  · rintro ⟨rfl,H⟩ i hi
    conv_rhs => rw [←stitch_proj h x]
    unfold stitch
    split_ifs with hia
    · rfl
    · exact H _ (by dsimp;omega)
lemma weighted (P g : Cube T → ℝ) (x : Cube T) (l : ℕ) :
    (∑ y, cylinder P x l y * g y) = prefMass (fun z => P z * g z) x l / prefMass P x l := by
  unfold cylinder
  conv_rhs => arg 1;unfold prefMass
  rw [Finset.sum_div];apply sum_congr rfl;intro y _
  split_ifs <;> simp [div_mul_eq_mul_div]
lemma marginal_pos (h : a+b=T) (P : Cube T → ℝ) (hf : FullSupport P) (u : Cube a) :
    0 < marginalA (joint h P) u :=
  Finset.sum_pos (fun v _ => hf (stitch h u v)) univ_nonempty
lemma pref_div (P : Cube b → ℝ) (x : Cube b) (l : ℕ) (c : ℝ) :
    prefMass (fun v => P v/c) x l = prefMass P x l / c := by
  unfold prefMass;rw [Finset.sum_div];apply sum_congr rfl;intro v _;split_ifs <;> simp
lemma child (P : Cube b → ℝ) (x : Cube b) (i : Fin b) :
    prefMass (fun y => P y * (if y i then 1 else 0)) x i.val =
      prefMass P (Function.update x i true) (i.val+1) := by
  unfold prefMass;apply sum_congr rfl;intro y _
  have e : (∀ j : Fin b,j.val < i.val+1 → y j=Function.update x i true j) ↔
      (∀ j : Fin b,j.val < i.val → y j=x j) ∧ y i=true := by
    constructor
    · intro H;refine ⟨?_,by simpa using H i (by omega)⟩
      intro j hj
      have hne : j≠i := fun he => (Nat.lt_irrefl _) (he ▸ hj)
      simpa [Function.update_of_ne hne] using H j (by omega)
    · rintro ⟨H,hi⟩ j hj;by_cases he : j=i
      · simpa [he] using hi
      · rw [Function.update_of_ne he];apply H;have hh : j.val ≠ i.val := fun hh => he (Fin.ext hh);omega
  by_cases hp : ∀ j : Fin b,j.val < i.val → y j=x j
  · rw [if_pos hp];by_cases hv : y i=true
    · rw [if_pos (e.mpr ⟨hp,hv⟩)];simp [hv]
    · rw [if_neg (fun h => hv (e.mp h).2)];simp [hv]
  · rw [if_neg hp,if_neg (fun h => hp (e.mp h).1)]
end P05

lemma pref_front (h : a+b=T) (P : Cube T → ℝ) (x : Cube T) (l : ℕ) (hl : l ≤ a) :
    prefMass P x l = prefMass (marginalA (joint h P)) (front h x) l := by
  unfold prefMass
  rw [split_sum h];apply sum_congr rfl;intro u _
  by_cases h₁ : ∀ i : Fin a,i.val < l → u i=front h x i
  · rw [if_pos h₁];unfold marginalA joint;apply sum_congr rfl;intro v _
    exact if_pos ((P05.early h x u v l hl).mpr h₁)
  · rw [if_neg h₁];apply sum_eq_zero;intro v _
    exact if_neg (mt (P05.early h x u v l hl).mp h₁)
lemma pref_back (h : a+b=T) (P : Cube T → ℝ) (x : Cube T) (l : ℕ) :
    prefMass P x (a+l) = prefMass (fun y => joint h P (front h x,y)) (back h x) l := by
  unfold prefMass
  rw [split_sum h,sum_eq_single (front h x)]
  · apply sum_congr rfl;intro v _;simp only [P05.late h x (front h x) v l,true_and,joint]
  · intro u _ hne;apply sum_eq_zero;intro v _;rw [if_neg (fun hh => hne ((P05.late h x u v l).mp hh).1)]
  · simp
lemma law_teacher (h : a+b=T) (P : Cube T → ℝ) (hf : FullSupport P) (u : Cube a) :
    IsLaw (teacher h P u) ∧ FullSupport (teacher h P u) := by
  have h₁ := P05.marginal_pos h P hf u
  have h₂ : FullSupport (teacher h P u) := fun v => div_pos (hf (stitch h u v)) h₁
  refine ⟨⟨fun v => (h₂ v).le,?_⟩,h₂⟩
  unfold teacher;rw [←Finset.sum_div];exact div_self h₁.ne'

-- Conditional statistics on the first view. g will be e times the
-- requested child's indicator or e alone, including the test e ≡ 1.
lemma cond_front (h : a+b=T) (P : Cube T → ℝ) (x : Cube T) (l : ℕ) (hl : l ≤ a)
    (g : Cube a × Cube b → ℝ) :
    (∑ y, cylinder P x l y * g (front h y,back h y)) =
      prefMass (fun u => ∑ v, joint h P (u,v) * g (u,v)) (front h x) l /
      prefMass (marginalA (joint h P)) (front h x) l := by
  rw [P05.weighted P (fun y => g (front h y,back h y)) x l,pref_front h P x l hl,
    pref_front h (fun y => P y * g (front h y,back h y)) x l hl]
  have eh : marginalA (joint h (fun y => P y * g (front h y,back h y))) =
      (fun u => ∑ v, joint h P (u,v) * g (u,v)) := by
    funext u;unfold marginalA;apply sum_congr rfl;intro v _
    simp only [joint,front_stitch,back_stitch]
  rw [eh]
-- Prefix u is the teacher, back h x is the path on which to evaluate it.
lemma cond_back (h : a+b=T) (P : Cube T → ℝ) (hf : FullSupport P) (x : Cube T) (i : Fin b) :
    (∑ y, cylinder P x (a+i.val) y * (if back h y i then 1 else 0)) =
      condOne (teacher h P (front h x)) (back h x) i := by
  rw [P05.weighted P (fun y => if back h y i then 1 else 0) x (a+i.val),
      pref_back h P x i.val,pref_back h (fun y => P y * (if back h y i then 1 else 0)) x i.val]
  let A := fun v : Cube b => joint h P (front h x,v)
  let c := marginalA (joint h P) (front h x)
  have hc : c ≠ 0 := (P05.marginal_pos h P hf _).ne'
  have e : (fun y : Cube b => joint h (fun t => P t * (if back h t i then 1 else 0)) (front h x,y)) =
      (fun y => A y * (if y i then 1 else 0)) := by
    funext y; simp only [A,joint,back_stitch]
  rw [e,P05.child A]
  change _ = prefMass (fun y => A y / c) (Function.update (back h x) i true) (i.val+1) /
      prefMass (fun y => A y / c) (back h x) i.val
  rw [P05.pref_div,P05.pref_div,div_div_div_cancel_right₀ hc]
end
end TwoPaths
end

section
namespace TwoPaths
open PrefixMixLearn.Proper Finset
noncomputable section
open scoped Classical
variable {T M a b : ℕ}
namespace P05Prefix
lemma in_unit (Z : Pool T M) (hm : 1 ≤ M) (i : Fin T) :
    0 ≤ frequency (heads i) Z ∧ frequency (heads i) Z ≤ 1 := by
  have hm' : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M from hm)
  unfold frequency
  refine ⟨div_nonneg (sum_nonneg (by intro j _;unfold heads;split_ifs <;> simp)) hm'.le,?_⟩
  rw [div_le_iff₀ hm',one_mul]
  apply (sum_le_sum (s:=univ) (fun j _ => (by unfold heads;split_ifs <;> simp : heads i (Z j) ≤ 1))).trans
  simp
lemma pos_pref (P : Cube a → ℝ) (hp : FullSupport P) (x : Cube a) (j : ℕ) : 0 < prefMass P x j := by
  unfold prefMass
  apply sum_pos'
  · intro y _;split_ifs;exact (hp y).le;exact le_rfl
  · exact ⟨x,mem_univ _,by rw [if_pos (by intro _ _;rfl)];exact hp x⟩
lemma self {P : Cube T → ℝ} {Z : Data T M} {F : Finset (Cube T → ℝ)} {u : ℝ}
    (c : clean u F P Z) (v : Fin M) (i : Fin T) (g : Cube T → ℝ) (hg : g ∈ F) :
    |frequency g (selfRow Z v i) - ∑ y, cylinder P (Z.1 v) i.val y * g y| ≤ u := by
  have e : splice (Z.1 v) (Z.1 v) (0 : Fin (T+1)).val = Z.1 v := by funext j; simp [splice]
  have h := c.2 0 v v i g hg
  unfold queryLaw at h;rw [e] at h;exact h

lemma normalized (h : a+b=T) (P : Cube T → ℝ) (x : Cube T) (i : Fin a) (e : Cube b → ℝ) :
    let z := front h x
    let H := joint h P
    let m := prefMass (marginalA H) z i.val
    let j : Fin T := ⟨i.val,by omega⟩
    (∑ y,cylinder P x i.val y * e (back h y)) = prefMass (testedMass H e) z i.val / m ∧
    (∑ y,cylinder P x i.val y * heads j y) = prefMass (marginalA H) (Function.update z i true) (i.val+1) / m ∧
    (∑ y,cylinder P x i.val y * (heads j y * e (back h y))) =
       prefMass (testedMass H e) (Function.update z i true) (i.val+1) / m := by
  intro z H m j
  have e1 : (fun u => ∑ v, joint h P (u,v) * e v) = testedMass H e := by
    funext u;unfold testedMass;exact sum_congr rfl fun v _ => mul_comm _ _
  have e2 : (fun u => ∑ v, joint h P (u,v) * heads i u) = (fun u => marginalA H u * heads i u) := by
    funext u;unfold marginalA;rw [Finset.sum_mul]
  have e3 : (fun u => ∑ v, joint h P (u,v) * (heads i u * e v)) = (fun u => testedMass H e u * heads i u) := by
    funext u;unfold testedMass;rw [Finset.sum_mul];refine sum_congr rfl ?_;intro v _;unfold H;ring
  have h1 := cond_front h P x i.val i.isLt.le (fun q => e q.2)
  have h2 := cond_front h P x i.val i.isLt.le (fun q => heads i q.1)
  have h3 := cond_front h P x i.val i.isLt.le (fun q => heads i q.1 * e q.2)
  dsimp only at h1 h2 h3
  rw [e1] at h1
  rw [e2] at h2
  rw [e3] at h3
  have he (R : Cube a → ℝ) : prefMass (fun u => R u * heads i u) (front h x) i.val =
      prefMass R (Function.update (front h x) i true) (i.val+1) := P05.child R (front h x) i
  rw [he] at h2 h3
  exact ⟨h1,h2,h3⟩
end P05Prefix

lemma ones_ok {P : Cube T → ℝ} (fp : FullSupport P) {Z : Data T M} (hm : 1 ≤ M)
    {F : Finset (Cube T → ℝ)} {u : ℝ} (c : clean u F P Z)
    (v : Fin M) (i : Fin T) (f : heads i ∈ F) :
    0 ≤ ones Z v i ∧ ones Z v i ≤ 1 ∧ |ones Z v i-condOne P (Z.1 v) i| ≤ u := by
  obtain ⟨hl,hh⟩ := P05Prefix.in_unit (selfRow Z v i) hm i
  have h := P05Prefix.self c v i (heads i) f
  rw [P05.weighted] at h
  have he : prefMass (fun z => P z * heads i z) (Z.1 v) i.val =
      prefMass P (Function.update (Z.1 v) i true) (i.val+1) := P05.child P (Z.1 v) i
  rw [he] at h
  exact ⟨hl,hh,h⟩

end
end TwoPaths
end

section
open PrefixMixLearn.Proper Finset
namespace TwoPaths
noncomputable section
open scoped Classical

variable {T a b : ℕ} {β : Type}

namespace P14Bisect

lemma same (p : Fin T → ℝ) : mixLaw (1/2) p p = prodLaw p := by
  funext x; unfold mixLaw; ring

lemma restored {α : ℝ} {p : Fin T → ℝ} (hp : InBox α p) :
    restore α (1/2) p p = prodLaw p := by
  have hm : clipBox α (fun i => (1 - 1/2) * p i + 1/2 * p i) = p := by
    funext i
    simp only [clipBox,show (1-1/2)*p i+1/2*p i=p i by ring,min_eq_right (hp i).2,max_eq_right (hp i).1]
  have hv : projBox α p (1/2) (fun i => p i-p i) = (fun _ => 0) := by
    funext i
    have h : (0:ℝ)<1/2 := by norm_num
    have h' : (0:ℝ)<1-1/2 := by norm_num
    have hl : boxLo α p (1/2) i ≤ 0 := max_le
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hp i).2) h.le)
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hp i).1) h'.le)
    have hu : 0 ≤ boxHi α p (1/2) i := le_min
      (div_nonneg (sub_nonneg.mpr (hp i).1) h.le)
      (div_nonneg (sub_nonneg.mpr (hp i).2) h'.le)
    simp only [projBox, sub_self,min_eq_right hu,max_eq_right hl]
  unfold restore
  simp only [hm,hv,mixMD,mul_zero,sub_zero,add_zero]
  exact same p

lemma nn (v : Fin T → ℝ) : 0 ≤ l2 v := Real.sqrt_nonneg _

-- The prefix ending at the first weak crossing of half the squared
-- distance and the suffix starting there both retain half the mass.
lemma pivot (dist : ∀ {n i j : ℕ} (h : i+j=n) (v : Fin n → ℝ),
      l2 v ^ 2 = l2 (front h v)^2 + l2 (back h v)^2)
    (hT : 1 ≤ T) (v : Fin T → ℝ) :
    ∃ (a b : ℕ) (p : a+1+b=T) (q : a+(1+b)=T),
      l2 v^2 ≤ 2*l2 (front p v)^2 ∧ l2 v^2 ≤ 2*l2 (back q v)^2 := by
  let crosses (j : ℕ) := ∃ (b : ℕ) (p : j+1+b=T), l2 v^2 ≤ 2*l2 (front p v)^2
  have hex : ∃ j, crosses j := by
    have p : T-1+1+0=T := by omega
    have he := dist p v
    have hz : l2 (back p v) = 0 := by simp [l2]
    refine ⟨T-1,0,p,?_⟩
    rw [hz] at he;linarith only [he,sq_nonneg (l2 v)]
  have select (a : ℕ) (h : crosses a) (hmin : ∀ j<a, ¬crosses j) :
      ∃ (b : ℕ) (p : a+1+b=T) (q : a+(1+b)=T),
        l2 v^2 ≤ 2*l2 (front p v)^2 ∧ l2 v^2 ≤ 2*l2 (back q v)^2 := by
    obtain ⟨b,p,hf⟩ := h
    have q : a+(1+b)=T := by omega
    refine ⟨b,p,q,hf,?_⟩
    have hleft : 2*l2 (front q v)^2 ≤ l2 v^2 := by
      cases a with
      | zero => simp [l2]
      | succ j => exact le_of_not_ge fun he => hmin j (Nat.lt_succ_self j) ⟨1+b,q,he⟩
    linarith only [hleft,dist q v]
  exact ⟨Nat.find hex,select _ (Nat.find_spec hex) fun j hj => Nat.find_min hex hj⟩

lemma signal {r s t : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hh : r^2 ≤ 2*s^2)
    (ht : min 1 s ≤ 64*t) : min 1 r ≤ 128*t := by
  have hb : r ≤ 2*s := by nlinarith only [hr,hs,hh]
  rcases le_total s 1 with h|h
  · rw [min_eq_right h] at ht;linarith only [min_le_right (1:ℝ) r,hb,ht]
  · rw [min_eq_left h] at ht;linarith only [min_le_left (1:ℝ) r,ht]

lemma norm_bound {r s t : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (he : r^2=s^2+t^2) : s ≤ r := by
  nlinarith only [hr,hs,he,sq_nonneg t]

end P14Bisect

-- F.1 with equal components throughout and w=1/2.
lemma product_upper : ProdUpper := by
  intro d α hp ha p q hp' hq'
  have ht := (lemma_f_1 α hp ha d (1/2) (by norm_num) (by norm_num) p p hp' hp' q q).2
  rw [P14Bisect.same, P14Bisect.restored hq'] at ht
  have hzero : l2 (fun _ : Fin d => (0:ℝ))=0 := by simp [l2]
  have hmean : (fun i => ((1-1/2)*q i+1/2*q i)-((1-1/2)*p i+1/2*p i)) = (fun i => q i-p i) := by
    funext i;ring
  simp only [hmean, sub_self, hzero,mul_zero,add_zero] at ht
  have hrev : l2 (fun i => q i-p i) = l2 (fun i => p i-q i) := by
    unfold l2;congr 1; exact sum_congr rfl fun i _ => by ring
  rw [hrev] at ht
  have hu : 0 < 2 * uOf α := by
    unfold uOf
    have : 0<1-α := by linarith
    positivity
  have hroot : α ≤ Real.sqrt (2 * uOf α) := by
    have h0 : α^2 ≤ 2*uOf α := by unfold uOf;nlinarith
    nlinarith only [hp,h0,Real.sq_sqrt hu.le,Real.sqrt_nonneg (2*uOf α)]
  have tv0 : 0 ≤ tv (prodLaw p) (prodLaw q) := by unfold tv;positivity
  exact (mul_le_mul_of_nonneg_right hroot tv0).trans (by
    rw [mul_comm];exact (le_div_iff₀ (Real.sqrt_pos.mpr hu)).mp ht)

-- Choose a pivot bisecting squared mass. Views A+pivot and pivot+B both have TV
-- signal. A and B may be empty and require only the norm upper bound.
lemma bisect
    (lower : ∀ {n : ℕ} {α : ℝ}, 0 < α → α < 1/2 → ∀ ν μ : Fin n → ℝ, InBox α ν → InBox α μ →
      min 1 (l2 (fun i => μ i-ν i)) ≤ 64 * tv (prodLaw μ) (prodLaw ν))
    (dist : ∀ {n i j : ℕ} (h : i+j=n) (v : Fin n → ℝ),
      l2 v ^ 2 = l2 (front h v)^2 + l2 (back h v)^2)
    {α : ℝ} (hp : 0 < α) (ha : α < 1/2) (hT : 1 ≤ T)
    (ν μ : Fin T → ℝ) (hν : InBox α ν) (hμ : InBox α μ) :
    let S := min 1 (l2 (fun i => μ i-ν i))
    ∃ (a b : ℕ) (p : a+1+b=T) (q : a+(1+b)=T),
      S ≤ 128 * tv (prodLaw (front p μ)) (prodLaw (front p ν)) ∧
      S ≤ 128 * tv (prodLaw (back q μ)) (prodLaw (back q ν)) ∧
      (S ≤ α/128 → l2 (fun i => front q μ i-front q ν i) ≤ S ∧
        l2 (fun i => back p μ i-back p ν i) ≤ S) := by
  let v := fun i => μ i-ν i
  obtain ⟨a,b,p,q,hl,hr⟩ := P14Bisect.pivot dist hT v
  refine ⟨a,b,p,q,?_,?_,?_⟩
  · have h1 : InBox α (front p ν) := fun i => hν ⟨i.val,by omega⟩
    have h2 : InBox α (front p μ) := fun i => hμ ⟨i.val,by omega⟩
    exact P14Bisect.signal (P14Bisect.nn v) (P14Bisect.nn (front p v)) hl (lower hp ha _ _ h1 h2)
  · have h1 : InBox α (back q ν) := fun i => hν ⟨a+i.val,by omega⟩
    have h2 : InBox α (back q μ) := fun i => hμ ⟨a+i.val,by omega⟩
    exact P14Bisect.signal (P14Bisect.nn v) (P14Bisect.nn (back q v)) hr (lower hp ha _ _ h1 h2)
  · change min 1 (l2 v) ≤ α/128 → l2 (front q v) ≤ min 1 (l2 v) ∧ l2 (back p v) ≤ min 1 (l2 v)
    intro hsmall
    have hle : l2 v ≤ 1 := by
      by_contra! h
      rw [min_eq_left h.le] at hsmall
      linarith only [hsmall,ha]
    rw [min_eq_right hle]
    exact ⟨P14Bisect.norm_bound (P14Bisect.nn v) (P14Bisect.nn _) (dist q v),
      P14Bisect.norm_bound (P14Bisect.nn v) (P14Bisect.nn _) ((dist p v).trans (add_comm _ _))⟩

end
end TwoPaths
end

section
open PrefixMixLearn.Proper Finset PMLaux
set_option maxHeartbeats 600000
namespace TwoPaths
noncomputable section
open scoped Classical

variable {T B j : ℕ} {α x : ℝ}
lemma val_mul (B k) : val B k * 2^B = (k:ℝ) := div_mul_cancel₀ _ (by positivity)
lemma mesh_pos (B) : 0 < mesh B := by unfold mesh;positivity
lemma val_mem {j B : ℕ} (h : j ≤ 2^B) : 0 ≤ val B j ∧ val B j ≤ 1 := by
  unfold val;constructor
  · positivity
  · rw [div_le_iff₀ (by positivity),one_mul];exact_mod_cast h
lemma half_grid (B : ℕ) (hb : 1 ≤ B) (ha : α ≤ 1/2) :
    ⌈α * 2^B⌉₊ ≤ 2^B - ⌈α * 2^B⌉₊ := by
  cases B with
  | zero => omega
  | succ B =>
    have t : ⌈α * 2^(B+1)⌉₊ ≤ 2^B := by
      apply Nat.ceil_le.mpr;push_cast;rw [pow_succ]
      have p : 0 < (2:ℝ)^B := by positivity
      linarith only [mul_le_mul_of_nonneg_right ha p.le]
    rw [pow_succ (2:ℕ)];omega
lemma digit_mem (hb : 1 ≤ B) (ha : α ≤ 1/2) (z : ℝ) :
    α ≤ val B (digit B α z) ∧ val B (digit B α z) ≤ 1-α := by
  let k := digit B α z
  let c := ⌈α * 2^B⌉₊
  have lo : c ≤ k := le_max_left _ _
  have hi : k ≤ 2^B - c := max_le (half_grid _ hb ha) (min_le_left _ _)
  have uc : c ≤ 2^B := (half_grid B hb ha).trans (Nat.sub_le _ _)
  have ub : ((k:ℝ) + c) ≤ 2^B := by exact_mod_cast (Nat.le_sub_iff_add_le uc).mp hi
  have v : α*2^B ≤ (c:ℝ) := Nat.le_ceil _
  change α ≤ (k:ℝ)/2^B ∧ (k:ℝ)/2^B ≤ 1-α
  rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  exact ⟨v.trans (Nat.cast_le.mpr lo),by linarith only [ub,v]⟩
lemma digit_close (hb : 1 ≤ B) (ha : 0 ≤ α) (ha' : α ≤ 1/2) (lo : α ≤ x) (hi : x ≤ 1-α) :
    |val B (digit B α x) - x| ≤ mesh B := by
  let c := ⌈α * 2^B⌉₊
  let y := ⌊x * 2^B⌋₊
  have p : 0 < (2:ℝ)^B := by positivity
  have pos : 0 ≤ x := ha.trans lo
  have ce : (c:ℝ) < α * 2^B + 1 := Nat.ceil_lt_add_one (by positivity)
  have le : (y:ℝ) ≤ x * 2^B := Nat.floor_le (by positivity)
  have ge : x * 2^B < (y:ℝ)+1 := Nat.lt_floor_add_one _
  have h : c ≤ 2^B := (half_grid _ hb ha').trans (Nat.sub_le _ _)
  change |((max c (min (2^B-c) y):ℕ) : ℝ)/2^B - x| ≤ 1/2^B
  rw [abs_sub_le_iff]
  push_cast [Nat.cast_sub h]
  constructor
  · rw [sub_le_iff_le_add,div_le_iff₀ p,add_mul,div_mul_cancel₀ _ p.ne']
    apply max_le
    · linarith only [ce,mul_le_mul_of_nonneg_right lo p.le]
    exact (min_le_right _ _).trans (by linarith only [le])
  · rw [sub_le_comm,le_div_iff₀ p,sub_mul,div_mul_cancel₀ _ p.ne']
    apply le_trans _ (le_max_right _ _)
    exact le_min (by linarith only [ce,mul_le_mul_of_nonneg_right hi p.le]) (by linarith only [ge])
lemma digit_clip (hb : 1 ≤ B) (ha : 0 ≤ α) (ha' : α ≤ 1/2) (x : ℝ) :
    |val B (digit B α x) - max α (min (1-α) x)| ≤ mesh B := by
  have yy := digit_mem hb ha' x
  have bound (z) (hz : α ≤ z) (hz' : z ≤ 1-α) := abs_le.mp (digit_close hb ha ha' hz hz')
  have mono : Monotone (fun x => val B (digit B α x)) := by
    intro i j h;apply div_le_div_of_nonneg_right _ (by positivity)
    exact Nat.cast_le.mpr (max_le_max le_rfl (min_le_min le_rfl (Nat.floor_mono (mul_le_mul_of_nonneg_right h (by positivity)))))
  by_cases low : x ≤ α
  · rw [min_eq_right (by linarith : x≤1-α),max_eq_left low];apply abs_le.mpr
    have m : val B (digit B α x) ≤ val B (digit B α α) := mono low
    constructor <;> linarith only [yy.1,m,(bound α le_rfl (by linarith)).2,mesh_pos B]
  by_cases high : 1-α ≤ x
  · rw [min_eq_left high,max_eq_right (by linarith : α ≤ 1-α)];apply abs_le.mpr
    have m : val B (digit B α (1-α)) ≤ val B (digit B α x) := mono high
    constructor <;> linarith only [yy.2,m,(bound (1-α) (by linarith) le_rfl).1,mesh_pos B]
  rw [min_eq_right (le_of_not_ge high),max_eq_right (le_of_not_ge low)];exact digit_close hb ha ha' (le_of_not_ge low) (le_of_not_ge high)
lemma roundOk (hb : 1≤B) (ha' : α ≤ 1/2) (p : Fin T → ℝ) :
    InBox α (dyadicVec B (roundV B α p)) := fun i => digit_mem hb ha' _
lemma roundProper (hb : 1≤B) (ha' : α ≤ 1/2) (p q : Fin T → ℝ) (j : ℕ) :
    IsProperMixCode α (rounded B α p q j) :=
  ⟨hb,min_le_right _ _,roundOk hb ha' _,roundOk hb ha' _⟩

lemma l2_of_bound {p : Fin T → ℝ} {z : ℝ} (hz : 0 ≤ z) (e : ∀ i, |p i| ≤ z) : l2 p ≤ T*z := by
  have a : ∑ i, p i ^ 2 ≤ (T:ℝ)*z^2 := by
    simpa using sum_le_sum (s:=univ) (fun i _ => sq_le_sq.mpr ((e i).trans (le_abs_self _)))
  apply Real.sqrt_le_iff.mpr;constructor
  · positivity
  · rw [mul_pow];apply a.trans;apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact_mod_cast Nat.le_self_pow (by decide : 2≠0) T

lemma proper_approx {p : Fin T → ℝ} (hb : 1≤B) (ha : 0<α) (ha' : α<1/2) (hp : InBox α p) :
    α * tv (prodLaw (dyadicVec B (roundV B α p))) (prodLaw p) ≤ T*mesh B :=
  (product_upper ha ha' _ _ (roundOk hb ha'.le p) hp).trans (l2_of_bound (mesh_pos B).le
    (fun i => digit_close hb ha.le ha'.le (hp i).1 (hp i).2))

lemma mixture_cost {X : Type} [Fintype X] {p q p' q' : X → ℝ} {w w' : ℝ}
    (hp' : IsLaw p') (hq' : IsLaw q') (hw : 0≤w) (hw' : w≤1) :
    tv (fun x => (1-w')*p' x + w'*q' x) (fun x => (1-w)*p x + w*q x) ≤
      |w'-w| + ((1-w)*tv p' p + w*tv q' q) := by
  have one (x) : |(1-w')*p' x + w'*q' x - ((1-w)*p x + w*q x)| ≤
      |w'-w| * (p' x+q' x) + ((1-w)*|p' x-p x|+w*|q' x-q x|) := by
    rw [show (1-w')*p' x+w'*q' x-((1-w)*p x+w*q x) =
      (w'-w)*(q' x-p' x)+((1-w)*(p' x-p x)+w*(q' x-q x)) by ring]
    apply (abs_add_le _ _).trans;apply add_le_add
    · rw [abs_mul];apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      simpa [abs_of_nonneg (hp'.1 x),abs_of_nonneg (hq'.1 x),add_comm] using abs_sub (q' x) (p' x)
    · exact (abs_add_le _ _).trans (by rw [abs_mul,abs_mul w,abs_of_nonneg hw,abs_of_nonneg (sub_nonneg.mpr hw')])
  have h := sum_le_sum (s:=univ) (fun x _ => one x)
  simp only [sum_add_distrib,←mul_sum,hp'.2,hq'.2] at h
  unfold tv;linarith only [h]
end
end TwoPaths
end

section
open PrefixMixLearn.Proper Finset PMLaux
set_option maxHeartbeats 700000
namespace TwoPaths
noncomputable section
open scoped Classical

variable {T M B : ℕ} {α τ η : ℝ}
namespace Radius
variable (g : Radius T M B α τ)
include g
lemma hp : 0 < α := g.positive.trans_le g.balance
lemma h1 : α ≤ 1 := g.upper.le.trans (by norm_num)
lemma t1 : τ ≤ 1 := g.balance.trans g.h1
lemma N : 1 ≤ M := g.Tpos.trans g.more.le
lemma N2 : 1 < M := g.Tpos.trans_lt g.more
lemma shrink {k l : ℕ} (h : k ≤ l) : τ^l ≤ τ^k := pow_le_pow_of_le_one g.positive.le g.t1 h
lemma shrink1 {k : ℕ} (h : 1≤k) : τ^k ≤ τ := by simpa using g.shrink h
lemma mesh4 : mesh B ≤ τ^4 := g.cell.trans (g.shrink (by decide))
lemma mesh32 : mesh B ≤ τ^32 := g.cell.trans (g.shrink (by decide))
lemma steps : (T:ℝ)*τ^4 ≤ τ^2 := by
  calc
    _ = ((T:ℝ)*τ)*τ^3 := by ring
    _ ≤ 1*τ^3 := mul_le_mul_of_nonneg_right g.short (pow_nonneg g.positive.le _)
    _ ≤ τ^2 := by rw [one_mul];exact g.shrink (by decide)
lemma grid_cost : (T:ℝ)*mesh B ≤ τ^2*α/128 := by
  calc
    _ ≤ (T:ℝ)*τ^4*τ := by rw [mul_assoc,←pow_succ];exact mul_le_mul_of_nonneg_left (g.cell.trans (g.shrink (by decide))) (Nat.cast_nonneg _)
    _ = ((T:ℝ)*τ)*τ^2*τ*τ := by ring
    _ ≤ 1*τ^2*α*(1/128) := by
      apply mul_le_mul _ g.tiny (by positivity [g.positive]) (by positivity [g.hp])
      exact mul_le_mul (mul_le_mul_of_nonneg_right g.short (sq_nonneg _)) g.balance g.positive.le (by positivity)
    _ = _ := by ring
lemma code_ok (Z : Data T M) (c : Trial T M) : IsProperMixCode α (candidate B α Z c) :=
  roundProper g.bits g.upper.le _ _ _
lemma code_cap (Z : Data T M) (c : Trial T M) :
    (∀ i, (candidate B α Z c).k0 i ≤ 2^B) ∧ (∀ i, (candidate B α Z c).k1 i ≤ 2^B) ∧
    (candidate B α Z c).j ≤ 2^B := by
  have h := g.code_ok Z c
  have lim (v : Fin T → ℕ) (hv : InBox α (dyadicVec B v)) (i : Fin T) : v i ≤ 2^B := by
    have e := (hv i).2.trans (sub_le_self _ g.hp.le)
    unfold dyadicVec at e;rw [div_le_iff₀ (by positivity),one_mul] at e;exact_mod_cast e
  exact ⟨lim _ h.2.2.1,lim _ h.2.2.2,h.2.1⟩
lemma code_law (Z : Data T M) (c : Trial T M) : IsLaw (mixOfCode (candidate B α Z c)) := by
  have h := g.code_ok Z c
  exact mix_law (val_mem h.2.1).1 (val_mem h.2.1).2 _ _ (law_p g.hp h.2.2.1) (law_p g.hp h.2.2.2)
end Radius

lemma tv_bound {X : Type} [Fintype X] {R S : X → ℝ} (p : IsLaw R) (q : IsLaw S) : tv R S ≤ 1 := by
  have h (x) : |R x-S x| ≤ R x+S x := by
    simpa [abs_of_nonneg (p.1 x),abs_of_nonneg (q.1 x)] using abs_sub (R x) (S x)
  have h' := sum_le_sum (s:=univ) (fun x _ => h x)
  rw [sum_add_distrib,p.2,q.2] at h';unfold tv;linarith only [h']

lemma opt_nn (P : Cube T → ℝ) (α : ℝ) : 0 ≤ OPT2 α P := by
  apply Real.sInf_nonneg;rintro _ ⟨Q,_,rfl⟩;exact tv_nonneg _ _

lemma almost (P : Cube T → ℝ) (g : Radius T M B α τ) :
    ∃ p q : Fin T → ℝ, ∃ w : ℝ, InBox α p ∧ InBox α q ∧ 0 ≤ w ∧ w ≤ 1 ∧
      tv P (mixLaw w p q) < OPT2 α P + τ^2/2 := by
  let v := fun _ : Fin T => (1/2:ℝ)
  have hv : InBox α v := fun i => ⟨g.upper.le,by dsimp [v];linarith only [g.upper]⟩
  have ne : ((fun Q => tv P Q) '' M2Class α T).Nonempty :=
    ⟨_,mixLaw 0 v v,⟨0,v,v,le_rfl,zero_le_one,hv,hv,rfl⟩,rfl⟩
  have ht := g.positive
  have e : OPT2 α P < OPT2 α P + τ^2/2 := lt_add_of_pos_right _ (by positivity)
  obtain ⟨_,⟨_,⟨w,p,q,hw,hw',hp,hq,rfl⟩,rfl⟩,h⟩ := exists_lt_of_csInf_lt ne e
  exact ⟨p,q,w,hp,hq,hw,hw',h⟩

lemma grid_weight (B : ℕ) {z : ℝ} (hz : 0≤z) (hz' : z≤1) :
    ∃ k : ℕ, k ≤ 2^B ∧ |val B k-z| ≤ mesh B := by
  let k := ⌊z*2^B⌋₊
  have lo : (k:ℝ) ≤ z*2^B := Nat.floor_le (by positivity)
  have hi : z*2^B < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have bd : (k:ℝ) ≤ 2^B := lo.trans (mul_le_of_le_one_left (by positivity) hz')
  refine ⟨k,by exact_mod_cast bd,?_⟩
  rw [abs_sub_le_iff];unfold val mesh;constructor
  · exact (sub_nonpos.mpr ((div_le_iff₀ (by positivity)).mpr lo)).trans (by positivity)
  rw [sub_le_comm,le_div_iff₀ (by positivity),sub_mul,div_mul_cancel₀ _ (by positivity)];linarith only [hi]

lemma near_code (P : Cube T → ℝ) (g : Radius T M B α τ) :
    ∃ j : ℕ, ∃ r s : Fin T → ℕ, j ≤ 2^B ∧ (∀ i, r i ≤ 2^B) ∧ (∀ i, s i ≤ 2^B) ∧
      InBox α (dyadicVec B r) ∧ InBox α (dyadicVec B s) ∧
      tv P (mixLaw (val B j) (dyadicVec B r) (dyadicVec B s)) ≤ OPT2 α P + τ^2 := by
  obtain ⟨p,q,w,hp,hq,hw,hw',cost⟩ := almost P g
  obtain ⟨j,hj,ej⟩ := grid_weight B hw hw'
  let r := roundV B α p;let s := roundV B α q
  have hr : InBox α (dyadicVec B r) := roundOk g.bits g.upper.le _
  have hs : InBox α (dyadicVec B s) := roundOk g.bits g.upper.le _
  have bd (i : Fin T) (x : Fin T → ℝ) : roundV B α x i ≤ 2^B := by
    have u := (digit_mem g.bits g.upper.le (x i)).2.trans (sub_le_self _ g.hp.le)
    unfold val at u;rw [div_le_iff₀ (by positivity),one_mul] at u;unfold roundV;exact_mod_cast u
  refine ⟨j,r,s,hj,fun i => bd i _,fun i => bd i _,hr,hs,?_⟩
  have pay {v : Fin T → ℝ} (h : InBox α v) :
      tv (prodLaw (dyadicVec B (roundV B α v))) (prodLaw v) ≤ τ^2/128 := by
    apply le_of_mul_le_mul_left _ g.hp
    exact (proper_approx g.bits g.hp g.upper h).trans (g.grid_cost.trans (le_of_eq (by ring)))
  have z := mixture_cost (p:=prodLaw p) (q:=prodLaw q) (w':=val B j) (law_p g.hp hr) (law_p g.hp hs) hw hw'
  have z' := add_le_add ej (add_le_add (mul_le_mul_of_nonneg_left (pay hp) (sub_nonneg.mpr hw'))
    (mul_le_mul_of_nonneg_left (pay hq) hw))
  have z0 : tv (mixLaw (val B j) (dyadicVec B r) (dyadicVec B s)) (mixLaw w p q) ≤
      mesh B + ((1-w)*(τ^2/128)+w*(τ^2/128)) := z.trans z'
  have sm : mesh B ≤ τ^2/128 := by
    have h := g.cell.trans (g.shrink (by decide : 3 ≤ 128))
    rw [pow_succ] at h;exact h.trans ((mul_le_mul_of_nonneg_left g.tiny (sq_nonneg _)).trans (le_of_eq (by ring)))
  apply (tv_tri P (mixLaw w p q) _).trans
  rw [tv_symm (mixLaw w p q)];linarith only [z0,cost,sm,sq_nonneg τ]
end
end TwoPaths
end

section
open PrefixMixLearn.Proper Finset PMLaux
set_option maxHeartbeats 600000
namespace TwoPaths
noncomputable section
open scoped Classical

variable {a b T M B : ℕ} {α τ η w S : ℝ}

namespace Strong
lemma extract (g : Radius T M B α τ) (hw : 0≤w) (hw' : w≤1) (sep : 0 ≤ S)
    (cap : S ≤ 1) (lo : τ^2 ≤ η) (sm : 2^90 * η ≤ α^2*w*(1-w)*S^2) : Strong α τ η w S := by
  have p := (sq_pos_of_pos g.positive).trans_le lo
  have q := lt_of_lt_of_le (by positivity : 0 < (2:ℝ)^90*η) sm
  refine ⟨hw.lt_of_ne ?_,hw'.lt_of_ne ?_,sep.lt_of_ne ?_,cap,lo,sm⟩
  · intro e;rw [←e] at q;simp at q
  · intro e;rw [e] at q;simp at q
  · intro e;rw [←e] at q;simp at q
variable (c : Strong α τ η w S) (g : Radius T M B α τ)
include c g
lemma pos : 0 < η := (sq_pos_of_pos g.positive).trans_le c.lower
lemma room : 2^90 * η ≤ w*(1-w)*S := by
  have a1 := g.h1;have aw := c.hw;have as' := c.sep;have u := sub_pos.mpr c.hw'
  apply c.small.trans
  have p : α^2 ≤ 1 := pow_le_one₀ g.hp.le a1
  have q : S^2 ≤ S := by rw [sq];exact mul_le_of_le_one_left as'.le c.cap
  apply mul_le_mul _ q (sq_nonneg _) (by positivity)
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left aw.le p) u.le
lemma margin : 2^90 * η ≤ S ∧ 2^90 * η ≤ w ∧ 2^90 * η ≤ 1-w := by
  have a := c.hw;have b:=sub_pos.mpr c.hw';have y:=c.sep
  have h : w*(1-w) ≤ w := mul_le_of_le_one_right a.le (sub_le_self 1 a.le)
  have k : w*(1-w) ≤ 1-w := mul_le_of_le_one_left b.le c.hw'.le
  have h1 := (c.room g).trans (mul_le_of_le_one_right (mul_pos a b).le c.cap)
  exact ⟨(c.room g).trans (mul_le_of_le_one_left y.le (h.trans c.hw'.le)),h1.trans h,h1.trans k⟩
lemma prior0 : τ^2/64 ≤ (1-w)/64 := by linarith only [(c.margin g).2.2,c.lower,c.pos g]
lemma prior1 : τ^2/64 ≤ w/64 := by linarith only [(c.margin g).2.1,c.lower,c.pos g]
lemma gap {x y : ℝ} (h : S ≤ 8192 * (y-x)) : τ^2 ≤ y-x := by
  linarith only [h,(c.margin g).1,c.lower,c.pos g]
end Strong

def flag {X : Type} (G : Set X) (x : X) : ℝ := if x ∈ G then 1 else 0
lemma hit_steady {P : Cube T → ℝ} {X : Pool T M} {F : Finset (Cube T → ℝ)}
    (ha : 0<τ) (hb : τ ≤ 1/128) (h : steady (τ^256) F P X)
    (A : Finset (Set (Cube T))) (cover : ∀ G ∈ A, flag G ∈ F) : Hits P τ X A := by
  intro G hG mass
  have ht := (abs_le.mp (h _ (cover G hG))).1
  by_contra! none
  have z : frequency (flag G) X=0 := by simp [frequency,flag,none]
  have p : (∑ y, P y * flag G y) = massOf P G := by simp [flag,massOf,mul_ite]
  rw [z,p] at ht
  have lt : τ < 1 := by linarith only [hb]
  have l : τ^256 < τ^2 := by
    apply lt_of_le_of_lt (pow_le_pow_of_le_one ha.le lt.le (by decide : 3 ≤ 256))
    rw [pow_succ];exact mul_lt_of_lt_one_right (by positivity) lt
  linarith only [l,ht,mass]

lemma paths {X : Type} (G H : Set X) (p : Prop) (eq : p → G=H) {m : ℕ}
    (Y : Fin m → X) (fst : ∃ i, Y i ∈ G) (snd : ∃ i, Y i ∈ H) :
    ∃ c : Bool → Fin m, Y (c false) ∈ G ∧ Y (c true) ∈ H ∧ (p → Y (c false)=Y (c true)) := by
  obtain ⟨i,hi⟩ := fst;obtain ⟨j,hj⟩ := snd
  by_cases e:p
  · exact ⟨fun _ => i,hi,eq e ▸ hi,fun _ => rfl⟩
  exact ⟨fun b => if b then j else i,hi,hj,fun h => (e h).elim⟩
end
end TwoPaths
end

section
open PrefixMixLearn.Proper Finset
namespace TwoPaths
noncomputable section
open scoped Classical

namespace SafeAux
-- Prefix identities adapted from wurtle / P03, E1 (b755d13f-2aff-4f56-866e-1933b2a6c514)
-- and B4 (a7a7f210-a28c-4ab4-b074-4920306503af). The envelope and its
-- change-of-measure argument below do not require a coherent noisy law.
variable {d n m a k h : ℕ} {ξ : ℚ} {p t u v : ℝ} {F H : Cube d → ℝ} {x y : Cube d}
def Ag (h : ℕ) (x y : Cube d) := ∀ j : Fin d, j.val < h → x j = y j
lemma Ag.self (h : ℕ) (x : Cube d) : Ag h x x := fun _ _ => rfl
lemma Ag.rev (e : Ag h x y) : Ag h y x := fun j hj => (e j hj).symm
lemma Ag.chain {z : Cube d} (e : Ag h x y) (e' : Ag h y z) : Ag h x z := fun i hi => (e i hi).trans (e' i hi)
lemma Ag.mono (e : Ag n x y) (h : m ≤ n) : Ag m x y := fun i hi => e i (hi.trans_le h)
lemma next_bit (i : Fin d) : Ag (i.val+1) y x ↔ Ag i.val y x ∧ y i=x i := by
  refine ⟨fun e => ⟨e.mono (by omega),e i (by omega)⟩,?_⟩
  rintro ⟨e,h⟩ j hj
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h'|h'
  · exact e j h'
  · rw [Fin.ext h'];exact h
lemma pm (F : Cube d → ℝ) (x) (h : ℕ) : prefMass F x h = ∑ y, if Ag h y x then F y else 0 := by
  unfold prefMass Ag;congr!
lemma p0 (hf : IsLaw F) (x) : prefMass F x 0 = 1 := by simpa [prefMass] using hf.2
lemma pd (F : Cube d → ℝ) (x) : prefMass F x d = F x := by
  have e (y) : Ag d y x ↔ y=x := ⟨fun h => funext (fun j => h j j.isLt),by rintro rfl;exact .self _ _⟩
  simp [pm,e]
lemma ppos (hf : FullSupport F) (x) (h) : 0 < prefMass F x h := by
  rw [pm];apply sum_pos';intro y _;split;exact (hf y).le;exact le_rfl
  exact ⟨x,mem_univ _,by rw [if_pos (Ag.self _ _)];exact hf x⟩
lemma pcongr (F : Cube d → ℝ) (e : Ag h x y) : prefMass F x h = prefMass F y h := by
  rw [pm,pm];apply sum_congr rfl;intro z _
  rw [show Ag h z x ↔ Ag h z y from ⟨fun a => a.chain e,fun a => a.chain e.rev⟩]

def prob (F : Cube d → ℝ) (x : Cube d) (h : ℕ) := prefMass F x (h+1) / prefMass F x h
lemma prob_pos (hf : FullSupport F) (x h) : 0 < prob F x h := div_pos (ppos hf _ _) (ppos hf _ _)
lemma link (hf : FullSupport F) (x h) : prob F x h * prefMass F x h = prefMass F x (h+1) :=
  div_mul_cancel₀ _ (ppos hf _ _).ne'

def sibling (i : Fin d) (x : Cube d) := Function.update x i (!(x i))
lemma sib_ag (i : Fin d) (x : Cube d) : Ag i.val (sibling i x) x := by
  intro j hj;exact Function.update_of_ne (by rintro rfl;omega) _ _
lemma parent_sum (F : Cube d → ℝ) (x) (i : Fin d) :
    prefMass F x i.val = prefMass F x (i.val+1) + prefMass F (sibling i x) (i.val+1) := by
  rw [pm,pm,pm,← sum_add_distrib];apply sum_congr rfl;intro y _
  have e : Ag i.val y (sibling i x) ↔ Ag i.val y x := ⟨fun h => h.chain (sib_ag i x), fun h => h.chain (sib_ag i x).rev⟩
  rw [next_bit,next_bit,e];by_cases h : Ag i.val y x
  · simp only [h,if_true,true_and,sibling,Function.update_self];cases x i <;> cases y i <;> simp
  · simp [h]

lemma prob_pair (hs : FullSupport F) (x) (i : Fin d) :
    prob F x i.val + prob F (sibling i x) i.val = 1 := by
  unfold prob
  rw [pcongr F (sib_ag i x),← add_div,←parent_sum F x i,div_self (ppos hs _ _).ne']

lemma next_prob (hs : FullSupport F) (x) (i : Fin d) :
    (if x i then condOne F x i else 1-condOne F x i) = prob F x i.val := by
  by_cases h : x i=true
  · rw [if_pos h,condOne,show Function.update x i true=x by rw [←h, Function.update_eq_self]];rfl
  · have h0 : x i=false := Bool.eq_false_iff.mpr h
    have h1 : condOne F x i=prob F (sibling i x) i.val := by
      rw [prob,pcongr F (sib_ag i x),condOne];simp [sibling,h0]
    rw [if_neg h,h1];linarith only [prob_pair hs x i]

lemma extend_prod (a : Fin d → ℝ) (i : Fin d) :
    (∏ j, if j.val < i.val+1 then a j else 1) = a i * ∏ j, if j.val < i.val then a j else 1 := by
  have e : (∏ j : Fin d, if j=i then a j else 1)=a i := by simp
  conv_rhs => lhs;rw [← e]
  rw [← prod_mul_distrib];apply prod_congr rfl;intro j _
  by_cases h : j=i
  · subst j;simp
  · have h0 : j.val ≠ i.val := mt Fin.ext h
    have h1 : j.val < i.val+1 ↔ j.val < i.val := by omega
    simp only [if_neg h,one_mul,h1]

/-- Path envelope: the next-branch mass is inflated by u at each node. -/
def upper (F : Cube d → ℝ) (u : ℝ) (x : Cube d) (k : ℕ) :=
  ∏ i : Fin d,if i.val < k then prob F x i.val + u else 1
lemma upper_congr (F : Cube d → ℝ) (u : ℝ) (e : Ag k x y) : upper F u x k=upper F u y k := by
  apply prod_congr rfl;intro i _;split
  next h => rw [prob,prob,pcongr F (e.mono (Nat.succ_le_of_lt h)),pcongr F (e.mono h.le)]
  next => rfl
lemma upper_step (F : Cube d → ℝ) (u : ℝ) (x : Cube d) (i : Fin d) :
    upper F u x (i.val+1)=(prob F x i.val+u)*upper F u x i.val :=
  extend_prod (fun j => prob F x j.val + u) i
lemma upper_mono (hf : IsLaw F) (hs : FullSupport F) (hu : 0 < u) (x) (k) (hk : k ≤ d) :
    prefMass F x k ≤ upper F u x k := by
  induction k with
  | zero => simp [p0 hf,upper]
  | succ k ih =>
    rw [←link hs x k,show upper F u x (k+1)=(prob F x k+u)*upper F u x k from upper_step F u x ⟨k,hk⟩]
    exact mul_le_mul (le_add_of_nonneg_right hu.le) (ih (by omega)) (ppos hs x k).le (add_nonneg (prob_pos hs x k).le hu.le)

lemma product_error (hf : IsLaw F) (hs : FullSupport F) (hu : 0 < u) (x) (r : Fin d → ℝ)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1 ∧ |r i - condOne F x i| ≤ u) (k) (hk : k ≤ d) :
    |along x r k - prefMass F x k| ≤ upper F u x k - prefMass F x k := by
  induction k with
  | zero => simp [p0 hf,along,upper]
  | succ k ih =>
    let i : Fin d := ⟨k,hk⟩
    let a := if x i then r i else 1-r i
    have he : |a-prob F x k| ≤ u := by
      change |a-prob F x i.val| ≤ u
      rw [←next_prob hs];unfold a;split
      · exact (hr i).2.2
      · rw [show 1-r i-(1-condOne F x i)=-(r i-condOne F x i) by ring,abs_neg];exact (hr i).2.2
    have ha : 0 ≤ a := by unfold a;split;exact (hr i).1;exact sub_nonneg.mpr (hr i).2.1
    have he' : along x r (k+1)=a*along x r k := extend_prod (fun j => if x j then r j else 1-r j) i
    have hu' : upper F u x (k+1)=(prob F x k+u)*upper F u x k := upper_step F u x i
    have hpre := (ppos hs x k).le
    have ih' := ih (by omega)
    rw [he',hu',←link hs x k]
    calc
      _ = |a*(along x r k-prefMass F x k)+(a-prob F x k)*prefMass F x k| := by congr 1;ring
      _ ≤ |a*(along x r k-prefMass F x k)|+|(a-prob F x k)*prefMass F x k| := abs_add_le _ _
      _ ≤ (prob F x k+u)*(upper F u x k-prefMass F x k)+u*prefMass F x k := by
        rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hpre]
        exact add_le_add (mul_le_mul (by linarith only [(abs_le.mp he).2]) ih' (abs_nonneg _) (add_nonneg (prob_pos hs _ _).le hu.le)) (mul_le_mul_of_nonneg_right he hpre)
      _ = _ := by ring

/-- The full-depth envelope is a finite measure. Summing over suffixes
pays one common normalizer for each remaining level. -/
def inflated (F : Cube d → ℝ) (u : ℝ) (x : Cube d) := upper F u x d
lemma inflated_pref (hs : FullSupport F) (u : ℝ) (k : ℕ) (hk : k ≤ d) (x : Cube d) :
    prefMass (inflated F u) x k = (1+2*u)^(d-k)*upper F u x k := by
  induction hk using Nat.decreasingInduction generalizing x with
  | self => rw [pd,Nat.sub_self,pow_zero,one_mul];rfl
  | of_succ k h ih =>
    let i : Fin d := ⟨k,h⟩
    have he : prefMass (inflated F u) x k=prefMass (inflated F u) x (k+1)+prefMass (inflated F u) (sibling i x) (k+1) := parent_sum _ x i
    have hu (y : Cube d) : upper F u y (k+1)=(prob F y k+u)*upper F u y k := upper_step F u y i
    have hc : upper F u (sibling i x) k=upper F u x k := upper_congr _ _ (sib_ag i x)
    have h1 : prob F x k+prob F (sibling i x) k=1 := prob_pair hs x i
    rw [he,ih x,ih (sibling i x),hu,hu,hc,show d-k=d-(k+1)+1 by omega,pow_succ,show prob F (sibling i x) k=1-prob F x k by linarith only [h1]];ring
lemma inflated_total (hs : FullSupport F) (u : ℝ) : ∑ x,inflated F u x=(1+2*u)^d := by
  simpa [prefMass,upper] using inflated_pref hs u 0 (Nat.zero_le _) (fun _ => false)

/-- Prefix change of measure. Condition on a prefix under P; after
swapping the two sums the weights over completions add to one. -/
lemma transfer (hs : FullSupport F) (G : Cube d → ℝ) (k : ℕ) :
    ∑ x, F x / prefMass F x k * prefMass G x k = ∑ y,G y := by
  simp_rw [pm G,mul_sum];rw [sum_comm];apply sum_congr rfl;intro y _
  have he : (∑ x, F x / prefMass F x k * (if Ag k y x then G y else 0))=
      prefMass F y k / prefMass F y k * G y := by
    conv_rhs => lhs;lhs;rw [pm]
    rw [sum_div,sum_mul];apply sum_congr rfl;intro x _
    rw [show Ag k y x ↔ Ag k x y from ⟨Ag.rev,Ag.rev⟩]
    split
    next h => rw [pcongr F h]
    next => simp
  rw [he,div_self (ppos hs y k).ne',one_mul]

lemma inflated_err (hu : 0 < u) (h : 4*((d:ℝ)+1)*u ≤ 1) :
    (1+2*u)^d - 1 ≤ 4*d*u := by
  suffices hh : ∀ k : ℕ,k ≤ d → (1+2*u)^k ≤ 1+4*k*u by linarith only [hh d le_rfl]
  intro k hk;induction k with
  | zero => simp
  | succ k ih =>
    have h0 : (k:ℝ)≤ d := by exact_mod_cast (show k ≤ d by omega)
    have h1 : 4*(k:ℝ)*u ≤ 1 := (mul_le_mul_of_nonneg_right (by linarith only [h0]) hu.le).trans h
    rw [pow_succ];push_cast
    linarith only [mul_le_mul_of_nonneg_right (ih (by omega)) (show 0 ≤ 1+2*u by positivity),mul_le_mul_of_nonneg_right h1 hu.le]

end SafeAux

open SafeAux in
-- P and Q need NOT be equal. r need not be prefix-consistent across paths!
-- Bound each error deterministically by Π(true conditional branch prob+u)
-- minus the true prefix mass, via telescoping. This upper envelope is
-- constant on k-prefixes, and its sum over distinct prefixes equals
-- (1+2u)^k−1 ≤ 8*(d+1)*u. Markov and union over k suffice. Repeated
-- prefix representation can alternatively average against ANY full law P,
-- paying each parent with weight P x/prefMass P x k.
lemma stable_paths {d : ℕ} (P Q : Cube d → ℝ) (hp : IsLaw P) (fp : FullSupport P)
    (hq : IsLaw Q) (fq : FullSupport Q) (u v : ℝ) (hu : 0 < u) (hv : 0 < v)
    (small : 4 * ((d:ℝ)+1) * u ≤ 1) :
    v * massOf P {x | ¬safePath P Q u v x} ≤ 16 * ((d:ℝ)+1)^2 * u := by
  let G := inflated Q u
  let D := fun x k => P x / prefMass P x k * (prefMass G x k - prefMass Q x k)
  have h0 (x) (k : ℕ) (hk : k ≤ d) : upper Q u x k ≤ prefMass G x k := by
    rw [show prefMass G x k=_ from inflated_pref fq u k hk x]
    exact le_mul_of_one_le_left ((ppos fq _ _).le.trans (upper_mono hq fq hu x k hk))
      (one_le_pow₀ (by linarith))
  have h1 (x) (k : ℕ) (hk : k ∈ range (d+1)) : 0 ≤ D x k := by
    have h := Nat.le_of_lt_succ (mem_range.mp hk)
    exact mul_nonneg (div_nonneg (hp.1 x) (ppos fp _ _).le) (sub_nonneg.mpr ((upper_mono hq fq hu x k h).trans (h0 _ _ h)))
  have h2 (k : ℕ) : ∑ x,D x k = (1+2*u)^d-1 := by
    simp only [D,mul_sub,sum_sub_distrib,transfer fp,G,inflated_total fq,hq.2]
  rw [massOf,mul_sum]
  calc
    _ ≤ ∑ x,∑ k∈range (d+1),D x k := by
      apply sum_le_sum;intro x _;split
      next hx =>
        change ¬safePath P Q u v x at hx
        unfold safePath at hx;push Not at hx
        obtain ⟨r,hr,k,hk,hbad⟩ := hx
        have he := hbad.le.trans ((product_error hq fq hu x r hr k hk).trans (sub_le_sub (h0 x k hk) le_rfl))
        refine le_trans ?_ (single_le_sum (h1 x) (mem_range.mpr (Nat.lt_succ_of_le hk)))
        have hp' := (ppos fp x k).ne'
        calc
          _ = P x / prefMass P x k * (v*prefMass P x k) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left he (div_nonneg (hp.1 _) (ppos fp _ _).le)
      next => rw [mul_zero];exact sum_nonneg (h1 x)
    _ ≤ _ := by
      rw [sum_comm];simp_rw [h2];rw [sum_const,card_range,nsmul_eq_mul];push_cast
      refine le_trans (mul_le_mul_of_nonneg_left (inflated_err hu small) (by positivity : 0 ≤ (d:ℝ)+1)) ?_
      linarith only [mul_nonneg (by positivity : (0:ℝ) ≤ ((d:ℝ)+1)) (by positivity : (0:ℝ) ≤ (12*(d:ℝ)+16)*u)]
end
end TwoPaths
end

section

namespace TwoPaths
open PrefixMixLearn.Proper Finset
noncomputable section
open scoped Classical
variable {d : ℕ}

def OnPath (R : Cube d → ℝ) (F : Fin 3 → Cube d → ℝ) (τ : ℝ) (x : Cube d) : Prop :=
  (∀ j, safePath R (F j) (τ^256) (τ^64) x) ∧
  ∀ j t, t<d → τ^8 * prefMass (F j) x t ≤ prefMass R x t

end
end TwoPaths
end

section
namespace TwoPaths
open PrefixMixLearn.Proper Finset
noncomputable section
open scoped Classical
variable {d : ℕ}

namespace NFilter
open SafeAux
variable {τ : ℝ}
lemma limit256 (ht : 0<τ) (tiny : τ ≤ 1/128) (sz : (d:ℝ)*τ ≤ 1) :
    4*((d:ℝ)+1)*τ^256 ≤ 1 := by
  have hpow : τ^256 ≤ τ^2 := pow_le_pow_of_le_one ht.le (by linarith) (by decide)
  apply (mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ 4*((d:ℝ)+1))).trans
  have h : ((d:ℝ)+1)*τ ≤ 2 := by linarith only [tiny,sz]
  linarith only [tiny,mul_le_mul_of_nonneg_right h ht.le]

lemma safe (ht : 0<τ) (tiny : τ ≤ 1/128) (sz : (d:ℝ)*τ ≤ 1)
    (R F : Cube d → ℝ) (hr : IsLaw R) (fr : FullSupport R) (hf : IsLaw F) (ff : FullSupport F) :
    massOf R {x | ¬safePath R F (τ^256) (τ^64) x} ≤ τ^4/2 := by
  have hb := stable_paths R F hr fr hf ff (τ^256) (τ^64) (by positivity) (by positivity) (limit256 ht tiny sz)
  apply le_of_mul_le_mul_left _ (show 0 < τ^64 by positivity)
  apply hb.trans
  have h0 : ((d:ℝ)+1)*τ ≤ 2 := by linarith only [tiny,sz]
  have h1 : (((d:ℝ)+1)*τ)^2 ≤ 4 := by exact (pow_le_pow_left₀ (by positivity) h0 2).trans (by norm_num)
  have h2 : τ^254 ≤ τ^69 := pow_le_pow_of_le_one ht.le (by linarith only [tiny]) (by decide)
  calc 16*((d:ℝ)+1)^2*τ^256 = 16*(((d:ℝ)+1)*τ)^2*τ^254 := by ring
       _ ≤ 16*4*τ^69 := by gcongr
       _ = τ^64*(τ^4*(64*τ)) := by ring
       _ ≤ τ^64*(τ^4/2) := by
         apply mul_le_mul_of_nonneg_left _ (by positivity)
         rw [div_eq_mul_one_div];apply mul_le_mul_of_nonneg_left _ (by positivity);linarith only [tiny]

lemma ratio (ht : 0<τ) (R F : Cube d → ℝ) (hr : IsLaw R) (fr : FullSupport R)
    (hf : IsLaw F) (ff : FullSupport F) (k : ℕ) :
    massOf R {x | ¬τ^8 * prefMass F x k ≤ prefMass R x k} ≤ τ^8 := by
  let a := fun x => R x / prefMass R x k * prefMass F x k
  have ha : (∑ x,a x) = 1 := (transfer fr F k).trans hf.2
  calc _ ≤ ∑ x,τ^8*a x := by
        apply sum_le_sum;intro x _;split
        next hx =>
          have h : prefMass R x k ≤ τ^8 * prefMass F x k := (lt_of_not_ge hx).le
          have hp := ppos fr x k
          calc R x = R x/prefMass R x k * prefMass R x k := (div_mul_cancel₀ _ hp.ne').symm
               _ ≤ R x/prefMass R x k * (τ^8*prefMass F x k) := mul_le_mul_of_nonneg_left h (div_nonneg (hr.1 x) hp.le)
               _ = _ := mul_left_comm ..
        next => exact mul_nonneg (by positivity) (mul_nonneg (div_nonneg (hr.1 _) (ppos fr _ _).le) (ppos ff _ _).le)
       _ = _ := by rw [←mul_sum,ha,mul_one]

lemma union_bound {ι : Type} (R : Cube d → ℝ) (hr : IsLaw R) (S : Finset ι) (E : ι → Set (Cube d))
    (G : Set (Cube d)) (h : ∀ x ∈ G,∃ i ∈ S,x ∈ E i) :
    massOf R G ≤ ∑ i ∈ S,massOf R (E i) := by
  unfold massOf;rw [sum_comm];apply sum_le_sum;intro x _
  have hh : ∀ i ∈ S,0 ≤ if x ∈ E i then R x else 0 := by intro i _;split;exact hr.1 x;exact le_rfl
  split
  next hx =>
    obtain ⟨i,hi,hx'⟩ := h x hx
    simpa only [if_pos hx'] using single_le_sum hh hi
  next => exact sum_nonneg hh

lemma failure (ht : 0<τ) (tiny : τ ≤ 1/128) (size : (d:ℝ)*τ ≤ 1)
    (R : Cube d → ℝ) (hr : IsLaw R) (fr : FullSupport R)
    (F : Fin 3 → Cube d → ℝ) (hf : ∀ j, IsLaw (F j)) (ff : ∀ j, FullSupport (F j)) :
    massOf R {x | ¬OnPath R F τ x} ≤ τ^2 := by
  let A := fun j : Fin 3 => {x | ¬safePath R (F j) (τ^256) (τ^64) x}
  let B := fun (j : Fin 3) (t : ℕ) => {x | ¬τ^8 * prefMass (F j) x t ≤ prefMass R x t}
  let C := fun j : Fin 3 => {x | ∃ t < d,x ∈ B j t}
  have ha (j : Fin 3) : massOf R (A j) ≤ τ^4/2 := safe ht tiny size R _ hr fr (hf j) (ff j)
  have hb (j : Fin 3) : massOf R (C j) ≤ d * τ^8 := by
    apply (union_bound R hr (range d) (B j) _ (by rintro x ⟨t,ht',hx⟩;exact ⟨t,mem_range.mpr ht',hx⟩)).trans
    simpa [B] using (sum_le_sum (s:=range d) (fun t _ => ratio ht R (F j) hr fr (hf j) (ff j) t))
  have hj (j : Fin 3) : massOf R (A j ∪ C j) ≤ τ^4/2+d*τ^8 := by
    apply le_trans _ (add_le_add (ha j) (hb j))
    unfold massOf;rw [←sum_add_distrib];apply sum_le_sum;intro x _
    simp only [Set.mem_union];by_cases h : x ∈ A j <;> by_cases h' : x ∈ C j <;> simp [h,h',hr.1 x]
  have hh : ∀ x ∈ {x | ¬OnPath R F τ x},∃ i ∈ (univ : Finset (Fin 3)), x ∈ A i ∪ C i := by
    intro x hn;by_contra! he;apply hn;constructor
    · intro j;exact not_not.mp (fun h => he j (mem_univ _) (Or.inl h))
    · intro j t ht';by_contra hh;exact he j (mem_univ _) (Or.inr ⟨t,ht',hh⟩)
  apply (union_bound _ hr _ _ _ hh).trans
  apply (sum_le_sum (s:=univ) (fun i _ => hj i)).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];norm_num
  have h1 : τ^4 ≤ τ^3 := pow_le_pow_of_le_one ht.le (by linarith only [tiny]) (by decide)
  have h2 : τ^7 ≤ τ^3 := pow_le_pow_of_le_one ht.le (by linarith only [tiny]) (by decide)
  have h3 : d*τ^8 ≤ τ^7 := by rw [show (d:ℝ)*τ^8=(d*τ)*τ^7 by ring];exact mul_le_of_le_one_left (by positivity) size
  linarith only [h1,h2,h3,mul_le_mul_of_nonneg_right tiny (sq_nonneg τ),sq_nonneg τ]
end NFilter

-- Given good events under the synthetic law (with only a slightly
-- perturbed marginal), filter them down
-- to events where all teacher prefix estimates are well behaved. For the
-- second clause use change of measure on the bad prefix cylinders or
-- Markov with E_R [F(x[:t])/R(x[:t])] = 1. Combine with `stable_paths`.
lemma filter_teacher {τ : ℝ} (ht : 0<τ) (tiny : τ ≤ 1/128) (size : (d:ℝ)*τ ≤ 1)
    (R Q : Cube d → ℝ) (hr : IsLaw R) (fr : FullSupport R) (hq : IsLaw Q)
    (F : Fin 3 → Cube d → ℝ) (hf : ∀ j, IsLaw (F j)) (ff : ∀ j, FullSupport (F j))
    (G : Set (Cube d)) :
    massOf R G - tv Q R - τ^2 ≤ massOf Q {x | x ∈ G ∧ OnPath R F τ x} := by
  let S := {x | OnPath R F τ x}
  have hbad : massOf R Sᶜ ≤ τ^2 := NFilter.failure ht tiny size R hr fr F hf ff
  have hsum := PMLaux.massOf_compl R S
  have hcap := PMLaux.massOf_inter R hr.1 G S
  apply le_trans _ (PMLaux.massOf_tv Q R (hq.2.trans hr.2.symm) (G ∩ S))
  linarith only [hsum,hbad,hcap]

-- Also deduce the safe validation bound for a single law.
lemma safe_self {τ : ℝ} (ht : 0<τ) (tiny : τ ≤ 1/128) (size : (d:ℝ)*τ ≤ 1)
    (P : Cube d → ℝ) (hp : IsLaw P) (fp : FullSupport P) :
    massOf P {x | ¬safePath P P (τ^256) (τ^64) x} ≤ τ^4/2 := by
  exact NFilter.safe ht tiny size P P hp fp hp fp
end
end TwoPaths
end

section
open PrefixMixLearn.Proper Finset
namespace TwoPaths
noncomputable section
open scoped Classical

namespace P01Hoeff

-- The elementary exponential estimate and MGF argument adapt the B4 proof by
-- wurtle, Prove2Me submission a7a7f210-a28c-4ab4-b074-4920306503af.
private lemma exp_upper {u t : ℝ} (hx : -t ≤ u) (hy : u ≤ t) (ht : t ≤ 1/2) :
    Real.exp u ≤ u+(1+2*t^2) := by
  apply le_of_mul_le_mul_right _ (show 0 < 1-u by linarith only [hy,ht])
  have h : Real.exp u*(1-u) ≤ 1 := by
    calc
      _ ≤ Real.exp u*Real.exp (-u) := mul_le_mul_of_nonneg_left
        (by linarith only [Real.add_one_le_exp (-u)]) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linarith only [h, mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ t+u by linarith only [hx]),
    mul_le_mul_of_nonneg_right (hy.trans ht) (sq_nonneg t)]

variable {Ω : Type} [Fintype Ω]

private lemma upper_side (P : Ω → ℝ) (hp : IsLaw P) (f : Ω → ℝ)
    (hf : ∀ x, -1 ≤ f x ∧ f x ≤ 1) (hmean : ∑ x, P x * f x = 0)
    (n : ℕ) (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1) :
    iidProb P n (fun z => (n:ℝ)*a < ∑ j, f (z j)) ≤ Real.exp (-(n:ℝ) * a^2 / 16) := by
  let t := a/4
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ 1/2 := by unfold t; linarith only [ha']
  let m (x : Ω) := P x * Real.exp (t * f x)
  have hmg : (∑ x, m x) ≤ Real.exp (2*t^2) := by
    calc
      _ ≤ ∑ x, (t*(P x*f x)+P x*(1+2*t^2)) := by
        apply sum_le_sum; intro x _
        have h := exp_upper (u:=t*f x) (t:=t)
          (by linarith only [mul_le_mul_of_nonneg_left (hf x).1 ht])
          (by linarith only [mul_le_mul_of_nonneg_left (hf x).2 ht]) ht'
        exact (mul_le_mul_of_nonneg_left h (hp.1 x)).trans_eq (by ring)
      _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, ← sum_mul, hmean, hp.2]
        linarith only [Real.add_one_le_exp (2*t^2)]
  have hm (x : Ω) : 0 ≤ m x := mul_nonneg (hp.1 x) (Real.exp_pos _).le
  let b := Real.exp (-(n:ℝ)*a*t)
  have hb : 0 ≤ b := (Real.exp_pos _).le
  have hstep (z : Fin n → Ω) :
      (if (n:ℝ)*a < ∑ j, f (z j) then ∏ j, P (z j) else 0) ≤ b * ∏ j, m (z j) := by
    split
    · next h =>
      have hu : 1 ≤ b * ∏ j, Real.exp (t * f (z j)) := by
        unfold b; rw [← Real.exp_sum, ← Real.exp_add, Real.one_le_exp_iff, ← mul_sum]
        linarith only [mul_le_mul_of_nonneg_left h.le ht]
      unfold m; rw [prod_mul_distrib, mul_left_comm b]
      exact le_mul_of_one_le_right (prod_nonneg fun _ _ => hp.1 _) hu
    · exact mul_nonneg hb (prod_nonneg fun _ _ => hm _)
  unfold iidProb
  apply (sum_le_sum (s:=univ) (fun z _ => hstep z)).trans
  rw [← mul_sum, ← Fintype.prod_sum (fun _ : Fin n => m), prod_const, card_univ, Fintype.card_fin]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun x _ => hm x) hmg n) hb).trans
  unfold b t;rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sq_nonneg a)]

private lemma clipped {p q : ℝ} (hq : 0 ≤ q) : 0 ≤ gain p q ∧ gain p q ≤ 1 := by
  unfold gain; split
  · next h => exact ⟨le_min zero_le_one (div_nonneg hq h.le), min_le_left _ _⟩
  · exact ⟨le_rfl,zero_le_one⟩

private lemma overlap {p : ℝ} (hp : 0<p) (q : ℝ) : p*gain p q = min p q := by
  rw [gain, if_pos hp, mul_min_of_nonneg _ _ hp.le, mul_one, mul_div_cancel₀ _ hp.ne']

private lemma typical_value {P M : Ω → ℝ} (hp : IsLaw P) (hs : FullSupport P) (hm : IsLaw M) :
    (∑ x, P x*gain (P x) (M x)) = 1-tv P M := by
  have he (x) : |P x-M x| = P x+M x-2*(P x*gain (P x) (M x)) := by
    rw [overlap (hs x)]
    rcases le_total (P x) (M x) with h|h
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)];ring
    · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)];ring
  unfold tv; simp only [he,sum_sub_distrib,sum_add_distrib,← mul_sum,hp.2,hm.2];ring

private lemma compare_gain {p q l a : ℝ} (hp : 0<p) (hq : 0≤q) (ha : a ≤ 1/4)
    (hl : |l-p| ≤ a*p) : |gain l q-gain p q| ≤ 2*a := by
  have hh : 0<l := by
    linarith only [(abs_le.mp hl).1, mul_le_mul_of_nonneg_right ha hp.le, hp]
  have h1 : |min l q-min p q| ≤ |l-p| := by
    rcases le_total l q with h|h <;> rcases le_total p q with k|k
    · rw [min_eq_left h,min_eq_left k]
    · rw [min_eq_left h,min_eq_right k,abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonpos (sub_nonpos.mpr (h.trans k))];linarith only [k]
    · rw [min_eq_right h,min_eq_left k,abs_of_nonneg (sub_nonneg.mpr k),abs_of_nonneg (sub_nonneg.mpr (k.trans h))];linarith only [h]
    · rw [min_eq_right h,min_eq_right k,sub_self,abs_zero];exact abs_nonneg _
  have h2 : |(p-l)*gain l q| ≤ a*p := by
    rw [abs_mul,abs_sub_comm p l,abs_of_nonneg (clipped hq).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (clipped hq).2).trans hl
  apply le_of_mul_le_mul_left _ hp
  rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp,
    show p*(gain l q-gain p q)=(p-l)*gain l q+(min l q-min p q) by
      rw [← overlap hh,← overlap hp];ring]
  exact (abs_add_le _ _).trans ((add_le_add h2 (h1.trans hl)).trans_eq (by ring))

end P01Hoeff
open P01Hoeff

lemma hoeff {Ω : Type} [Fintype Ω] (P : Ω → ℝ) (hp : IsLaw P)
    (f : Ω → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (n : ℕ) (hn : 1 ≤ n) (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1) :
    iidProb P n (fun z => a < |frequency f z - ∑ x, P x * f x|) ≤
      2 * Real.exp (-(n : ℝ) * a^2 / 16) := by
  let c := ∑ x,P x*f x
  have hc : 0≤c := sum_nonneg fun x _ => mul_nonneg (hp.1 x) (hf x).1
  have hc' : c≤1 := (sum_le_sum (s:=univ) (fun x _ => mul_le_of_le_one_right (hp.1 x) (hf x).2)).trans_eq hp.2
  let g (x) := f x-c
  have hg (x) : -1 ≤ g x ∧ g x ≤ 1 := by
    unfold g;constructor <;>linarith only [hc,hc',(hf x).1,(hf x).2]
  have h0 : ∑ x,P x*g x = 0 := by
    simp only [g,mul_sub,sum_sub_distrib,← sum_mul,hp.2,one_mul];exact sub_self _
  have hm := upper_side P hp g hg h0 n a ha ha'
  have hm' := upper_side P hp (fun x => -g x) (fun x => by constructor <;>linarith only [(hg x).1,(hg x).2])
    (by simp only [mul_neg,sum_neg_distrib,h0,neg_zero]) n a ha ha'
  rw [two_mul]; apply le_trans _ (add_le_add hm hm')
  unfold iidProb;rw [← sum_add_distrib];apply sum_le_sum;intro z _
  have hw : 0 ≤ ∏ j,P (z j) := prod_nonneg fun _ _ => hp.1 _
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have he : (∑ j,g (z j))=(frequency f z-c)*n := by
    simp only [g,frequency,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [sub_mul,div_mul_cancel₀ _ hn'.ne',mul_comm c]
  dsimp only
  split_ifs with h h₁ h₂ <;> try linarith only [hw]
  exfalso
  change a < |frequency f z-c| at h
  have hn1 : ¬(n:ℝ)*a < ∑ j, g (z j) := by assumption
  have hn2 : ¬(n:ℝ)*a < ∑ j, -g (z j) := by assumption
  rw [sum_neg_distrib,he] at hn2;rw [he] at hn1
  rcases lt_abs.mp h with h|h
  · exact hn1 (by rw [mul_comm (n:ℝ)];exact mul_lt_mul_of_pos_right h hn')
  · exact hn2 (by rw [mul_comm (n:ℝ),← neg_mul];exact mul_lt_mul_of_pos_right h hn')

lemma choose_gain {Ω I : Type} [Fintype Ω] {n : ℕ} (hn : 1 ≤ n)
    (P : Ω → ℝ) (hp : IsLaw P) (hs : FullSupport P) (M : I → Ω → ℝ) (hm : ∀ i, IsLaw (M i))
    (y : Fin n → Ω) (l : Fin n → ℝ) (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1/4)
    (accurate : ((univ.filter (fun k => a * P (y k) < |l k - P (y k)|)).card : ℝ) ≤ a * n)
    (typical : ∀ i, |frequency (fun x => gain (P x) (M i x)) y - ∑ x, P x * gain (P x) (M i x)| ≤ a)
    (v : I → Fin n → ℝ) (hv : ∀ i k, |v i k - gain (l k) (M i (y k))| ≤ a)
    (i : I) (best : ∀ j, ∑ k, v j k ≤ ∑ k, v i k) :
    ∀ j, tv P (M i) ≤ tv P (M j) + 16*a := by
  let bad (k : Fin n) := a*P (y k) < |l k-P (y k)|
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have h (j : I) : |(∑ k,v j k)/(n:ℝ)-(1-tv P (M j))| ≤ 5*a := by
    let g (k : Fin n) := gain (P (y k)) (M j (y k))
    have h1 (k : Fin n) : |v j k-g k| ≤ 3*a+(if bad k then 1 else 0) := by
      have hq := (hm j).1 (y k)
      apply (abs_sub_le _ (gain (l k) (M j (y k))) _).trans
      by_cases hk : bad k
      · rw [if_pos hk];have h0 : 0 ≤ g k ∧ g k ≤ 1 := clipped hq
        have h2 : 0 ≤ gain (l k) (M j (y k)) ∧ gain (l k) (M j (y k)) ≤ 1 := clipped hq
        have h3 : |gain (l k) (M j (y k))-g k| ≤ 1 := abs_le.mpr ⟨by linarith only [h0.2,h2.1],by linarith only [h2.2,h0.1]⟩
        linarith only [hv j k,h3,ha]
      · rw [if_neg hk,add_zero]
        have h2 : |gain (l k) (M j (y k))-g k| ≤ 2*a := compare_gain (hs _) hq ha' (le_of_not_gt hk)
        linarith only [hv j k,h2]
    have h2 : |(∑ k,v j k)/(n:ℝ)-(∑ k,g k)/(n:ℝ)| ≤ 4*a := by
      rw [← sub_div,abs_div,abs_of_pos hn',div_le_iff₀ hn',← sum_sub_distrib]
      apply (abs_sum_le_sum_abs _ _).trans
      apply (sum_le_sum (s:=univ) (fun k _ => h1 k)).trans
      rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_boole]
      unfold bad; linarith only [accurate]
    have h3 := typical j
    rw [typical_value hp hs (hm j)] at h3
    exact (abs_sub_le _ _ _).trans ((add_le_add h2 h3).trans_eq (by ring))
  intro j
  have h4 := div_le_div_of_nonneg_right (best j) hn'.le
  linarith only [(abs_le.mp (h i)).2,(abs_le.mp (h j)).1,h4,ha]
end
end TwoPaths
end

section
open PrefixMixLearn.Proper Finset
set_option maxHeartbeats 800000
namespace TwoPaths
noncomputable section
open scoped Classical
def reflects {T M : ℕ} (P : Cube T → ℝ) (Z : Data T M) (f : Cube T → ℝ) (u : ℝ) : Prop :=
  |frequency f Z.1 - ∑ x, P x * f x| ≤ u

-- The exponential-moment estimate follows the earlier wurtle B4 proof.
namespace P01Val
variable {T M B : ℕ} {τ : ℝ}

private lemma fullPrefix (P : Cube T → ℝ) (x : Cube T) : prefMass P x T = P x := by
  unfold prefMass;rw [sum_eq_single x]
  · exact if_pos (fun _ _ => rfl)
  · intro y _ hy;exact if_neg (fun h => hy (funext (fun i => h i i.isLt)))
  · simp

private lemma power_cut (ht : 0 < τ) (small : τ ≤ 1/128) :
    τ^4 ≤ 1/4 ∧ τ^64 ≤ τ^4 ∧ τ^256 ≤ τ^4/2 := by
  have hu : τ ≤ 1 := by linarith only [small]
  have hp : τ^4 ≤ τ^1 := pow_le_pow_of_le_one ht.le hu (by decide)
  rw [pow_one] at hp
  refine ⟨by linarith only [hp,small],pow_le_pow_of_le_one ht.le hu (by decide),?_⟩
  calc
    _ ≤ τ^5 := pow_le_pow_of_le_one ht.le hu (by decide)
    _ = τ^4 * τ := pow_succ _ 4
    _ ≤ _ := by rw [div_eq_mul_one_div];exact mul_le_mul_of_nonneg_left (by linarith only [small]) (by positivity)

private lemma reliable (ht : 0 < τ) (small : τ ≤ 1/128) (hm : 1 ≤ M)
    (P : Cube T → ℝ) (hp : IsLaw P) (Z : Data T M)
    (means : ∀ v : Fin M, ∀ i, 0 ≤ ones Z v i ∧ ones Z v i ≤ 1 ∧
      |ones Z v i-condOne P (Z.1 v) i| ≤ τ^256)
    (safe : massOf P {x | ¬safePath P P (τ^256) (τ^64) x} ≤ τ^4/2)
    (typ : reflects P Z (fun x => if ¬safePath P P (τ^256) (τ^64) x then 1 else 0) (τ^256)) :
    ((univ.filter (fun k => τ^4 * P (Z.1 k) < |known Z k - P (Z.1 k)|)).card : ℝ) ≤ τ^4*M := by
  let Bad := fun x => ¬safePath P P (τ^256) (τ^64) x
  let f (x : Cube T) := if Bad x then (1:ℝ) else 0
  have hf : (∑ x,P x*f x) = massOf P {x | Bad x} := by
    unfold massOf;apply sum_congr rfl;intro x _;by_cases h : Bad x <;>simp [f,h]
  have hb : frequency f Z.1 ≤ τ^4 := by
    have htyp : |frequency f Z.1 - ∑ x,P x*f x| ≤ τ^256 := typ
    have hlow : (∑ x,P x*f x) ≤ τ^4/2 := hf.trans_le safe
    linarith only [(abs_le.mp htyp).2,hlow,(power_cut ht small).2.2]
  have hs : (univ.filter (fun k => τ^4 * P (Z.1 k) < |known Z k - P (Z.1 k)|)) ⊆
      univ.filter (fun k => Bad (Z.1 k)) := by
    intro k hk;apply mem_filter.mpr;refine ⟨mem_univ _,?_⟩
    intro h;have hx := h (ones Z k) (means k) T le_rfl
    rw [fullPrefix] at hx
    exact (mem_filter.mp hk).2.not_ge (hx.trans (mul_le_mul_of_nonneg_right (power_cut ht small).2.1 (hp.1 _)))
  apply (Nat.cast_le.mpr (card_le_card hs)).trans
  unfold frequency f at hb
  rw [sum_boole] at hb
  exact (div_le_iff₀ (show (0:ℝ)<M by exact_mod_cast hm)).mp hb

private lemma round_score (h : mesh B ≤ τ^4) (p q : ℝ) (hq : 0≤q) :
    |(⌊gain p q * 2^B⌋₊ : ℝ) / 2^B - gain p q| ≤ τ^4 := by
  have hg : 0 ≤ gain p q := by unfold gain;split;exact le_min zero_le_one (by positivity);exact le_rfl
  have hb : 0 < (2:ℝ)^B := by positivity
  have hl := Nat.floor_le (mul_nonneg hg hb.le)
  have hu := Nat.lt_floor_add_one (gain p q*2^B)
  apply le_trans _ h
  rw [mesh,abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ hb).mpr hl)),neg_sub,sub_le_iff_le_add,
    ← add_div,le_div_iff₀ hb];linarith only [hu]
end P01Val
open P01Val

lemma selection {T M B : ℕ} {α τ : ℝ} (ht : 0 < τ) (small : τ ≤ 1/128)
    (mesh_ok : mesh B ≤ τ^4) (hm : 1 ≤ M)
    (P : Cube T → ℝ) (hp : IsLaw P) (hf : FullSupport P) (Z : Data T M)
    (laws : ∀ c : Trial T M, IsLaw (mixOfCode (candidate B α Z c)))
    (means : ∀ v : Fin M, ∀ i, 0 ≤ ones Z v i ∧ ones Z v i ≤ 1 ∧
      |ones Z v i-condOne P (Z.1 v) i| ≤ τ^256)
    (safe : massOf P {x | ¬safePath P P (τ^256) (τ^64) x} ≤ τ^4/2)
    (typ : reflects P Z (fun x => if ¬safePath P P (τ^256) (τ^64) x then 1 else 0) (τ^256))
    (fit : ∀ c : Trial T M, reflects P Z (payout P (candidate B α Z c)) (τ^256))
    (c : Trial T M) (ok : Allowed c) (best : ∀ d, Allowed d → score B α Z d ≤ score B α Z c) :
    ∀ d, Allowed d → tv P (mixOfCode (candidate B α Z c)) ≤
      tv P (mixOfCode (candidate B α Z d)) + 16 * τ^4 := by
  let I := {d : Trial T M // Allowed d}
  let Q : I → Cube T → ℝ := fun j => mixOfCode (candidate B α Z j.val)
  let v : I → Fin M → ℝ := fun j k => (reward B Z (candidate B α Z j.val) k:ℝ)/2^B
  have hv (j : I) (k) : |v j k - gain (known Z k) (Q j (Z.1 k))| ≤ τ^4 :=
    round_score mesh_ok _ _ ((laws j.val).1 _)
  have hw (j : I) : ∑ k,v j k=(score B α Z j.val : ℝ)/2^B := by
    unfold v score;rw [← sum_div,Nat.cast_sum]
  let i : I := ⟨c,ok⟩
  have hi (j : I) : ∑ k,v j k ≤ ∑ k,v i k := by
    rw [hw,hw];exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (best j.val j.property)) (by positivity)
  have ht' (j : I) : |frequency (fun x => gain (P x) (Q j x)) Z.1 - ∑ x, P x * gain (P x) (Q j x)| ≤ τ^4 :=
    le_trans (fit j.val) (by linarith only [(power_cut ht small).2.2,show 0≤τ^4 by positivity])
  intro d hd
  exact choose_gain hm P hp hf Q (fun j => laws j.val) Z.1 (known Z) (τ^4) (by positivity)
    (power_cut ht small).1 (reliable ht small hm P hp Z means safe typ) ht' v hv i hi ⟨d,hd⟩
end
end TwoPaths
end

section
open PrefixMixLearn.Proper Finset
set_option maxHeartbeats 800000
namespace TwoPaths
noncomputable section
open scoped Classical
variable {T : ℕ}
namespace StatK
abbrev Digit (B : ℕ) := Fin (2^B+1)
abbrev Params (T B : ℕ) := Fin T → Digit B
abbrev Index (T B : ℕ) := Option (Fin T) × Option (Fin T) × Option (Digit B) × Params T B × Params T B
variable {B Z : ℕ}
def weights (u : Params T B) : Fin T → ℕ := fun i => (u i).val
def tests (B : ℕ) (P : Cube T → ℝ) (τ : ℝ) : Index T B → Cube T → ℝ
  | (_,_,some j,u,v) => payout P ⟨B,weights u,weights v,j.val⟩
  | (none,none,none,_,_) => fun x => if ¬safePath P P (τ^256) (τ^64) x then 1 else 0
  | (some i,none,none,_,_) => heads i
  | (none,some k,none,u,v) => probe B k (weights u) (weights v)
  | (some i,some k,none,u,v) => fun x => heads i x * probe B k (weights u) (weights v) x
lemma unit_digit (j : Digit B) : 0 ≤ (j.val:ℝ)/2^B ∧ (j.val:ℝ)/2^B ≤ 1 := by
  refine ⟨by positivity,(div_le_one (by positivity)).mpr ?_⟩
  exact_mod_cast (Nat.le_of_lt_succ j.isLt)
lemma nonneg (u : Params T B) (x : Cube T) : 0 ≤ prodLaw (dyadicVec B (weights u)) x := by
  apply Finset.prod_nonneg;intro i _;split
  · exact (unit_digit (u i)).1
  · exact sub_nonneg.mpr (unit_digit (u i)).2
lemma range_tests (P : Cube T → ℝ) (τ : ℝ) (c : Index T B) (x : Cube T) :
    0 ≤ tests B P τ c x ∧ tests B P τ c x ≤ 1 := by
  rcases c with ⟨i,k,(_|j),u,v⟩
  · cases i <;> cases k <;> simp only [tests,heads,probe] <;> split_ifs <;> norm_num
  · have h : 0 ≤ mixOfCode (⟨B,weights u,weights v,j.val⟩ : MixCode T) x :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr (unit_digit j).2) (nonneg u x))
        (mul_nonneg (unit_digit j).1 (nonneg v x))
    simp only [tests,payout,gain];split
    next hp => exact ⟨le_min zero_le_one (div_nonneg h hp.le),min_le_left _ _⟩
    · exact ⟨le_rfl,zero_le_one⟩
lemma count (ht : T ≤ Z) (hb : B ≤ 128*Z) (hz : 2^128 ≤ Z) :
    Fintype.card (Index T B) ≤ 2^(Z^4) := by
  have ht' : T+1 ≤ 2^T := Nat.lt_two_pow_self
  have hB : (2:ℕ)^B+1+1 ≤ 2^(B+2) := by
    rw [pow_add];have := one_le_pow₀ (by decide : (1:ℕ) ≤ 2) (n:=B);omega
  have hd : (2:ℕ)^B+1 ≤ 2^(B+2) := by omega
  have hZ : 1000 ≤ Z := le_trans (by decide : 1000 ≤ 2^128) hz
  simp only [Index,Params,Digit,Fintype.card_prod,Fintype.card_option,Fintype.card_fun,Fintype.card_fin]
  refine le_trans (Nat.mul_le_mul ht' (Nat.mul_le_mul ht' (Nat.mul_le_mul hB
    (Nat.mul_le_mul (Nat.pow_le_pow_left hd T) (Nat.pow_le_pow_left hd T))))) ?_
  rw [← pow_mul,← pow_add,← pow_add,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  have h1 := Nat.mul_le_mul (by omega : B+2 ≤ 130*Z) ht
  have h2 : Z ≤ Z^2 := Nat.le_pow (by decide : 0 < 2)
  have h3 : 1000*Z^2 ≤ Z^4 := by
    rw [show Z^4=Z^2*Z^2 by ring];exact Nat.mul_le_mul_right _ (hZ.trans h2)
  linarith only [h1,h2,h3,hZ,ht,hb]
end StatK

lemma regular_family {B Z : ℕ} (ht : T ≤ Z) (hb : B ≤ 128*Z) (hz : 2^128 ≤ Z)
    (P : Cube T → ℝ) (hp : IsLaw P) (hf : FullSupport P) (τ : ℝ) :
    ∃ F : Finset (Cube T → ℝ), Observes B τ P F ∧ (∀ f ∈ F, ∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      F.card ≤ 2^(Z^4) := by
  let z : StatK.Params T B := fun _ => ⟨0,Nat.succ_pos _⟩
  let F := Finset.univ.image (StatK.tests B P τ)
  refine ⟨F,⟨?_,?_,?_,?_⟩,?_,?_⟩
  · intro i;exact Finset.mem_image.mpr ⟨(some i,none,none,z,z),mem_univ _,rfl⟩
  · intro k p q h₀ h₁
    let u : StatK.Params T B := fun i => ⟨p i,Nat.lt_succ_of_le (h₀ i)⟩
    let v : StatK.Params T B := fun i => ⟨q i,Nat.lt_succ_of_le (h₁ i)⟩
    exact ⟨Finset.mem_image.mpr ⟨(none,some k,none,u,v),mem_univ _,rfl⟩,
      fun i => Finset.mem_image.mpr ⟨(some i,some k,none,u,v),mem_univ _,rfl⟩⟩
  · rintro ⟨b,p,q,j⟩ he h₀ h₁ hj
    change b=B at he;subst b
    let u : StatK.Params T B := fun i => ⟨p i,Nat.lt_succ_of_le (h₀ i)⟩
    let v : StatK.Params T B := fun i => ⟨q i,Nat.lt_succ_of_le (h₁ i)⟩
    exact Finset.mem_image.mpr ⟨(none,none,some ⟨j,Nat.lt_succ_of_le hj⟩,u,v),mem_univ _,rfl⟩
  · exact Finset.mem_image.mpr ⟨(none,none,none,z,z),mem_univ _,rfl⟩
  · intro f hf x;obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf;exact StatK.range_tests P τ i x
  · exact Finset.card_image_le.trans (Finset.card_univ.trans_le (StatK.count ht hb hz))
end
end TwoPaths
end

section
open PrefixMixLearn.Proper Finset
set_option maxHeartbeats 800000
namespace TwoPaths
noncomputable section
open scoped Classical
open PMLaux
namespace MLow
variable {T B : ℕ} {α η w S τ : ℝ} {ν μ : Fin T → ℝ}

lemma unitTV {P Q : Cube T → ℝ} (hp : IsLaw P) (hq : IsLaw Q) : tv P Q ≤ 1 := by
  have h : ∑ x, |P x - Q x| ≤ ∑ x, (P x + Q x) := by
    refine sum_le_sum fun x _ => abs_le.mpr ?_
    constructor <;> linarith only [hp.1 x,hq.1 x]
  rw [sum_add_distrib,hp.2,hq.2] at h;unfold tv;linarith only [h]

lemma drop {u : ℝ} (hu : 0≤u) (hν : IsLaw (prodLaw ν)) (hμ : IsLaw (prodLaw μ)) :
    tv (mixLaw u ν μ) (prodLaw ν) ≤ u := by
  have he (x) : |mixLaw u ν μ x - prodLaw ν x| = u * |prodLaw μ x - prodLaw ν x| := by
    rw [mixLaw,show (1-u)*prodLaw ν x + u*prodLaw μ x - prodLaw ν x = u*(prodLaw μ x - prodLaw ν x) by ring,
      abs_mul,abs_of_nonneg hu]
  have h : tv (mixLaw u ν μ) (prodLaw ν) = u * tv (prodLaw μ) (prodLaw ν) := by
    unfold tv;simp_rw [he];rw [←mul_sum,mul_left_comm]
  rw [h];exact mul_le_of_le_one_right hu (unitTV hμ hν)

lemma mean_bound (hα : 0<α) (ha : α<1/2) (hw : 0≤w) (hw' : w≤1)
    (hν : InBox α ν) (hμ : InBox α μ) (sep : S = min 1 (l2 (fun i => μ i-ν i))) :
    ∃ m : Fin T → ℝ, InBox α m ∧ α * tv (mixLaw w ν μ) (prodLaw m) ≤ 2*w*(1-w)*S^2 := by
  have h1 : α≤1 := by linarith only [ha]
  have hn := sub_nonneg.mpr hw'
  by_cases hs : S=1
  · rw [hs,one_pow,mul_one]
    by_cases h : w≤1/2
    · refine ⟨ν,hν,?_⟩
      have hd := drop hw (law_p hα hν) (law_p hα hμ)
      exact (mul_le_of_le_one_left (tv_nonneg _ _) h1).trans (hd.trans (by nlinarith only [hw,h]))
    · refine ⟨μ,hμ,?_⟩
      have hd := drop hn (law_p hα hμ) (law_p hα hν)
      rw [show mixLaw (1-w) μ ν = mixLaw w ν μ by funext i;unfold mixLaw;ring] at hd
      exact (mul_le_of_le_one_left (tv_nonneg _ _) h1).trans (hd.trans (by nlinarith only [hw',h]))
  have hval : S=l2 (fun i => μ i-ν i) := sep.trans ((min_choice _ _).resolve_left (fun h => hs (sep.trans h)))
  let m := fun i => (1-w)*ν i+w*μ i
  refine ⟨m,fun i => ?_,?_⟩
  · unfold m
    exact ⟨by linarith only [mul_le_mul_of_nonneg_left (hν i).1 hn,mul_le_mul_of_nonneg_left (hμ i).1 hw],
      by linarith only [mul_le_mul_of_nonneg_left (hν i).2 hn,mul_le_mul_of_nonneg_left (hμ i).2 hw]⟩
  obtain ⟨ha1,ha2⟩ := lemma_a_2 α hα ha T w ν μ hw hw' hν hμ
  have hd : α ≤ 2 * Real.sqrt 2 * uOf α := by
    have he : 1≤Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
    have ht : 1 ≤ 2*Real.sqrt 2*(1-α) := by
      have hx := mul_le_mul_of_nonneg_left (show 1/2≤1-α by linarith only [ha]) (show 0≤2*Real.sqrt 2 by positivity)
      linarith only [hx,he]
    unfold uOf;linarith only [mul_le_mul_of_nonneg_left ht hα.le]
  have hdiv : α * (w*(1-w) / (2*Real.sqrt 2*uOf α)) ≤ w*(1-w) := by
    rw [← mul_div_assoc,div_le_iff₀ (hα.trans_le hd),mul_comm α]
    exact mul_le_mul_of_nonneg_left hd (mul_nonneg hw hn)
  apply (mul_le_mul_of_nonneg_left (ha1.trans ha2) hα.le).trans
  rw [←hval,←mul_assoc];apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact hdiv.trans (by nlinarith only [mul_nonneg hw hn])

lemma approx (hα : 0<α) (ha : α<1/2) (hw : 0≤w) (hw' : w≤1) (hη : 0<η)
    (hν : InBox α ν) (hμ : InBox α μ) (sep : S = min 1 (l2 (fun i => μ i-ν i)))
    {P : Cube T → ℝ} (close : tv P (mixLaw w ν μ) ≤ η) (low : α^2*w*(1-w)*S^2 ≤ 2^90*η) :
    ∃ m : Fin T → ℝ, InBox α m ∧ α^3 * tv P (prodLaw m) ≤ 2^92 * η := by
  obtain ⟨m,hm,he⟩ := mean_bound hα ha hw hw' hν hμ sep
  have h1 : α≤1 := by linarith only [ha]
  have hh := mul_le_mul_of_nonneg_left he (sq_nonneg α)
  have ht := (tv_tri P (mixLaw w ν μ) (prodLaw m)).trans (add_le_add_left close _)
  refine ⟨m,hm,?_⟩
  linarith only [mul_le_mul_of_nonneg_left ht (pow_nonneg hα.le 3),hh,low,
    mul_le_of_le_one_left hη.le (pow_le_one₀ hα.le h1 (n:=3)),hη]

lemma smallTV {d : ℝ} (hα : 0<α) (ha : α<1/2) (small : 2^112*η≤α^6)
    (hd : α^3*d≤2^92*η) : d ≤ 1/32 := by
  have h1 : α≤1 := by linarith only [ha]
  have h3 : α^6 ≤ α^3 := pow_le_pow_of_le_one hα.le h1 (by decide)
  apply le_of_mul_le_mul_left _ (show 0<α^3 by positivity)
  linarith only [h3,hd,small,show 0<α^3 by positivity]

lemma clip_lt {x y : ℝ} (hy : α≤y ∧ y≤1-α) : |max α (min (1-α) x) - y| ≤ |x-y| := by
  have h := abs_le.mp (le_refl |x-y|)
  rw [abs_le];constructor
  · rw [le_sub_iff_add_le]
    exact (le_min (by linarith only [hy.2,abs_nonneg (x-y)]) (by linarith only [h.1])).trans (le_max_right _ _)
  · rw [sub_le_iff_le_add]
    exact max_le (by linarith only [hy.1,abs_nonneg (x-y)]) ((min_le_right _ _).trans (by linarith only [h.2]))

lemma rounding (hb : 1 ≤ B) (hα : 0<α) (ha : α<1/2) (hp : 0<τ) (tiny : τ ≤ 1/128)
    (grid : mesh B ≤ τ^4) {m r p : Fin T → ℝ} (hm : InBox α m) (hr : ∀ i, |r i-p i|≤τ^256) :
    ∑ i, (dyadicVec B (roundV B α r) i - m i)^2 ≤ 2*(∑ i,(p i-m i)^2)+8*(T:ℝ)*τ^8 := by
  have hz : τ^256≤τ^4 := pow_le_pow_of_le_one hp.le (by linarith only [tiny]) (by decide)
  have hi (i : Fin T) : (dyadicVec B (roundV B α r) i-m i)^2 ≤ 2*(p i-m i)^2+8*τ^8 := by
    let v := val B (digit B α (r i))
    let w := max α (min (1-α) (r i))
    have h : |v-m i| ≤ 2*τ^4+|p i-m i| := by
      have h1 : |v-w| ≤ τ^4 := (digit_clip hb hα.le ha.le _).trans grid
      have h2 : |w-m i| ≤ |r i-m i| := clip_lt (hm i)
      linarith only [abs_sub_le v w (m i),h1,h2,abs_sub_le (r i) (p i) (m i),hr i,hz]
    have he := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at he
    change (v-m i)^2 ≤ _
    linarith only [he,sq_nonneg (2*τ^4-|p i - m i|),sq_abs (p i-m i)]
  apply (sum_le_sum (s:=univ) fun i _ => hi i).trans
  rw [sum_add_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];exact le_of_eq (by ring)

lemma safeL2 (hα : 0<α) (ha : α<1/2) (hp : 0<τ) (tiny : τ ≤ 1/128)
    (htb : (T:ℝ)*τ ≤ 1) (hτ : τ^2≤η) (hη : 0<η) {d : ℝ} (hd : 0≤d)
    (v : Fin T → ℝ) (h : ∑ i,(v i)^2 ≤ 2*(1024/α*d^2)+8*T*τ^8) : α*l2 v ≤ 64*d+4*η := by
  have h1 : α≤1 := by linarith only [ha]
  have h7 : τ^7≤τ^4 := pow_le_pow_of_le_one hp.le (by linarith only [tiny]) (by decide)
  have hh : (T:ℝ)*τ^8 ≤ η^2 := by
    rw [show (T:ℝ)*τ^8=(T*τ)*τ^7 by ring]
    apply (mul_le_of_le_one_left (by positivity) htb).trans
    exact h7.trans (by rw [show τ^4=(τ^2)^2 by ring];exact pow_le_pow_left₀ (sq_nonneg τ) hτ _)
  have h2 : α^2 * (1024/α*d^2) = 1024*α*d^2 := by field_simp
  have hz : α^2*((T:ℝ)*τ^8)≤η^2 := (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hα.le h1)).trans hh
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,l2,Real.sq_sqrt (sum_nonneg fun i _ => sq_nonneg _)]
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg α),h2,hz,
    mul_le_of_le_one_left (sq_nonneg d) h1, mul_nonneg hd hη.le, sq_nonneg d,sq_nonneg η]

lemma finish {P : Cube T → ℝ} (hα : 0<α) (ha : α<1/2) (hη : 0<η)
    {Q R : Cube T → ℝ} (hd : α^3*tv P Q≤2^92*η)
    (h : α*(α*tv R Q)≤64*tv P Q + 4*η) : α^6*tv P R ≤ 2^108*η := by
  have h1 : α≤1 := by linarith only [ha]
  have h3 := mul_le_mul_of_nonneg_right (show α^6≤α^3 from pow_le_pow_of_le_one hα.le h1 (by decide)) (tv_nonneg P Q)
  have h4 := mul_le_mul_of_nonneg_right (show α^6≤α^5 from pow_le_pow_of_le_one hα.le h1 (by decide)) (tv_nonneg R Q)
  have ht := tv_tri P Q R;rw [tv_symm Q R] at ht
  linarith only [hd,h3,h4,hη,mul_le_mul_of_nonneg_left h (pow_nonneg hα.le 3),
    mul_le_mul_of_nonneg_left ht (pow_nonneg hα.le 6),mul_le_of_le_one_left hη.le (pow_le_one₀ hα.le h1 (n:=3))]
end MLow

lemma collapse (upper : ProdUpper) {T B : ℕ} {α η w S τ : ℝ}
    (ht : 1 ≤ T) (hb : 1 ≤ B) (hα : 0<α) (ha : α<1/2) (hw : 0≤w) (hw' : w≤1)
    (hη : 0<η) (small : 2^112 * η ≤ α^6)
    (hp : 0<τ) (tiny : τ ≤ 1/128) (htb : (T:ℝ)*τ ≤ 1) (hτ : τ^2 ≤ η) (grid : mesh B ≤ τ^4)
    (P : Cube T → ℝ) (law : IsLaw P) (full : FullSupport P)
    (ν μ : Fin T → ℝ) (hν : InBox α ν) (hμ : InBox α μ)
    (sep : S = min 1 (l2 (fun i => μ i-ν i)))
    (close : tv P (mixLaw w ν μ) ≤ η) (low : α^2*w*(1-w)*S^2 ≤ 2^90*η) :
    ∃ G : Set (Cube T), (1:ℝ)/2 ≤ massOf P G ∧ ∀ x ∈ G, ∀ r : Fin T → ℝ,
      (∀ i, |r i - condOne P x i| ≤ τ^256) →
      α^6 * tv P (prodLaw (dyadicVec B (roundV B α r))) ≤ 2^108*η := by

  obtain ⟨m,hm,hd⟩ := MLow.approx hα ha hw hw' hη hν hμ sep close low
  have htv := MLow.smallTV hα ha small hd
  have hcond (x : Cube T) (i : Fin T) : condOne (prodLaw m) x i=m i :=
    condOne_prodLaw m (fun j => ⟨hα.trans_le (hm j).1,lt_of_le_of_lt (hm j).2 (sub_lt_self _ hα)⟩) x i
  have hbal (x : Cube T) (i : Fin T) : α≤condOne (prodLaw m) x i ∧ condOne (prodLaw m) x i≤1-α := by
    rw [hcond];exact hm i
  have hs := (theorem_c_3 T ht α hα ha P _ law full (law_p hα hm) (full_p hα hm) hbal htv).2
  refine ⟨_,le_trans (by linarith only [htv] : (1:ℝ)/2 ≤ 3/4-tv P (prodLaw m)) hs,?_⟩
  intro x hx r hr
  change ∑ i,(condOne P x i-condOne (prodLaw m) x i)^2 ≤ 1024/α*tv P (prodLaw m)^2 at hx
  simp_rw [hcond] at hx
  have hround := MLow.rounding hb hα ha hp tiny grid hm hr
  have he := hround.trans (add_le_add_left (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ)≤2)) _)
  apply MLow.finish hα ha hη hd
  exact (mul_le_mul_of_nonneg_left (upper hα ha _ m (roundOk hb ha.le r) hm) hα.le).trans
    (MLow.safeL2 hα ha hp tiny htb hτ hη (tv_nonneg _ _) _ he)

end
end TwoPaths
end

section
open PrefixMixLearn.Proper Finset
namespace TwoPaths
noncomputable section
open scoped Classical
namespace W713
lemma prefMass_pos {T : ℕ} (P : Cube T → ℝ) (hp : IsLaw P) (hf : FullSupport P) (u : Cube T)
    (k : ℕ) : 0 < prefMass P u k := by
  unfold prefMass
  have h := Finset.single_le_sum (s := Finset.univ)
    (f := fun y : Cube T => if (∀ i : Fin T, i.val < k → y i = u i) then P y else 0)
    (fun y _ => by split_ifs; exact hp.1 y; exact le_rfl) (Finset.mem_univ u)
  rw [if_pos (fun _ _ => rfl)] at h
  exact lt_of_lt_of_le (hf u) h

lemma cylinder_law {T : ℕ} (P : Cube T → ℝ) (hp : IsLaw P) (hf : FullSupport P) (u : Cube T)
    (k : ℕ) : IsLaw (cylinder P u k) := by
  have hM := prefMass_pos P hp hf u k
  refine ⟨fun y => ?_, ?_⟩
  · unfold cylinder
    split_ifs
    · exact div_nonneg (hp.1 y) hM.le
    · exact le_rfl
  · unfold cylinder
    have : ∀ y : Cube T, (if (∀ i : Fin T, i.val < k → y i = u i) then P y / prefMass P u k else 0)
        = (if (∀ i : Fin T, i.val < k → y i = u i) then P y else 0) / prefMass P u k := by
      intro y; split_ifs <;> simp
    simp only [this]
    rw [← Finset.sum_div]
    exact div_self hM.ne'
end W713
lemma cond_isLaw {T : ℕ} (P : Cube T → ℝ) (hp : IsLaw P) (hf : FullSupport P)
    (u : Cube T) (k : ℕ) : IsLaw (cylinder P u k) := by
  exact W713.cylinder_law P hp hf u k
end
end TwoPaths
end

section
namespace TwoPaths
open PrefixMixLearn.Proper Finset
noncomputable section
open scoped Classical
-- Two-round table interface by P03, conditional law by W7-13.
-- Uses TwoPaths.hoeff (P01 Selector, after wurtle's B4 proof
-- a7a7f210-a28c-4ab4-b074-4920306503af). All other arguments below
-- are elementary finite sums, including the averaging over the first pool.
namespace P01Uniform
variable {α β : Type} [Fintype α] [Fintype β]

private def Cert (P : α → ℝ) (good : α → Prop) (e : ℝ) : Prop :=
  IsLaw P ∧ 1-e ≤ ∑ x, if good x then P x else 0

private lemma prod_law [DecidableEq α] (P : α → β → ℝ) (h : ∀ i,IsLaw (P i)) :
    IsLaw (fun z : α → β => ∏ i,P i (z i)) := by
  constructor
  · intro z; exact prod_nonneg (fun i _ => (h i).1 _)
  · rw [← Fintype.prod_sum P]; simp only [(h _).2,prod_const_one]

private lemma one_pool {T M : ℕ} (P : Cube T → ℝ) (hp : IsLaw P)
    (hM : 1 ≤ M) (u : ℝ) (hu : 0 < u) (hu' : u ≤ 1)
    (F : Finset (Cube T → ℝ)) (hF : ∀ f ∈ F, ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    Cert (fun z : Pool T M => ∏ i,P (z i)) (steady u F P)
      (F.card * (2*Real.exp (-(M:ℝ)*u^2/16))) := by
  let p (z : Pool T M) := ∏ i,P (z i)
  let bad (f : Cube T → ℝ) (z : Pool T M) := u < |frequency f z - ∑ x,P x*f x|
  have law : IsLaw p := prod_law (fun _ => P) (fun _ => hp)
  refine ⟨law,?_⟩
  have step (z : Pool T M) : p z ≤ (if steady u F P z then p z else 0) + ∑ f ∈ F, if bad f z then p z else 0 := by
    have hnn (f : Cube T → ℝ) (_ : f ∈ F) : 0 ≤ if bad f z then p z else 0 := by
      split; exact law.1 z; exact le_rfl
    by_cases h : steady u F P z
    · rw [if_pos h]; exact le_add_of_nonneg_right (sum_nonneg hnn)
    · rw [if_neg h,zero_add]
      unfold steady at h; push Not at h
      obtain ⟨f,hf,hbad⟩ := h
      have ht := single_le_sum hnn hf
      rw [if_pos (show bad f z from hbad)] at ht; exact ht
  have hb : (∑ f ∈ F, ∑ z, if bad f z then p z else 0) ≤ F.card * (2*Real.exp (-(M:ℝ)*u^2/16)) := by
    apply le_trans (b:=∑ _ ∈ F, 2*Real.exp (-(M:ℝ)*u^2/16))
    · exact sum_le_sum fun f hf => hoeff P hp f (hF f hf) M hM u hu hu'
    · rw [sum_const,nsmul_eq_mul]
  have hh := sum_le_sum (s:=univ) (fun z _ => step z)
  rw [law.2,sum_add_distrib,sum_comm (s:=univ) (t:=F)] at hh
  exact sub_le_iff_le_add.mpr (hh.trans (add_le_add_right hb _))

private lemma all_rows [DecidableEq α] (P : α → β → ℝ) (G : α → β → Prop) {e : ℝ}
    (h : ∀ i, Cert (P i) (G i) e) :
    Cert (fun z : α → β => ∏ i,P i (z i)) (fun z => ∀ i,G i (z i)) (Fintype.card α * e) := by
  refine ⟨prod_law P (fun i => (h i).1),?_⟩
  let R (i : α) (x : β) := if G i x then P i x else 0
  let r (i : α) := ∑ x,R i x
  have h0 (i) : 0 ≤ r i := by
    apply sum_nonneg;intro x _;unfold R;split;exact (h i).1.1 _;exact le_rfl
  have h1 (i) : r i ≤ 1 := by
    apply le_trans _ (h i).1.2.le; apply sum_le_sum;intro x _;unfold R;split;exact le_rfl;exact (h i).1.1 _
  have h2 (S : Finset α) : 1-S.card*e ≤ ∏ i ∈ S,r i := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [prod_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
      have hh : (∏ j ∈ S,r j) ≤ 1 := prod_le_one (fun j _ => h0 j) (fun j _ => h1 j)
      have hl : 1-e ≤ r i := (h i).2
      linarith only [ih,hl,mul_nonneg (sub_nonneg.mpr (h1 i)) (sub_nonneg.mpr hh)]
  have hp := h2 univ
  rw [card_univ,show (∏ i,r i)=∑ z : α → β,∏ i,R i (z i) from Fintype.prod_sum R] at hp
  apply hp.trans_eq;apply sum_congr rfl;intro z _
  by_cases hg : ∀ i,G i (z i)
  · rw [if_pos hg];apply prod_congr rfl;intro i _;exact if_pos (hg i)
  · rw [if_neg hg];push Not at hg;obtain ⟨i,hi⟩ := hg
    exact prod_eq_zero (mem_univ i) (if_neg hi)

private lemma two_stage (P : α → ℝ) (G : α → Prop) (Q : α → β → ℝ) (H : α → β → Prop)
    {a b : ℝ} (hp : Cert P G a) (hq : ∀ x,Cert (Q x) (H x) b) :
    Cert (fun z : α × β => P z.1*Q z.1 z.2) (fun z => G z.1 ∧ H z.1 z.2) (a+b) := by
  have hsum (x) : ∑ y, Q x y=1 := (hq x).1.2
  refine ⟨⟨fun z => mul_nonneg (hp.1.1 _) ((hq _).1.1 _),?_⟩,?_⟩
  · rw [Fintype.sum_prod_type];simp only [← mul_sum,hsum,mul_one,hp.1.2]
  rw [Fintype.sum_prod_type]
  let p (x : α) := if G x then P x else 0
  let q (x : α) := ∑ y,if H x y then Q x y else 0
  have he (x) : (∑ y, if G x ∧ H x y then P x * Q x y else 0) = p x * q x := by
    unfold p q;rw [mul_sum];apply sum_congr rfl;intro y _;split_ifs <;> simp_all only [zero_mul,mul_zero] <;> tauto
  have hx : (∑ x,p x) ≤ 1 := by
    apply le_trans _ hp.1.2.le;apply sum_le_sum;intro x _;unfold p;split;exact le_rfl;exact hp.1.1 _
  have hl : 1-a ≤ ∑ x,p x := hp.2
  have hq1 (x) : q x ≤ 1 := by
    apply le_trans _ (hsum x).le;apply sum_le_sum;intro y _;split;exact le_rfl;exact (hq x).1.1 _
  have hbound (x) : p x-P x*b ≤ p x * q x := by
    have h0 := hp.1.1 x
    have hl' : 1-b ≤ q x := (hq x).2
    unfold p;split
    · linarith only [mul_le_mul_of_nonneg_left hl' h0]
    · rw [zero_mul];exact sub_nonpos.mpr (mul_nonneg h0 (by linarith only [hl',hq1 x]))
  have h := sum_le_sum (s:=univ) (fun x _ => hbound x)
  rw [sum_sub_distrib,← sum_mul,hp.1.2,one_mul] at h
  apply (le_trans (b:=(∑ x,p x)-b) (by linarith only [hl]) h).trans_eq
  apply sum_congr rfl;intro x _;rw [← he x];apply sum_congr rfl;intro y _
  dsimp only;split_ifs <;>rfl
end P01Uniform
open P01Uniform
lemma uniform_tables {T M : ℕ} (P : Cube T → ℝ) (hp : IsLaw P) (hf : FullSupport P)
    (hM : 1 ≤ M) (u : ℝ) (hu : 0 < u) (hu' : u ≤ 1)
    (F : Finset (Cube T → ℝ)) (hF : ∀ f ∈ F, ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    IsLaw (jointLaw (M:=M) P) ∧
    1 - (1 + ((T:ℝ) + 1)*M*M*T) * F.card * (2*Real.exp (-(M:ℝ)*u^2/16)) ≤
      massOf (jointLaw (M:=M) P) {Z | clean u F P Z} := by
  let p := fun X : Pool T M => ∏ j,P (X j)
  let r := fun X : Pool T M => fun k j l i => queryLaw P X k j l i
  let q := fun X : Pool T M => fun Y : Table T M => ∏ k,∏ j,∏ l,∏ i,∏ d,r X k j l i (Y k j l i d)
  let H := fun X : Pool T M => fun Y : Table T M => ∀ k j l i,steady u F (r X k j l i) (Y k j l i)
  let E := (F.card:ℝ)*(2*Real.exp (-(M:ℝ)*u^2/16))
  have hc (X : Pool T M) (k j l i) : IsLaw (r X k j l i) := cond_isLaw P hp hf _ _
  have hq (X : Pool T M) : Cert (q X) (H X) (((T:ℝ)+1) * (M * (M * (T * E)))) := by
    have h1 (k j l i) := one_pool (r X k j l i) (hc X k j l i) hM u hu hu' F hF
    have h2 (k j l) := all_rows _ _ (h1 k j l)
    have h3 (k j) := all_rows _ _ (h2 k j)
    have h4 (k) := all_rows _ _ (h3 k)
    have h5 := all_rows _ _ h4
    simp only [Fintype.card_fin,Nat.cast_add,Nat.cast_one] at h5
    exact h5
  have ht : Cert (jointLaw (M:=M) P) (clean u F P) (E+(((T:ℝ)+1) * (M * (M * (T * E))))) :=
    two_stage p (steady u F P) q H (one_pool P hp hM u hu hu' F hF) hq
  refine ⟨ht.1,?_⟩
  have he : (1+((T:ℝ)+1)*M*M*T)*F.card*(2*Real.exp (-(M:ℝ)*u^2/16))=E+((T:ℝ)+1)*(M*(M*(T*E))) := by unfold E;ring
  rw [he];exact ht.2
end
end TwoPaths
end

section
open PrefixMixLearn.Proper Finset PMLaux
set_option maxHeartbeats 750000
namespace TwoPaths
noncomputable section
open scoped Classical
variable {T M B : ℕ} {α τ : ℝ} {P : Cube T → ℝ}

-- The single-product fallback is in the same search grid. It simply
-- reads the next-branch frequencies of one sampled trajectory.
def single (k : Fin T) (v : Fin M) : Trial T M :=
  ⟨k,fun _ => v,fun _ => v,fun _ => v,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,0,true,false⟩
lemma single_ok (k : Fin T) (v : Fin M) : Allowed (single k v) := by
  have m : 0<M := Nat.zero_le _ |>.trans_lt v.isLt
  simp [Allowed,single,m]
lemma single_value (B : ℕ) (α : ℝ) (k : Fin T) (Z : Data T M) (v : Fin M) :
    mixOfCode (candidate B α Z (single k v)) = prodLaw (dyadicVec B (roundV B α (ones Z v))) := by
  funext i;simp [candidate,rounded,estimate,single,mixOfCode,mixLaw]

def eventCap (T B : ℕ) := 3+2^(3*T)*2+Fintype.card (TestPair T B)*2

-- The test family used for validation and the extra witness events for
-- reconstruction are allowed to depend on P, never on the realized tapes.
lemma cover_list (g : Radius T M B α τ) (lp : IsLaw P) (fp : FullSupport P) :
    ∃ A : Finset (Set (Cube T)), A.card ≤ eventCap T B ∧
      ∀ (Z : Data T M) (F), clean (τ^256) F P Z → Observes B τ P F → Hits P τ Z.1 A →
        ∃ y, Allowed y ∧ α^6*tv P (mixOfCode (candidate B α Z y)) ≤ 2^112*(OPT2 α P + τ^2) := by
  let η := OPT2 α P + τ^2
  have lo : τ^2 ≤ η := le_add_of_nonneg_left (opt_nn P α)
  have e := (sq_pos_of_pos g.positive).trans_le lo
  let k : Fin T := ⟨0,g.Tpos⟩
  by_cases small : 2^112 * η ≤ α^6
  case neg =>
    refine ⟨∅,by simp,?_⟩
    intro Z _ _ _ _;let v : Fin M := ⟨0,g.N⟩
    exact ⟨single k v,single_ok k v,(mul_le_of_le_one_right (pow_nonneg g.hp.le 6) (tv_bound lp (g.code_law Z _))).trans
      (le_of_not_ge small)⟩
  obtain ⟨j,r,s,hj,br,bs,hr,hs,close⟩ := near_code P g
  let ν := dyadicVec B r;let μ := dyadicVec B s;let w := val B j
  let S := min 1 (l2 (fun i => μ i-ν i))
  obtain ⟨hw,hw'⟩ := val_mem hj
  by_cases low : α^2*w*(1-w)*S^2 ≤ 2^90*η
  · obtain ⟨G,hG,ok⟩ := collapse product_upper g.Tpos g.bits g.hp g.upper hw hw' e small g.positive g.tiny g.short lo g.mesh4
      _ lp fp ν μ hr hs rfl close low
    refine ⟨{G},by rw [card_singleton];unfold eventCap;omega,?_⟩
    intro Z F cl obs hit
    have h : τ^2 ≤ 1/2 := (g.shrink1 (by decide)).trans (g.tiny.trans (by norm_num))
    obtain ⟨v,hv⟩ := hit G (mem_singleton_self G) (h.trans hG)
    refine ⟨_,single_ok k v,?_⟩
    rw [single_value]
    exact (ok _ hv _ (fun i => (ones_ok fp g.N cl v i (obs.1 _)).2.2)).trans
      (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ)^108 ≤ 2^112) e.le)
  have sig : 0 ≤ S := le_min zero_le_one (Real.sqrt_nonneg _)
  have c := Strong.extract g hw hw' sig (min_le_left _ _) lo (le_of_not_ge low)
  obtain ⟨A,sz,hA⟩ := PrefixMixLearn.Proper.high_signal_candidate g c lp fp ν μ hr hs rfl close j hj rfl
    (fun i => ⟨r i,br i,rfl⟩) (fun i => ⟨s i,bs i,rfl⟩)
  refine ⟨A,sz,?_⟩
  intro Z F cl obs hit;obtain ⟨y,ok,yh⟩ := hA _ _ cl obs hit
  refine ⟨y,ok,?_⟩
  let Q := mixLaw w ν μ;let W := mixOfCode (candidate B α Z y)
  have a1 : α^6 ≤ α^5 := pow_le_pow_of_le_one g.hp.le g.h1 (by decide)
  have p := mul_le_mul_of_nonneg_right a1 (tv_nonneg Q W)
  have b := mul_le_of_le_one_left (tv_nonneg P Q) (pow_le_one₀ g.hp.le g.h1 (n:=6))
  have t := mul_le_mul_of_nonneg_left (tv_tri P Q W) (pow_nonneg g.hp.le 6)
  change α^6*tv P W ≤ 2^112*η
  change α^5*tv Q W ≤ _ at yh;change tv P Q ≤ η at close
  linarith only [p,b,t,yh,close,e]

lemma chosen_ok (g : Radius T M B α τ) (lp : IsLaw P) (fp : FullSupport P)
    (Z : Data T M) (F : Finset (Cube T → ℝ)) (cl : clean (τ^256) F P Z)
    (o : Observes B τ P F) (y : Trial T M) (win : Wins B α Z y)
    (z : Trial T M) (allow : Allowed z)
    (near : α^6 * tv P (mixOfCode (candidate B α Z z)) ≤ 2^112*(OPT2 α P + τ^2)) :
    tv P (mixOfCode (candidate B α Z y)) ≤ 2^128 / α^7 * (OPT2 α P + τ^2) := by
  have h := selection g.positive g.tiny g.mesh4 g.N P lp fp Z (g.code_law _) (fun v i => ones_ok fp g.N cl v i (o.1 i))
    (safe_self g.positive g.tiny g.short _ lp fp) (cl.1 _ o.2.2.2) (fun c => cl.1 _
      (o.2.2.1 _ rfl (g.code_cap Z c).1 (g.code_cap Z c).2.1 (g.code_cap Z c).2.2)) y win.1 win.2 z allow
  have pos := g.hp
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm _ (α^7)]
  have a := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one g.hp.le g.h1 (by decide : 6≤7))
    (tv_nonneg P (mixOfCode (candidate B α Z y)))
  have b := mul_le_mul_of_nonneg_left h (pow_nonneg g.hp.le 6)
  have u := mul_le_of_le_one_left (pow_nonneg g.positive.le 4) (pow_le_one₀ g.hp.le g.h1 (n:=6))
  linarith only [a,b,u,near,g.shrink (by decide : 2 ≤ 4),opt_nn P α,sq_nonneg τ]

lemma event_cap_bound {N : ℕ} (hn : 2^128 ≤ N) (ht : T≤N) (hb : B ≤ 128*N) :
    eventCap T B + 2^(N^4) ≤ 2^(N^8) := by
  have l : 1024 ≤ N := le_trans (by decide : 1024 ≤ (2:ℕ)^128) hn
  have hp : 1≤N := by omega
  have hq : (B+1)*T ≤ N^4 := calc
    _ ≤ (129*N)*N := Nat.mul_le_mul (by omega) ht
    _ ≤ N*N*N := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ ≤ N^4 := by rw [show N*N*N=N^3 by ring];exact Nat.pow_le_pow_right hp (by decide)
  have e : Fintype.card (TestPair T B) ≤ 2^(N^4+N^4) := by
    have p : (2^B+1)^T ≤ (2:ℕ)^(N^4) := by
      have u : 2^B+1 ≤ (2:ℕ)^(B+1) := by rw [pow_succ];have := Nat.two_pow_pos B;omega
      exact (Nat.pow_le_pow_left u _).trans (by rw [←pow_mul];exact Nat.pow_le_pow_right (by decide) hq)
    simp only [TestPair,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
    rw [pow_add];exact Nat.mul_le_mul p p
  have r : N ≤ N^4 := Nat.le_self_pow (by decide) _
  have high : 3*N^4+4 ≤ N^8 := by
    apply le_trans _ (Nat.pow_le_pow_right hp (by decide : 5≤8))
    rw [pow_succ N 4];have := Nat.mul_le_mul_left (N^4) l;omega
  have j : (2:ℕ)^(3*T) ≤ 2^(3*N^4) := Nat.pow_le_pow_right (by decide) (by omega)
  have k : (2:ℕ)^(N^4+N^4) ≤ 2^(3*N^4) := Nat.pow_le_pow_right (by decide) (by omega)
  have m : (2:ℕ)^(N^4) ≤ 2^(3*N^4) := Nat.pow_le_pow_right (by decide) (by omega)
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) high)
  rw [pow_add];unfold eventCap;have := Nat.two_pow_pos (3*N^4);omega

lemma list_tests {N : ℕ} (g : Radius T M B α τ) (lp : IsLaw P) (fp : FullSupport P)
    (hn : 2^128 ≤ N) (ht : T ≤ N) (hb : B ≤ 128*N) :
    ∃ F : Finset (Cube T → ℝ), F.card ≤ 2^(N^8) ∧ (∀ f ∈ F, ∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
    ∀ Z : Data T M, clean (τ^256) F P Z → ∀ c, Wins B α Z c →
      tv P (mixOfCode (candidate B α Z c)) ≤ 2^128 / α^7 * (OPT2 α P + τ^2) := by
  obtain ⟨A,sz,sel⟩ := cover_list g lp fp
  obtain ⟨F,obs,good,hF⟩ := regular_family ht hb hn P lp fp τ
  refine ⟨A.image flag ∪ F,(card_union_le _ _).trans ((Nat.add_le_add (card_image_le.trans sz) hF).trans (event_cap_bound hn ht hb)),?_,?_⟩
  · intro f mf x;rcases mem_union.mp mf with t|t
    · obtain ⟨G,_,rfl⟩ := mem_image.mp t;unfold flag;split <;> norm_num
    exact good _ t _
  intro Z cl c win
  have hit := hit_steady g.positive g.tiny cl.1 A (fun G e => mem_union.mpr (.inl (mem_image_of_mem flag e)))
  have sub : clean (τ^256) F P Z := by
    refine ⟨fun f h => cl.1 f (mem_union.mpr (.inr h)),?_⟩
    intro k i j l f h;exact cl.2 _ _ _ _ _ (mem_union.mpr (.inr h))
  obtain ⟨y,allow,near⟩ := sel Z F sub obs hit
  exact chosen_ok g lp fp Z F sub obs c win y allow near
end
end TwoPaths
end

section
open PrefixMixLearn.Proper Finset
namespace TwoPaths
noncomputable section
open scoped Classical

-- P03 numerical padding. K = 256 times bit length of input scale.
-- No upper estimate on κ^(-20) needed: only compare the leading coefficient;
-- the additive term has its own explicit 2^128/α^7 multiplier.
namespace P14Pad

lemma recip {a : ℚ} {n : ℕ} (h : ⌈1/a⌉₊ ≤ n) : 1/(a:ℝ) ≤ (n:ℝ) := by
  have hh : 1/a ≤ (n:ℚ) := (Nat.le_ceil _).trans (by exact_mod_cast h)
  exact_mod_cast hh

lemma flip {a n : ℝ} (ha : 0<a) (hn : 0<n) (h : 1/a ≤ n) : 1/n ≤ a := by
  rw [div_le_iff₀ hn,mul_comm];exact (div_le_iff₀ ha).mp h

lemma grow {A Z a e : ℝ} (hA : 2≤A) (hZ : Z=A^256) (ha : 0<a) (he : 0<e)
    (ha' : 1/a ≤ A) (he' : 1/e ≤ A) : 2^128/a^7/Z^2 ≤ e := by
  have hh : 1 ≤ A := by linarith
  have hz : 0<Z := by rw [hZ];positivity
  have h : (2:ℝ)^128 * (1/a)^7 * (1/e) ≤ Z^2 := by
    calc
      _ ≤ A^128*A^7*A := by gcongr
      _ = A^(128+7+1) := by rw [pow_succ A (128+7),pow_add A 128 7]
      _ ≤ Z^2 := by rw [hZ,←pow_mul];exact pow_le_pow_right₀ hh (by decide)
  rw [one_div,inv_pow,one_div,←div_eq_mul_inv,←div_eq_mul_inv] at h
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact (div_le_iff₀ he).mp h

lemma delta_den {q : ℚ} (hq : 0<q) {n : ℕ} (hn : bits q.den ≤ n) :
    (1:ℝ)/2^n ≤ (q:ℝ) := by
  have hd : (q.den:ℝ) ≤ 2^n := by exact_mod_cast (Nat.size_le.mp hn).le
  have hm : (1:ℝ) ≤ q.num := by exact_mod_cast (show (1:ℤ) ≤ q.num from Rat.num_pos.mpr hq)
  have hp : (0:ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [Rat.cast_def]
  exact (one_div_le_one_div_of_le hp hd).trans (div_le_div_of_nonneg_right hm hp.le)

lemma small_ledger {α : ℝ} (ha : 0<α) (ha' : α<1/2) :
    0 < ledgerM0 α ∧ ledgerM0 α ≤ α ∧ ledgerM0 α ≤ (2:ℝ)^(-20:ℤ) := by
  have u : 0 < uOf α := mul_pos ha (by linarith)
  have cs : 0 < ledgerCstar α := by unfold ledgerCstar; positivity
  have c4 : 0 < ledgerC4 α := by unfold ledgerC4; positivity
  have bs : 0 < ledgerBstar α := by unfold ledgerBstar; positivity
  have r : 0 < ledgerR0 α := by unfold ledgerR0; positivity
  unfold ledgerM0 ledgerSmallC0 ledgerP0 ledgerCTV ledgerBigC0
  refine ⟨by positivity,min_le_left _ _,?_⟩
  repeat' first | exact min_le_right _ _ | apply le_trans (min_le_right _ _)

-- Bound the prefactor separately, so no high-degree expansions are needed.
lemma powers {T Z : ℕ} (ht : T≤Z) :
    1+(T+1)*Z^1024*Z^1024*T ≤ 2^(2050*Z+1) := by
  have a : T+1 ≤ 2^Z := (Nat.succ_le_succ ht).trans (show Z+1 ≤ 2^Z from Nat.lt_two_pow_self)
  have b := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=Z)).le 1024
  have c : T ≤ 2^Z := ht.trans Nat.lt_two_pow_self.le
  have g := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul a b) b) c
  have h : 2^Z * (2^Z)^1024 * (2^Z)^1024 * 2^Z = (2:ℕ)^(2050*Z) := by
    rw [←pow_mul,←pow_add,←pow_add,←pow_add]
    congr 1;omega
  rw [h] at g
  rw [pow_succ 2 (2050*Z),mul_two]
  exact Nat.add_le_add Nat.one_le_two_pow g
lemma exps {Z : ℕ} (hz : (2:ℕ)^128 ≤ Z) :
    16*((2050*Z+1)+Z^8+1+Z) ≤ Z^512 := by
  have h : 65536 ≤ Z := le_trans (by decide) hz
  have h1 : 1 ≤ Z := by omega
  have h2 : Z ≤ Z^8 := le_self_pow₀ h1 (by decide)
  calc
    _ ≤ 65536 * Z^8 := by omega
    _ ≤ Z * Z^8 := Nat.mul_le_mul_right _ h
    _ = Z^9 := (pow_succ' Z 8).symm
    _ ≤ Z^512 := pow_le_pow_right₀ h1 (by decide)
lemma pref {T Z F : ℕ} (hz : (2:ℕ)^128 ≤ Z) (ht : T≤Z) (hf : F ≤ 2^(Z^8)) :
    (1+((T:ℝ)+1)*↑(Z^1024:ℕ)*↑(Z^1024:ℕ)*T) * F * 2 * 2^Z ≤ Real.exp ((Z:ℝ)^512/16) := by
  let m := 2050*Z+1+Z^8+1+Z
  have h : (1+(T+1)*Z^1024*Z^1024*T) * F * 2 * 2^Z ≤ 2^m := by
    have h1 := Nat.mul_le_mul (powers ht) hf
    unfold m
    rw [pow_add (2:ℕ) (2050*Z+1+Z^8+1) Z,pow_succ (2:ℕ) (2050*Z+1+Z^8),pow_add (2:ℕ) (2050*Z+1) (Z^8)]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
  have h2 : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  have h3 : (m:ℝ) ≤ (Z:ℝ)^512/16 := by
    rw [le_div_iff₀ (by norm_num),mul_comm]
    exact_mod_cast exps hz
  refine le_trans (b:=(2:ℝ)^m) (by exact_mod_cast h) ?_
  refine (pow_le_pow_left₀ (by norm_num) h2 m).trans ?_
  rw [←Real.exp_nat_mul,mul_one];exact Real.exp_monotone h3

lemma exponent (z : ℝ) (hz : 0<z) : -z^1024*(1/z^256)^2/16 = -(z^512/16) := by
  have e : z^1024 / z^(256*2) = z^512 := by
    rw [show 256*2=(512:ℕ) by decide, show (1024:ℕ)=512+512 by decide,pow_add z 512 512]
    exact mul_div_cancel_right₀ _ (by positivity)
  rw [neg_mul,neg_div,div_pow,one_pow,←pow_mul,mul_one_div,e]

end P14Pad

lemma size_padding {T : ℕ} {α ε δ : ℚ} (ht : 1 ≤ T) (ha : 0 < α) (ha' : α < 1/2)
    (he : 0 < ε) (he' : ε ≤ 1) (hd : 0 < δ) (hd' : δ < 1) :
    let Z := 2 ^ power T α ε δ
    (2:ℕ)^128 ≤ Z ∧ T ≤ Z ∧ 1 / (Z:ℝ) ≤ (α:ℝ) ∧ 1 / (Z:ℝ) ≤ (ε:ℝ) ∧
      (1:ℝ)/2^Z ≤ (δ:ℝ) ∧ (2:ℝ)^128 / (α:ℝ)^7 / (Z:ℝ)^2 ≤ (ε:ℝ) := by
  let B := scale T α ε δ
  let A := (2:ℕ)^bits B
  let Z := (2:ℕ)^power T α ε δ
  have hB : B ≤ A := (Nat.size_le.mp (le_refl (bits B))).le
  have hA : 2 ≤ A := by unfold B at hB;unfold scale at hB;omega
  have hz : Z=A^256 := by unfold Z A power B;rw [mul_comm,pow_mul]
  have haz : A ≤ Z := by rw [hz];exact le_self_pow₀ (by omega) (by decide)
  have h1 : ⌈1/α⌉₊ ≤ A := by unfold B scale at hB;omega
  have h2 : ⌈1/ε⌉₊ ≤ A := by unfold B scale at hB;omega
  have h3 : bits δ.den ≤ Z := by unfold B scale at hB;omega
  have h4 : (0:ℝ) < Z := by exact_mod_cast (show 0<Z by omega)
  have h5 : (2:ℝ) ≤ A := by exact_mod_cast hA
  have h6 : (Z:ℝ)=(A:ℝ)^256 := by exact_mod_cast hz
  have h7 : (A:ℝ) ≤ Z := by exact_mod_cast haz
  refine ⟨?_,?_,P14Pad.flip (Rat.cast_pos.mpr ha) h4 ((P14Pad.recip h1).trans h7),
    P14Pad.flip (Rat.cast_pos.mpr he) h4 ((P14Pad.recip h2).trans h7),P14Pad.delta_den hd h3,
    P14Pad.grow h5 h6 (Rat.cast_pos.mpr ha) (Rat.cast_pos.mpr he) (P14Pad.recip h1) (P14Pad.recip h2)⟩
  · change 2^128 ≤ Z
    rw [hz];exact (Nat.pow_le_pow_right (by decide : 0<2) (show 128 ≤ 256 by decide)).trans (Nat.pow_le_pow_left hA 256)
  · change T ≤ Z;unfold B scale at hB;omega

lemma ledger_padding {α θ : ℝ} (ha : 0 < α) (ha' : α < 1/2) (ht : 0 < θ) :
    2^128 / α^7 ≤ (1+θ) * kappa α ^ (-20 : ℤ) := by
  obtain ⟨hm,h1,h2⟩ := P14Pad.small_ledger ha ha'
  let z := (2:ℝ)^⌈Real.logb 2 (1/ledgerM0 α)⌉
  have hz : 1/ledgerM0 α ≤ z := by
    unfold z
    rw [←Real.rpow_intCast]
    exact (Real.rpow_logb (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1) (by positivity : 0<1/ledgerM0 α)).ge.trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Int.le_ceil _))
  have hu : 1/α ≤ z := (one_div_le_one_div_of_le hm h1).trans hz
  have hv : (2:ℝ)^20 ≤ z := by
    have h := (one_div_le_one_div_of_le hm h2).trans hz
    rw [zpow_neg,zpow_ofNat,one_div,inv_inv] at h;exact h
  have hz' : 0 < z := (by positivity : 0<(2:ℝ)^20).trans_le hv
  have he : kappa α ^ (-20 : ℤ) = z^20 := by
    unfold kappa z;rw [zpow_neg,zpow_neg,inv_zpow,inv_inv,zpow_ofNat]
  rw [he]
  calc
    2^128/α^7 = 2^128*(1/α)^7 := by rw [one_div,inv_pow,div_eq_mul_inv]
    _ ≤ z^13*z^7 := by
      apply mul_le_mul _ (pow_le_pow_left₀ (by positivity) hu 7) (by positivity) (by positivity)
      refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hv 13)
      rw [←pow_mul];exact pow_le_pow_right₀ (by norm_num) (by decide)
    _ = z^20 := (pow_add z 13 7).symm
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (by linarith)

-- Natural counts card F ≤ 2^(Z^8); u=Z^(-256), sample count N=Z^1024.
-- Avoid expanding powers in Z: use integer exponent algebra before casting.
lemma union_padding {T Z F : ℕ} (hz : (2:ℕ)^128 ≤ Z) (ht : T ≤ Z) (hf : F ≤ 2^(Z^8)) :
    let M := Z^1024
    let u := (1:ℝ)/(Z:ℝ)^256
    (1 + ((T:ℝ)+1)*M*M*T) * F * (2*Real.exp (-(M:ℝ)*u^2/16)) ≤ (1:ℝ)/2^Z := by
  have h0 : (0:ℝ) < Z := by exact_mod_cast (show 0<Z from lt_of_lt_of_le (by positivity) hz)
  have h := P14Pad.pref hz ht hf
  dsimp only
  rw [show -(↑(Z^1024:ℕ):ℝ)*(1/(Z:ℝ)^256)^2/16 = -((Z:ℝ)^512/16) by
    rw [Nat.cast_pow];exact P14Pad.exponent _ h0,Real.exp_neg,←mul_assoc,←div_eq_mul_inv]
  rw [div_le_div_iff₀ (Real.exp_pos _) (by positivity),one_mul]
  exact h
end
end TwoPaths
end

section
open PrefixMixLearn.Proper Finset TwoPaths
set_option maxHeartbeats 1000000
open scoped Classical

namespace TwoPaths

lemma valid_scales (x : Instance) : Radius x.T x.M x.B x.a (1/(x.mag:ℝ)) := by
  obtain ⟨hz,t,a,_,_,_⟩ := size_padding x.ht x.ha x.ha' x.he x.he' x.hd x.hd'
  change (2:ℕ)^128 ≤ x.mag at hz
  change x.T ≤ x.mag at t
  have z : 128 ≤ x.mag := le_trans (by decide : 128 ≤ (2:ℕ)^128) hz
  have u : 1 < x.mag := by omega
  have pos : 0 < (x.mag:ℝ) := by exact_mod_cast (show 0 < x.mag by omega)
  have e : 2^x.B=x.mag^128 := by unfold Instance.B Instance.mag;rw [Nat.mul_comm 128,pow_mul]
  have h : 2^x.B<x.M := by rw [e];exact Nat.pow_lt_pow_right u (by decide)
  have xh : (x.a:ℝ) < 1/2 := by simpa using (Rat.cast_lt (K:=ℝ)).mpr x.ha'
  have k : 1 ≤ x.K := by
    by_contra! nn
    unfold Instance.mag at u;rw [show x.K=0 by omega] at u;simp at u
  have tm : x.T<x.M := (t.trans (Nat.le_self_pow (by decide : (128:ℕ) ≠ 0) _)).trans_lt (e ▸ h)
  refine ⟨x.ht,tm,by unfold Instance.B;omega,h,by positivity,?_,a,xh,?_,?_⟩
  · exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast z)
  · rw [←mul_div_assoc,mul_one,div_le_iff₀ pos,one_mul];exact_mod_cast t
  · unfold mesh;rw [div_pow,one_pow]
    exact le_of_eq (congrArg (fun n : ℝ => 1/n) (by exact_mod_cast e : (2:ℝ)^x.B=(x.mag:ℝ)^128))

-- Unlike the final ledger form of Theorem 3.1, keep the explicit leading coefficient.
lemma true_ledger (x : Instance) :
    2^128 / (x.a:ℝ)^7 * (OPT2 x.a x.P + (1/(x.mag:ℝ))^2) ≤
      2^128 / (x.a:ℝ)^7 * OPT2 x.a x.P + x.eps := by
  have e := (size_padding x.ht x.ha x.ha' x.he x.he' x.hd x.hd').2.2.2.2.2
  rw [mul_add,div_pow,one_pow,←mul_div_assoc,mul_one]
  exact add_le_add le_rfl e

def pass (x : Instance) (o : List ℕ) : Prop :=
  ∃ m : MixCode x.T, o=encMix m ∧ tv x.P (mixOfCode m) ≤
    2^128 / (x.a:ℝ)^7 * OPT2 x.a x.P + x.eps
lemma performance (x : Instance) (f : Data x.T x.M → List ℕ)
    (hf : ∀ z, 0 < jointLaw x.P z → ∃ y, Wins x.B x.a z y ∧ f z=encMix (candidate x.B x.a z y)) :
    1-(x.delta:ℝ) ≤ ∑ z, jointLaw x.P z * if pass x (f z) then 1 else 0 := by
  obtain ⟨hz,ht,_,_,hd,_⟩ := size_padding x.ht x.ha x.ha' x.he x.he' x.hd x.hd'
  change (2:ℕ)^128 ≤ x.mag at hz;change x.T ≤ x.mag at ht
  have g := valid_scales x
  have b : x.B ≤ 128*x.mag := Nat.mul_le_mul_left _ (Nat.lt_two_pow_self.le)
  obtain ⟨F,hF,range,good⟩ := list_tests g x.law x.pos hz ht b
  have l := pow_pos g.positive 256;have v := pow_le_one₀ g.positive.le g.t1 (n:=256)
  obtain ⟨law,hit⟩ := uniform_tables x.P x.law x.pos g.N _ l v F range
  have small := (union_padding hz ht hF).trans hd
  rw [show (1:ℝ)/(x.mag:ℝ)^256=(1/(x.mag:ℝ))^256 by rw [div_pow,one_pow]] at small
  apply (sub_le_sub_left small 1).trans
  apply hit.trans
  unfold massOf;apply sum_le_sum;intro z _
  have p := law.1 z
  by_cases nz : 0 < jointLaw x.P z
  · split
    · rename_i hz';obtain ⟨y,hw,ef⟩ := hf _ nz
      have e : pass x (f z) := ⟨_,ef,(good _ hz' _ hw).trans (true_ledger x)⟩
      rw [if_pos e,mul_one]
    exact mul_nonneg p (by split <;> norm_num)
  have eq := p.antisymm (le_of_not_gt nz);simp [←eq]
end TwoPaths
end


section
open TwoPaths PrefixMixLearn.Proper Finset
open scoped Classical
set_option maxHeartbeats 1000000

/-- The two-path learner with its explicit leading coefficient `2^128 / α^7`. -/
theorem TwoPaths.explicit_learner :
    ∃ (prog : Program) (c : ℕ),
      ∀ (T : ℕ), 1 ≤ T → ∀ (α θ ε δ : ℚ), 0 < α → α < 1 / 2 → 0 < θ → θ ≤ 1 → 0 < ε → ε ≤ 1 →
        0 < δ → δ < 1 →
      ∀ (P : Cube T → ℝ), IsLaw P → FullSupport P →
        HaltsWithin prog (condOracle P) (learnerInput T α θ ε δ)
          (((T + ⌈1 / α⌉₊ + ⌈1 / θ⌉₊ + ⌈1 / ε⌉₊ + ⌈Real.log (1 / (δ : ℝ))⌉₊ +
            encLen (learnerInput T α θ ε δ) + 2 : ℕ) : ℝ) ^ c) ∧
        OutputsSatisfy prog (condOracle P) (learnerInput T α θ ε δ)
          (fun o => ∃ M : MixCode T, o = encMix M ∧ IsProperMixCode α M) ∧
        1 - (δ : ℝ) ≤ outProb prog (condOracle P) (learnerInput T α θ ε δ)
          (fun o => ∃ M : MixCode T, o = encMix M ∧
            tv P (mixOfCode M) ≤ 2 ^ 128 / (α : ℝ) ^ 7 * OPT2 α P + ε) := by
  obtain ⟨prog,c,h⟩ := PrefixMixLearn.Proper.two_path_implementation
  refine ⟨prog,c,?_⟩
  intro T ht α θ ε δ ha ha' hθ hθ' he he' hd hd' P hp hf
  let x : Instance := ⟨T,α,θ,ε,δ,P,ht,ha,ha',hθ,hθ',he,he',hd,hd',hp,hf⟩
  obtain ⟨halt,f,win,valid,prob⟩ := h x
  refine ⟨halt,?_,?_⟩
  · intro t s hs o ho
    obtain ⟨z,hz,rfl⟩ := valid t s hs o ho
    obtain ⟨y,_,e⟩ := win _ hz
    exact ⟨_,e,(valid_scales x).code_ok z y⟩
  · exact (performance x f win).trans (prob (pass x)).symm.le

lemma TwoPaths.double_ledger {α : ℝ} (ha : 0 < α) (ha' : α < 1/2) :
    2^128 / α^7 + 1 ≤ kappa α ^ (-20 : ℤ) := by
  obtain ⟨hm,h1,h2⟩ := P14Pad.small_ledger ha ha'
  let z := (2:ℝ)^⌈Real.logb 2 (1/ledgerM0 α)⌉
  have hz : 1/ledgerM0 α ≤ z := by
    unfold z
    rw [←Real.rpow_intCast]
    exact (Real.rpow_logb (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1) (by positivity : 0<1/ledgerM0 α)).ge.trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Int.le_ceil _))
  have hu : 1/α ≤ z := (one_div_le_one_div_of_le hm h1).trans hz
  have hv : (2:ℝ)^20 ≤ z := by
    have h := (one_div_le_one_div_of_le hm h2).trans hz
    rw [zpow_neg,zpow_ofNat,one_div,inv_inv] at h;exact h
  have hz' : 0 < z := (by positivity : 0<(2:ℝ)^20).trans_le hv
  have he : kappa α ^ (-20 : ℤ) = z^20 := by
    unfold kappa z;rw [zpow_neg,zpow_neg,inv_zpow,inv_inv,zpow_ofNat]
  have h1u : 1 ≤ 1/α := by rw [le_div_iff₀ ha];linarith
  have h7 : 1 ≤ (1/α)^7 := one_le_pow₀ h1u
  rw [he]
  calc
    2^128/α^7 + 1 = 2^128*(1/α)^7 + 1 := by rw [one_div,inv_pow,div_eq_mul_inv]
    _ ≤ 2^128*(1/α)^7 + 2^128*(1/α)^7 := by
      have : (1:ℝ) * 1 ≤ 2^128*(1/α)^7 := mul_le_mul (by norm_num) h7 zero_le_one (by positivity)
      linarith
    _ = 2^129*(1/α)^7 := by ring
    _ ≤ z^13*z^7 := by
      apply mul_le_mul _ (pow_le_pow_left₀ (by positivity) hu 7) (by positivity) (by positivity)
      refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hv 13)
      rw [←pow_mul];exact pow_le_pow_right₀ (by norm_num) (by decide)
    _ = z^20 := (pow_add z 13 7).symm
end

section
/-! ## Relocating a program behind an input adapter

`comp prog` first rewrites the seven input cells `[T, α, ζ, δ]` into the nine cells
`[T, α, 1, ζ, δ]`, resets its two scratch registers, and then runs `prog` with all jump
targets moved by the length `23` of the adapter. -/
open PrefixMixLearn.Proper
open scoped Classical
namespace AdapterH1

def shiftI : Instr → Instr
  | .jeq a b t => .jeq a b (t + 23)
  | .jle a b t => .jle a b (t + 23)
  | i => i

def pre : Program :=
  [.lit 0 5, .load 1 0, .lit 0 7, .store 0 1,
   .lit 0 6, .load 1 0, .lit 0 8, .store 0 1,
   .lit 0 3, .load 1 0, .lit 0 5, .store 0 1,
   .lit 0 4, .load 1 0, .lit 0 6, .store 0 1,
   .lit 1 1, .lit 0 3, .store 0 1, .lit 0 4, .store 0 1, .lit 0 0, .lit 1 0]

def comp (prog : Program) : Program := pre ++ prog.map shiftI

lemma comp_look (prog : Program) (n : ℕ) : (comp prog)[n + 23]? = (prog[n]?).map shiftI := by
  unfold comp
  rw [List.getElem?_append_right (by simp [pre])]
  simp [pre]

structure Rel (c0 : ℕ) (s s' : MState) : Prop where
  pc : s'.pc = s.pc + 23
  reg : s'.reg = s.reg
  mem : s'.mem = s.mem
  out : s'.out = s.out
  cost : s'.cost ≤ c0 + 6 * s.cost

lemma couple_map {β : Type} (c0 : ℕ) (D : PMF β) (u u' : β → MState)
    (h : ∀ a, Rel c0 (u a) (u' a)) :
    ∃ ν : PMF (MState × MState), ν.map Prod.fst = D.map u ∧ ν.map Prod.snd = D.map u' ∧
      ∀ p ∈ ν.support, Rel c0 p.1 p.2 := by
  refine ⟨D.map (fun a => (u a, u' a)), ?_, ?_, ?_⟩
  · rw [PMF.map_comp]; rfl
  · rw [PMF.map_comp]; rfl
  · intro p hp
    obtain ⟨a, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
    exact h a

lemma couple_pure (c0 : ℕ) (s s' : MState) (h : Rel c0 s s') :
    ∃ ν : PMF (MState × MState), ν.map Prod.fst = PMF.pure s ∧ ν.map Prod.snd = PMF.pure s' ∧
      ∀ p ∈ ν.support, Rel c0 p.1 p.2 := by
  refine ⟨PMF.pure (s, s'), PMF.pure_map _ _, PMF.pure_map _ _, ?_⟩
  intro p hp
  rw [PMF.support_pure, Set.mem_singleton_iff] at hp
  rw [hp]; exact h

lemma cost_ok {c0 c c' : ℕ} (h : c' ≤ c0 + 6 * c) (d : ℕ) : c' + d ≤ c0 + 6 * (c + d) := by omega

lemma bits_shift (t : ℕ) : bits (t + 23) ≤ bits t + 5 := by
  have h : t < 2 ^ Nat.size t := Nat.lt_size_self t
  apply Nat.size_le.mpr
  rw [pow_add]
  have := Nat.two_pow_pos (Nat.size t)
  show t + 23 < 2 ^ Nat.size t * 2 ^ 5
  omega

lemma step_stop (Q : Oracle) (P : Program) (s : MState) (o : List ℕ) (h : s.out = some o) :
    step Q P s = PMF.pure s := by simp only [step, h]

lemma step_stuck (Q : Oracle) (P : Program) (s : MState) (h : s.out = none) (h' : P[s.pc]? = none) :
    step Q P s = PMF.pure { s with cost := s.cost + 1 } := by simp only [step, h, h']

lemma step_some (Q : Oracle) (P : Program) (s : MState) (i : Instr) (h : s.out = none)
    (h' : P[s.pc]? = some i) : step Q P s = stepInstr Q i s := by simp only [step, h, h']

lemma set_rel {c0 : ℕ} {pc cost cost' : ℕ} {reg mem : ℕ → ℕ} {q q' : List (List ℕ)}
    (hc : cost' ≤ c0 + 6 * cost) (d v k : ℕ) :
    Rel c0 (MState.setReg ⟨pc, reg, mem, cost, q, none⟩ d v k)
      (MState.setReg ⟨pc + 23, reg, mem, cost', q', none⟩ d v k) :=
  ⟨by simp only [MState.setReg, MState.tick], rfl, rfl, rfl, cost_ok hc k⟩

lemma branch_rel {c0 : ℕ} {pc cost cost' : ℕ} {reg mem : ℕ → ℕ} {q q' : List (List ℕ)}
    (hc : cost' ≤ c0 + 6 * cost) (c : Prop) [Decidable c] (a b t : ℕ) :
    Rel c0 (MState.branch ⟨pc, reg, mem, cost, q, none⟩ c a b t)
      (MState.branch ⟨pc + 23, reg, mem, cost', q', none⟩ c a b (t + 23)) := by
  refine ⟨?_, rfl, rfl, rfl, ?_⟩
  · simp only [MState.branch]; split <;> omega
  · simp only [MState.branch]
    have := bits_shift t
    omega

lemma step_couple (Q : Oracle) (prog : Program) (c0 : ℕ) (s s' : MState) (h : Rel c0 s s') :
    ∃ ν : PMF (MState × MState), ν.map Prod.fst = step Q prog s ∧
      ν.map Prod.snd = step Q (comp prog) s' ∧ ∀ p ∈ ν.support, Rel c0 p.1 p.2 := by
  obtain ⟨pc, reg, mem, cost, q, out⟩ := s
  obtain ⟨pc', reg', mem', cost', q', out'⟩ := s'
  obtain ⟨h1, h2, h3, h4, hc⟩ := h
  simp only at h1 h2 h3 h4 hc
  subst h1 h2 h3 h4
  cases out' with
  | some o =>
    rw [step_stop _ _ _ o rfl, step_stop _ _ _ o rfl]
    exact couple_pure c0 _ _ ⟨rfl, rfl, rfl, rfl, hc⟩
  | none =>
    have look := comp_look prog pc
    cases e : prog[pc]? with
    | none =>
      rw [e] at look
      rw [step_stuck _ _ _ rfl e, step_stuck _ _ _ rfl look]
      exact couple_pure c0 _ _ ⟨rfl, rfl, rfl, rfl, cost_ok hc 1⟩
    | some i =>
      rw [e] at look
      rw [step_some _ _ _ i rfl e, step_some _ _ _ (shiftI i) rfl look]
      cases i with
      | coin d => exact couple_map c0 _ _ _ (fun a => set_rel hc _ _ _)
      | query d a l =>
        exact couple_map c0 _ _ _ (fun r =>
          ⟨by simp only [MState.tick], rfl, rfl, rfl, cost_ok hc _⟩)
      | store a b =>
        exact couple_pure c0 _ _
          ⟨by simp only [MState.tick], rfl, rfl, rfl, cost_ok hc _⟩
      | halt a l => exact couple_pure c0 _ _ ⟨rfl, rfl, rfl, rfl, cost_ok hc _⟩
      | jeq a b t => exact couple_pure c0 _ _ (branch_rel hc _ a b t)
      | jle a b t => exact couple_pure c0 _ _ (branch_rel hc _ a b t)
      | _ => exact couple_pure c0 _ _ (set_rel hc _ _ _)

lemma run_couple (Q : Oracle) (prog : Program) (inp inp' : List ℕ) (c0 : ℕ) (s0 : MState)
    (h0 : runLaw (comp prog) Q inp' 23 = PMF.pure s0) (hr : Rel c0 (initState inp) s0) (t : ℕ) :
    ∃ ν : PMF (MState × MState), ν.map Prod.fst = runLaw prog Q inp t ∧
      ν.map Prod.snd = runLaw (comp prog) Q inp' (23 + t) ∧ ∀ p ∈ ν.support, Rel c0 p.1 p.2 := by
  induction t with
  | zero =>
    rw [Nat.add_zero, h0]
    exact couple_pure c0 _ _ hr
  | succ t ih =>
    obtain ⟨ν, e1, e2, hs⟩ := ih
    let F : MState × MState → PMF (MState × MState) := fun p =>
      if h : Rel c0 p.1 p.2 then (step_couple Q prog c0 p.1 p.2 h).choose else PMF.pure p
    have hF : ∀ p, Rel c0 p.1 p.2 → (F p).map Prod.fst = step Q prog p.1 ∧
        (F p).map Prod.snd = step Q (comp prog) p.2 ∧ ∀ r ∈ (F p).support, Rel c0 r.1 r.2 := by
      intro p hp
      simp only [F, dif_pos hp]
      exact (step_couple Q prog c0 p.1 p.2 hp).choose_spec
    have cong : ∀ {β : Type} (f g : MState × MState → PMF β), (∀ p ∈ ν.support, f p = g p) →
        ν.bind f = ν.bind g := by
      intro β f g hfg
      ext b
      rw [PMF.bind_apply, PMF.bind_apply]
      refine tsum_congr fun p => ?_
      by_cases hp : p ∈ ν.support
      · rw [hfg p hp]
      · rw [PMF.mem_support_iff, not_not] at hp
        rw [hp, zero_mul, zero_mul]
    refine ⟨ν.bind F, ?_, ?_, ?_⟩
    · rw [PMF.map_bind, cong _ (fun p => step Q prog p.1) (fun p hp => (hF p (hs p hp)).1),
        runLaw, ← e1, PMF.bind_map]
      rfl
    · rw [PMF.map_bind, cong _ (fun p => step Q (comp prog) p.2)
        (fun p hp => (hF p (hs p hp)).2.1), ← Nat.add_assoc, runLaw, ← e2, PMF.bind_map]
      rfl
    · intro r hr'
      obtain ⟨p, hp, hpr⟩ := (PMF.mem_support_bind_iff _ _ _).mp hr'
      exact (hF p (hs p hp)).2.2 r hpr

/-! ### Monotonicity along a run -/

lemma step_cost (Q : Oracle) (P : Program) (s s1 : MState) (h : s1 ∈ (step Q P s).support) :
    s.cost ≤ s1.cost := by
  cases ho : s.out with
  | some o =>
    rw [step_stop _ _ _ o ho, PMF.support_pure, Set.mem_singleton_iff] at h
    rw [h]
  | none =>
    cases e : P[s.pc]? with
    | none =>
      rw [step_stuck _ _ _ ho e, PMF.support_pure, Set.mem_singleton_iff] at h
      rw [h]; exact Nat.le_succ _
    | some i =>
      rw [step_some _ _ _ i ho e] at h
      cases i with
      | coin d =>
        obtain ⟨a, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
        exact Nat.le_add_right _ _
      | query d a l =>
        obtain ⟨a, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
        exact Nat.le_add_right _ _
      | _ =>
        simp only [stepInstr, PMF.support_pure, Set.mem_singleton_iff] at h
        rw [h]; exact Nat.le_add_right _ _

lemma run_later (Q : Oracle) (P : Program) (inp : List ℕ) (t n : ℕ) (s : MState)
    (h : s ∈ (runLaw P Q inp t).support) :
    ∃ s1 ∈ (runLaw P Q inp (t + n)).support, s.cost ≤ s1.cost ∧
      ∀ o, s.out = some o → s1.out = some o := by
  induction n with
  | zero => exact ⟨s, h, le_rfl, fun _ e => e⟩
  | succ n ih =>
    obtain ⟨s1, h1, c1, o1⟩ := ih
    obtain ⟨s2, h2⟩ := (step Q P s1).support_nonempty
    refine ⟨s2, (PMF.mem_support_bind_iff _ _ _).mpr ⟨s1, h1, h2⟩, c1.trans (step_cost Q P s1 s2 h2), ?_⟩
    intro o ho
    have e := o1 o ho
    rw [step_stop _ _ _ o e, PMF.support_pure, Set.mem_singleton_iff] at h2
    rw [h2]; exact e

/-! ### Running the adapter -/

def St (pc r0 r1 : ℕ) (m : ℕ → ℕ) (c : ℕ) : MState :=
  ⟨pc, fun n => if n = 0 then r0 else if n = 1 then r1 else 0, m, c, [], none⟩

lemma small_bits {v : ℕ} (h : v < 16) : bits v ≤ 4 := Nat.size_le.mpr h

variable {P : Program} {Q : Oracle} {inp : List ℕ} {t pc r0 r1 c : ℕ} {m : ℕ → ℕ}

lemma adv {s s' : MState} {i : Instr} (h : runLaw P Q inp t = PMF.pure s) (ho : s.out = none)
    (hi : P[s.pc]? = some i) (hs : stepInstr Q i s = PMF.pure s') :
    runLaw P Q inp (t + 1) = PMF.pure s' := by
  rw [runLaw, h, PMF.pure_bind, step_some _ _ _ i ho hi, hs]

lemma adv_lit0 (v : ℕ) (h : runLaw P Q inp t = PMF.pure (St pc r0 r1 m c))
    (hi : P[pc]? = some (.lit 0 v)) (hv : v < 16) :
    ∃ c' ≤ c + 10, runLaw P Q inp (t + 1) = PMF.pure (St (pc + 1) v r1 m c') := by
  refine ⟨c + (1 + bits 0 + bits v), ?_, adv h rfl hi ?_⟩
  · have := small_bits hv
    have := small_bits (show 0 < 16 by decide)
    omega
  · simp only [stepInstr, MState.setReg, MState.tick, St]
    congr 2
    funext n
    by_cases h0 : n = 0
    · subst h0; simp
    · simp [Function.update, h0]

lemma adv_lit1 (v : ℕ) (h : runLaw P Q inp t = PMF.pure (St pc r0 r1 m c))
    (hi : P[pc]? = some (.lit 1 v)) (hv : v < 16) :
    ∃ c' ≤ c + 10, runLaw P Q inp (t + 1) = PMF.pure (St (pc + 1) r0 v m c') := by
  refine ⟨c + (1 + bits 1 + bits v), ?_, adv h rfl hi ?_⟩
  · have := small_bits hv
    have := small_bits (show 1 < 16 by decide)
    omega
  · simp only [stepInstr, MState.setReg, MState.tick, St]
    congr 2
    funext n
    by_cases h0 : n = 1
    · subst h0; simp
    · simp [Function.update, h0]

lemma adv_load (h : runLaw P Q inp t = PMF.pure (St pc r0 r1 m c))
    (hi : P[pc]? = some (.load 1 0)) (hv : r0 < 16) :
    ∃ c' ≤ c + 15 + bits (m r0), runLaw P Q inp (t + 1) = PMF.pure (St (pc + 1) r0 (m r0) m c') := by
  refine ⟨c + (1 + bits 1 + bits 0 + bits r0 + bits (m r0)), ?_, adv h rfl hi ?_⟩
  · have := small_bits hv
    have := small_bits (show 1 < 16 by decide)
    have := small_bits (show 0 < 16 by decide)
    omega
  · simp only [stepInstr, MState.setReg, MState.tick, St, if_true]
    congr 2
    funext n
    by_cases h0 : n = 1
    · subst h0; simp
    · simp [Function.update, h0]

lemma adv_store (h : runLaw P Q inp t = PMF.pure (St pc r0 r1 m c))
    (hi : P[pc]? = some (.store 0 1)) (hv : r0 < 16) :
    ∃ c' ≤ c + 15 + bits r1,
      runLaw P Q inp (t + 1) = PMF.pure (St (pc + 1) r0 r1 (Function.update m r0 r1) c') := by
  refine ⟨c + (1 + bits 0 + bits 1 + bits r0 + bits r1), ?_, adv h rfl hi ?_⟩
  · have := small_bits hv
    have := small_bits (show 1 < 16 by decide)
    have := small_bits (show 0 < 16 by decide)
    omega
  · simp [stepInstr, MState.tick, St]

/-- Four instructions copying cell `i` to cell `j`. -/
lemma adv_copy (i j : ℕ) (h : runLaw P Q inp t = PMF.pure (St pc r0 r1 m c))
    (h1 : P[pc]? = some (.lit 0 i)) (h2 : P[pc + 1]? = some (.load 1 0))
    (h3 : P[pc + 2]? = some (.lit 0 j)) (h4 : P[pc + 3]? = some (.store 0 1))
    (hi : i < 16) (hj : j < 16) :
    ∃ c' ≤ c + 50 + 2 * bits (m i),
      runLaw P Q inp (t + 4) = PMF.pure (St (pc + 4) j (m i) (Function.update m j (m i)) c') := by
  obtain ⟨c1, b1, e1⟩ := adv_lit0 i h h1 hi
  obtain ⟨c2, b2, e2⟩ := adv_load e1 h2 hi
  obtain ⟨c3, b3, e3⟩ := adv_lit0 j e2 h3 hj
  obtain ⟨c4, b4, e4⟩ := adv_store e3 h4 hj
  exact ⟨c4, by omega, e4⟩

lemma pre_run (prog : Program) (Q : Oracle) (inp : List ℕ) (m : ℕ → ℕ)
    (hm : m = fun i => inp.getD i 0) :
    ∃ c' ≤ 300 + 2 * (bits (m 3) + bits (m 4) + bits (m 5) + bits (m 6)),
      runLaw (comp prog) Q inp 23 = PMF.pure (St 23 0 0
        (Function.update (Function.update (Function.update (Function.update (Function.update
          (Function.update m 7 (m 5)) 8 (m 6)) 5 (m 3)) 6 (m 4)) 3 1) 4 1) c') := by
  have h0 : runLaw (comp prog) Q inp 0 = PMF.pure (St 0 0 0 m 0) := by
    rw [runLaw, hm]
    congr 1
    simp only [initState, St]
    congr 1
    funext n
    split <;> simp
  obtain ⟨c1, b1, e1⟩ := adv_copy 5 7 h0 rfl rfl rfl rfl (by decide) (by decide)
  obtain ⟨c2, b2, e2⟩ := adv_copy 6 8 e1 rfl rfl rfl rfl (by decide) (by decide)
  obtain ⟨c3, b3, e3⟩ := adv_copy 3 5 e2 rfl rfl rfl rfl (by decide) (by decide)
  obtain ⟨c4, b4, e4⟩ := adv_copy 4 6 e3 rfl rfl rfl rfl (by decide) (by decide)
  obtain ⟨c5, b5, e5⟩ := adv_lit1 1 e4 rfl (by decide)
  obtain ⟨c6, b6, e6⟩ := adv_lit0 3 e5 rfl (by decide)
  obtain ⟨c7, b7, e7⟩ := adv_store e6 rfl (by decide)
  obtain ⟨c8, b8, e8⟩ := adv_lit0 4 e7 rfl (by decide)
  obtain ⟨c9, b9, e9⟩ := adv_store e8 rfl (by decide)
  obtain ⟨c10, b10, e10⟩ := adv_lit0 0 e9 rfl (by decide)
  obtain ⟨c11, b11, e11⟩ := adv_lit1 0 e10 rfl (by decide)
  have k1 : bits (1 : ℕ) ≤ 4 := small_bits (by decide)
  simp only [Function.update_of_ne (show (6 : ℕ) ≠ 7 by decide),
    Function.update_of_ne (show (3 : ℕ) ≠ 7 by decide), Function.update_of_ne (show (3 : ℕ) ≠ 8 by decide),
    Function.update_of_ne (show (4 : ℕ) ≠ 7 by decide), Function.update_of_ne (show (4 : ℕ) ≠ 8 by decide),
    Function.update_of_ne (show (4 : ℕ) ≠ 5 by decide)] at b2 b3 b4 e11
  exact ⟨c11, by omega, e11⟩

end AdapterH1
end

section
open PrefixMixLearn.Proper
open scoped Classical
namespace AdapterH1

lemma gen_mem (T : ℕ) (α ζ δ : ℚ) (m : ℕ → ℕ) (hm : m = fun i => (generatorInput T α ζ δ).getD i 0) :
    Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update m 7 (m 5)) 8 (m 6)) 5 (m 3)) 6 (m 4)) 3 1) 4 1 =
    fun i => (learnerInput T α 1 ζ δ).getD i 0 := by
  subst hm
  funext i
  have e1 : generatorInput T α ζ δ =
      [T, α.num.toNat, α.den, ζ.num.toNat, ζ.den, δ.num.toNat, δ.den] := rfl
  have e2 : learnerInput T α 1 ζ δ =
      [T, α.num.toNat, α.den, 1, 1, ζ.num.toNat, ζ.den, δ.num.toNat, δ.den] := rfl
  rw [e1, e2]
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | i
  all_goals simp [Function.update]

lemma enc_learner (T : ℕ) (α ζ δ : ℚ) :
    encLen (learnerInput T α 1 ζ δ) = encLen (generatorInput T α ζ δ) + 4 := by
  have e1 : generatorInput T α ζ δ =
      [T, α.num.toNat, α.den, ζ.num.toNat, ζ.den, δ.num.toNat, δ.den] := rfl
  have e2 : learnerInput T α 1 ζ δ =
      [T, α.num.toNat, α.den, 1, 1, ζ.num.toNat, ζ.den, δ.num.toNat, δ.den] := rfl
  have h : bits 1 = 1 := Nat.size_one
  rw [e1, e2]
  simp only [encLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h]
  omega

lemma adapter_start (prog : Program) (Q : Oracle) (T : ℕ) (α ζ δ : ℚ) :
    ∃ s0, runLaw (comp prog) Q (generatorInput T α ζ δ) 23 = PMF.pure s0 ∧
      Rel (300 + 2 * encLen (generatorInput T α ζ δ)) (initState (learnerInput T α 1 ζ δ)) s0 := by
  obtain ⟨c, hc, e⟩ := pre_run prog Q (generatorInput T α ζ δ) _ rfl
  rw [gen_mem T α ζ δ _ rfl] at e
  refine ⟨_, e, ?_, ?_, rfl, rfl, ?_⟩
  · simp only [St, initState]
  · funext n
    simp only [St, initState]
    split <;> simp
  · refine le_trans hc (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 ?_) _) (Nat.le_add_right _ _))
    have e1 : generatorInput T α ζ δ =
        [T, α.num.toNat, α.den, ζ.num.toNat, ζ.den, δ.num.toNat, δ.den] := rfl
    rw [e1]
    simp only [encLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    show bits ζ.num.toNat + bits ζ.den + bits δ.num.toNat + bits δ.den ≤ _
    omega

lemma outer_le_one (p : PMF MState) (S : Set MState) : p.toOuterMeasure S ≤ 1 := by
  rw [PMF.toOuterMeasure_apply]
  refine le_trans (ENNReal.tsum_le_tsum fun a => ?_) (le_of_eq p.tsum_coe)
  exact Set.indicator_le_self' (fun _ _ => zero_le) a

/-- Everything the adapter preserves, for one input. -/
theorem adapter (prog : Program) (Q : Oracle) (T : ℕ) (α ζ δ : ℚ) (B0 B : ℝ)
    (h : HaltsWithin prog Q (learnerInput T α 1 ζ δ) B0)
    (hB : 300 + 2 * (encLen (generatorInput T α ζ δ) : ℝ) + 6 * B0 ≤ B) :
    HaltsWithin (comp prog) Q (generatorInput T α ζ δ) B ∧
    (∀ form, OutputsSatisfy prog Q (learnerInput T α 1 ζ δ) form →
      OutputsSatisfy (comp prog) Q (generatorInput T α ζ δ) form) ∧
    ∀ E E' : List ℕ → Prop, (∀ o, E o → E' o) → outProb prog Q (learnerInput T α 1 ζ δ) E ≤
      outProb (comp prog) Q (generatorInput T α ζ δ) E' := by
  obtain ⟨s0, e0, r0⟩ := adapter_start prog Q T α ζ δ
  have cpl := run_couple Q prog (learnerInput T α 1 ζ δ) (generatorInput T α ζ δ) _ s0 e0 r0
  have part : ∀ t, ∀ s' ∈ (runLaw (comp prog) Q (generatorInput T α ζ δ) (23 + t)).support,
      ∃ s ∈ (runLaw prog Q (learnerInput T α 1 ζ δ) t).support,
        Rel (300 + 2 * encLen (generatorInput T α ζ δ)) s s' := by
    intro t s' hs'
    obtain ⟨ν, e1, e2, hs⟩ := cpl t
    rw [← e2] at hs'
    obtain ⟨p, hp, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs'
    exact ⟨p.1, e1 ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨p, hp, rfl⟩, hs p hp⟩
  have hn : 0 ≤ B0 := by
    obtain ⟨s, hs⟩ := (runLaw prog Q (learnerInput T α 1 ζ δ) 0).support_nonempty
    exact (Nat.cast_nonneg _).trans (h 0 s hs).1
  have hl : (0 : ℝ) ≤ (encLen (generatorInput T α ζ δ) : ℝ) := Nat.cast_nonneg _
  refine ⟨?_, ?_, ?_⟩
  · intro t s hs
    have cost_all : ∀ t, ∀ s ∈ (runLaw (comp prog) Q (generatorInput T α ζ δ) (23 + t)).support,
        (s.cost : ℝ) ≤ B := by
      intro t s hs
      obtain ⟨s1, h1, r⟩ := part t s hs
      have a := (h t s1 h1).1
      have b : (s.cost : ℝ) ≤ 300 + 2 * (encLen (generatorInput T α ζ δ) : ℝ) + 6 * (s1.cost : ℝ) := by
        exact_mod_cast r.cost
      linarith
    constructor
    · obtain ⟨s1, h1, c1, _⟩ := run_later Q (comp prog) _ t 23 s hs
      rw [Nat.add_comm] at h1
      exact le_trans (by exact_mod_cast c1) (cost_all t s1 h1)
    · intro ht
      have h23 : (23 : ℝ) ≤ t := by linarith
      have h23' : 23 ≤ t := by exact_mod_cast h23
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h23'
      obtain ⟨s1, h1, r⟩ := part n s hs
      rw [r.out]
      refine (h n s1 h1).2 ?_
      push_cast at ht
      linarith
  · intro form hf t s hs o ho
    obtain ⟨s1, h1, _, o1⟩ := run_later Q (comp prog) _ t 23 s hs
    rw [Nat.add_comm] at h1
    obtain ⟨s2, h2, r⟩ := part t s1 h1
    exact hf t s2 h2 o (r.out ▸ o1 o ho)
  · intro E E' hE
    unfold outProb
    refine ENNReal.toReal_mono ?_ ?_
    · exact ne_top_of_le_ne_top ENNReal.one_ne_top (iSup_le fun t => outer_le_one _ _)
    · refine iSup_le fun t => ?_
      refine le_trans ?_ (le_iSup _ (23 + t))
      obtain ⟨ν, e1, e2, hs⟩ := cpl t
      rw [← e1, ← e2, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
      refine PMF.toOuterMeasure_mono _ ?_
      rintro p ⟨⟨o, ho, he⟩, hp⟩
      exact ⟨o, (hs p hp).out.trans ho, hE o he⟩

/-! ### Absorbing `⌈1/α⌉` into the exponent -/

lemma budget (N A c L : ℕ) (hN : 4 ≤ N) (hL : L ≤ N) :
    300 + 2 * L + 6 * (N + A + 5) ^ c ≤ N ^ ((A + 6) * c + 5) := by
  have h1 : N + A + 5 ≤ N ^ (A + 6) := by
    have h2 : A + 5 < 2 ^ (A + 5) := Nat.lt_two_pow_self
    have h3 : 2 ^ (A + 5) ≤ N ^ (A + 5) := Nat.pow_le_pow_left (by omega) _
    have h4 : A + 6 ≤ N ^ (A + 5) := by omega
    calc N + A + 5 ≤ N * (A + 6) := by nlinarith
      _ ≤ N * N ^ (A + 5) := Nat.mul_le_mul_left _ h4
      _ = N ^ (A + 6) := by rw [← pow_succ']
  have h5 : (N + A + 5) ^ c ≤ N ^ ((A + 6) * c) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left h1 c
  have h6 : 1 ≤ N ^ ((A + 6) * c) := Nat.one_le_pow _ _ (by omega)
  have h7 : 306 + 2 * N ≤ N ^ 5 := by
    have : 4 ^ 4 ≤ N ^ 4 := Nat.pow_le_pow_left hN 4
    calc 306 + 2 * N ≤ 4 ^ 4 * N := by omega
      _ ≤ N ^ 4 * N := Nat.mul_le_mul_right _ this
      _ = N ^ 5 := by rw [← pow_succ]
  rw [pow_add]
  calc 300 + 2 * L + 6 * (N + A + 5) ^ c
      ≤ 300 + 2 * N + 6 * N ^ ((A + 6) * c) := by omega
    _ ≤ (306 + 2 * N) * N ^ ((A + 6) * c) := by nlinarith
    _ ≤ N ^ 5 * N ^ ((A + 6) * c) := Nat.mul_le_mul_right _ h7
    _ = _ := Nat.mul_comm _ _

lemma single {T : ℕ} (M : MixCode T) : encMix M = encMixList [M] := by simp [encMixList]

end AdapterH1
end

open PrefixMixLearn.Proper AdapterH1
open scoped Classical

theorem solution :
    ∃ prog : Program, ∀ α : ℚ, 0 < α → α < 1 / 2 → ∃ c : ℕ,
      ∀ (T : ℕ), 1 ≤ T → ∀ (ζ δ : ℚ), 0 < ζ → ζ ≤ 1 → 0 < δ → δ < 1 →
      ∀ (P : Cube T → ℝ), IsLaw P → FullSupport P →
        HaltsWithin prog (condOracle P) (generatorInput T α ζ δ)
          (((T + ⌈1 / ζ⌉₊ + ⌈Real.log (1 / (δ : ℝ))⌉₊ +
            encLen (generatorInput T α ζ δ) + 2 : ℕ) : ℝ) ^ c) ∧
        OutputsSatisfy prog (condOracle P) (generatorInput T α ζ δ)
          (fun o => ∃ L : List (MixCode T), L ≠ [] ∧ o = encMixList L ∧
            ∀ c ∈ L, IsProperMixCode α c) ∧
        (OPT2 α P ≤ ζ →
          1 - (δ : ℝ) ≤ outProb prog (condOracle P) (generatorInput T α ζ δ)
            (fun o => ∃ L : List (MixCode T), o = encMixList L ∧
              ∃ c ∈ L, tv P (mixOfCode c) ≤ Cgen α * ζ)) := by
  obtain ⟨prog, c, h⟩ := TwoPaths.explicit_learner
  refine ⟨comp prog, fun α ha ha' => ⟨(⌈1 / α⌉₊ + 6) * c + 5, ?_⟩⟩
  intro T hT ζ δ hz hz' hd hd' P hP hf
  obtain ⟨halt, form, prob⟩ := h T hT α 1 ζ δ ha ha' one_pos le_rfl hz hz' hd hd' P hP hf
  obtain ⟨a1, a2, a3⟩ := adapter prog (condOracle P) T α ζ δ _
    (((T + ⌈1 / ζ⌉₊ + ⌈Real.log (1 / (δ : ℝ))⌉₊ + encLen (generatorInput T α ζ δ) + 2 : ℕ) : ℝ) ^
      ((⌈1 / α⌉₊ + 6) * c + 5)) halt (by
      have hc : ⌈1 / (1 : ℚ)⌉₊ = 1 := by simp
      have hz1 : 1 ≤ ⌈1 / ζ⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
      have b := budget (T + ⌈1 / ζ⌉₊ + ⌈Real.log (1 / (δ : ℝ))⌉₊ + encLen (generatorInput T α ζ δ) + 2)
        ⌈1 / α⌉₊ c (encLen (generatorInput T α ζ δ)) (by omega) (by omega)
      rw [hc, enc_learner, show T + ⌈1 / α⌉₊ + 1 + ⌈1 / ζ⌉₊ + ⌈Real.log (1 / (δ : ℝ))⌉₊ +
          (encLen (generatorInput T α ζ δ) + 4) + 2 =
          T + ⌈1 / ζ⌉₊ + ⌈Real.log (1 / (δ : ℝ))⌉₊ + encLen (generatorInput T α ζ δ) + 2 +
            ⌈1 / α⌉₊ + 5 by omega]
      exact_mod_cast b)
  refine ⟨a1, ?_, ?_⟩
  · refine a2 _ (fun t s hs o ho => ?_)
    obtain ⟨M, rfl, hM⟩ := form t s hs o ho
    exact ⟨[M], by simp, single M, by simpa using hM⟩
  · intro hopt
    refine prob.trans (a3 _ _ ?_)
    rintro o ⟨M, rfl, hM⟩
    refine ⟨[M], single M, M, by simp, hM.trans ?_⟩
    have ha0 : (0 : ℝ) < α := by exact_mod_cast ha
    have ha1 : (α : ℝ) < 1 / 2 := by simpa using (Rat.cast_lt (K := ℝ)).mpr ha'
    have hz0 : (0 : ℝ) ≤ ζ := by exact_mod_cast hz.le
    calc 2 ^ 128 / (α : ℝ) ^ 7 * OPT2 α P + ζ
        ≤ 2 ^ 128 / (α : ℝ) ^ 7 * ζ + ζ := by
          have : (0 : ℝ) ≤ 2 ^ 128 / (α : ℝ) ^ 7 := by positivity
          exact add_le_add (mul_le_mul_of_nonneg_left hopt this) le_rfl
      _ = (2 ^ 128 / (α : ℝ) ^ 7 + 1) * ζ := by ring
      _ ≤ Cgen α * ζ := mul_le_mul_of_nonneg_right (TwoPaths.double_ledger ha0 ha1) hz0
