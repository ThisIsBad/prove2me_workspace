import Mathlib
import Definitions.Def_QiOPoQ_IsObfCorrect
import Definitions.Def_QiOPoQ_IsQiOClassical
import Definitions.Def_QiOPoQ_IsDecider
import Definitions.Def_QiOPoQ_IsPadding
import Definitions.Def_QiOPoQ_IsAdmissibleRounds
import Definitions.Def_QiOPoQ_IsTwoMsgPoQ
import Definitions.Def_QiOPoQ_IsPubliclyVerifiable
import Definitions.Def_QiOPoQ_fig6Challenge
import Definitions.Def_QiOPoQ_fig6Prove
import Definitions.Def_QiOPoQ_fig6Verify
set_option autoImplicit false
open QAlgorithms.Complexity

section Part1
open QAlgorithms.Complexity QAdvFew.PoQOracle QiOPoQ

namespace Ha5

/-! ### tuple codes -/

def encBits (u : Str) : Str := u.flatMap (fun b => [true, b])

lemma tup_cons (u : Str) (l : List Str) : tup (u :: l) = encBits u ++ [false, false] ++ tup l := by
  simp [tup, encBits, List.flatMap_cons]

lemma encBits_cancel : ∀ (u u' : Str) (s s' : Str),
    encBits u ++ [false, false] ++ s = encBits u' ++ [false, false] ++ s' → u = u' ∧ s = s'
  | [], [], s, s', h => by simpa [encBits] using h
  | [], b :: u', s, s', h => by simp [encBits] at h
  | b :: u, [], s, s', h => by simp [encBits] at h
  | b :: u, b' :: u', s, s', h => by
      simp only [encBits, List.flatMap_cons, List.cons_append, List.nil_append,
        List.cons.injEq, true_and] at h
      obtain ⟨hb, h⟩ := h
      have := encBits_cancel u u' s s' (by simpa [encBits, List.append_assoc] using h)
      exact ⟨by rw [hb, this.1], this.2⟩

lemma tup_injective : Function.Injective tup := by
  intro l l' h
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil => rfl
    | cons u l' => rw [tup_cons] at h; simp [tup] at h
  | cons u l ih =>
    cases l' with
    | nil => rw [tup_cons] at h; simp [tup] at h
    | cons u' l' =>
      rw [tup_cons, tup_cons] at h
      obtain ⟨h1, h2⟩ := encBits_cancel _ _ _ _ h
      rw [h1, ih h2]

lemma untuple_tup (l : List Str) : untuple (tup l) = some l := by
  unfold untuple
  have h : ∃ l', tup l' = tup l := ⟨l, rfl⟩
  rw [dif_pos h]
  congr 1
  exact tup_injective h.choose_spec

lemma tup_length (l : List Str) : (tup l).length = 2 * (l.map List.length).sum + 2 * l.length := by
  induction l with
  | nil => simp [tup]
  | cons u l ih =>
    rw [tup_cons]
    have : (encBits u).length = 2 * u.length := by
      unfold encBits; induction u with
      | nil => simp
      | cons b u ihu => simp [List.flatMap_cons] at ihu ⊢; omega
    simp only [List.length_append, this, ih, List.map_cons, List.sum_cons, List.length_cons]
    simp; ring

/-! ### averages over coins -/

lemma avgCoins_add (a m : ℕ) (g : Str → ℝ) :
    avgCoins (a + m) g = avgCoins a (fun r1 => avgCoins m (fun r2 => g (r1 ++ r2))) := by
  unfold avgCoins
  rw [← (Fin.appendEquiv a m).sum_comp, Fintype.sum_prod_type]
  have : ∀ x : Fin a → Bool, ∀ y : Fin m → Bool,
      g (List.ofFn ((Fin.appendEquiv a m) (x, y))) = g (List.ofFn x ++ List.ofFn y) := by
    intro x y; simp [Fin.appendEquiv]
  simp_rw [this]
  rw [← Finset.sum_div, div_div, pow_add, mul_comm ((2:ℝ) ^ a)]

lemma avgCoins_congr (m : ℕ) (g g' : Str → ℝ) (h : ∀ r : Str, r.length = m → g r = g' r) :
    avgCoins m g = avgCoins m g' := by
  unfold avgCoins
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  exact h _ (List.length_ofFn)

lemma avgCoins_const (m : ℕ) (c : ℝ) : avgCoins m (fun _ => c) = c := by
  unfold avgCoins
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool]

lemma avgCoins_window (m a k : ℕ) (h : a + k ≤ m) (φ : Str → ℝ) :
    avgCoins m (fun r => φ ((r.drop a).take k)) = avgCoins k φ := by
  obtain ⟨rest, rfl⟩ : ∃ rest, m = a + (k + rest) := ⟨m - a - k, by omega⟩
  rw [avgCoins_add]
  rw [avgCoins_congr a _ (fun _ => avgCoins k φ)]
  · exact avgCoins_const _ _
  intro r1 hr1
  rw [avgCoins_add]
  apply avgCoins_congr
  intro r2 hr2
  rw [avgCoins_congr rest _ (fun _ => φ r2)]
  · exact avgCoins_const _ _
  intro r3 _
  rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega)]
  simp only [List.nil_append]
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

lemma avgCoins_mono (m : ℕ) (g g' : Str → ℝ) (h : ∀ r : Str, r.length = m → g r ≤ g' r) :
    avgCoins m g ≤ avgCoins m g' := by
  unfold avgCoins
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro r _
  exact h _ List.length_ofFn

lemma avgCoins_nonneg (m : ℕ) (g : Str → ℝ) (h : ∀ r : Str, r.length = m → 0 ≤ g r) :
    0 ≤ avgCoins m g := by
  have := avgCoins_mono m (fun _ => 0) g h
  rwa [avgCoins_const] at this

lemma avgCoins_add_fun (m : ℕ) (g g' : Str → ℝ) :
    avgCoins m (fun r => g r + g' r) = avgCoins m g + avgCoins m g' := by
  unfold avgCoins
  rw [Finset.sum_add_distrib, add_div]

lemma avgCoins_sub_const (m : ℕ) (g : Str → ℝ) (c : ℝ) :
    avgCoins m (fun r => c - g r) = c - avgCoins m g := by
  unfold avgCoins
  rw [Finset.sum_sub_distrib, sub_div]
  congr 1
  have := avgCoins_const m c
  unfold avgCoins at this
  exact this

lemma avgCoins_sum (m : ℕ) {ι : Type} (s : Finset ι) (g : ι → Str → ℝ) :
    avgCoins m (fun r => ∑ i ∈ s, g i r) = ∑ i ∈ s, avgCoins m (g i) := by
  unfold avgCoins
  rw [Finset.sum_comm, Finset.sum_div]

/-! ### output length of polynomial-time functions -/

open Turing

section TMLen
variable {K : Type} [DecidableEq K] [Fintype K] {Γ : K → Type} {Λ σ : Type}

def pushes : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => pushes q + 1
  | .peek _ _ q => pushes q
  | .pop _ _ q => pushes q
  | .load _ q => pushes q
  | .branch _ q₁ q₂ => max (pushes q₁) (pushes q₂)
  | .goto _ => 0
  | .halt => 0

def stkSize (S : ∀ k, List (Γ k)) : ℕ := ∑ k, (S k).length

lemma stkSize_update (S : ∀ k, List (Γ k)) (k : K) (L : List (Γ k)) :
    stkSize (Function.update S k L) + (S k).length = stkSize S + L.length := by
  unfold stkSize
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  simp only [Function.update_self]
  have : ∑ x ∈ Finset.univ.erase k, (Function.update S k L x).length =
      ∑ x ∈ Finset.univ.erase k, (S x).length := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [this]; ring

lemma stepAux_size (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    stkSize (TM2.stepAux q v S).stk ≤ stkSize S + pushes q := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [TM2.stepAux, pushes]
    have := ih v (Function.update S k (f v :: S k))
    have h2 := stkSize_update S k (f v :: S k)
    simp only [List.length_cons] at h2
    omega
  | peek k f q ih => simp only [TM2.stepAux, pushes]; exact ih _ _
  | pop k f q ih =>
    simp only [TM2.stepAux, pushes]
    have := ih (f v (S k).head?) (Function.update S k (S k).tail)
    have h2 := stkSize_update S k (S k).tail
    have h3 : (S k).tail.length ≤ (S k).length := by simp
    omega
  | load a q ih => simp only [TM2.stepAux, pushes]; exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, pushes]
    cases f v
    · have := ih₂ v S; simp only [cond_false]; omega
    · have := ih₁ v S; simp only [cond_true]; omega
  | goto f => simp [TM2.stepAux, pushes]
  | halt => simp [TM2.stepAux, pushes]

lemma iter_none (f : TM2.Cfg Γ Λ σ → Option (TM2.Cfg Γ Λ σ)) (s : ℕ) :
    (flip Option.bind f)^[s] none = none :=
  Function.iterate_fixed (by rfl) s

lemma iter_size (M : Λ → TM2.Stmt Γ Λ σ) (c : ℕ) (hc : ∀ l, pushes (M l) ≤ c) :
    ∀ (s : ℕ) (cfg cfg' : TM2.Cfg Γ Λ σ),
      (flip Option.bind (TM2.step M))^[s] (some cfg) = some cfg' →
        stkSize cfg'.stk ≤ stkSize cfg.stk + s * c
  | 0, cfg, cfg', h => by
    simp only [Function.iterate_zero, id, Option.some.injEq] at h
    subst h; simp
  | s + 1, cfg, cfg', h => by
    rw [Function.iterate_succ_apply] at h
    rcases cfg with ⟨_ | l, v, S⟩
    · simp only [flip, Option.bind_some, TM2.step] at h
      rw [iter_none] at h; exact absurd h (by simp)
    · simp only [flip, Option.bind_some, TM2.step] at h
      have h1 := iter_size M c hc s _ cfg' h
      have h2 := stepAux_size (M l) v S
      have h3 := hc l
      simp only at h1 ⊢
      rw [add_mul, one_mul]
      omega

end TMLen

lemma len_cast_list {K : Type} {Γ : K → Type} {a b : K} (h : a = b) (s : List (Γ b)) :
    (Eq.mpr (id (congrArg (fun x => List (Γ x)) h)) s).length = s.length := by
  subst h; rfl

theorem polyTime_length_bound {f : Str → Str} (hf : PolyTimeComputable f) :
    ∃ p : Polynomial ℕ, ∀ w, (f w).length ≤ p.eval w.length := by
  obtain ⟨h⟩ := hf
  let _ := h.tm.kDecidableEq
  let _ := h.tm.kFin
  let _ := h.tm.ΛFin
  let c := ∑ l, pushes (h.tm.m l)
  have hc : ∀ l, pushes (h.tm.m l) ≤ c := fun l =>
    Finset.single_le_sum (f := fun l => pushes (h.tm.m l)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ l)
  refine ⟨Polynomial.X + Polynomial.C c * h.time, fun w => ?_⟩
  have ho := h.outputsFun w
  have hs := ho.evals_in_steps
  have hle := ho.steps_le_m
  simp only [Option.map_some] at hs
  have key := iter_size h.tm.m c hc ho.steps _ _ hs
  have hin : stkSize (initList h.tm (List.map h.inputAlphabet.invFun (id w))).stk = w.length := by
    unfold stkSize
    rw [Finset.sum_eq_single h.tm.k₀]
    · simp only [initList, dite_true]
      rw [len_cast_list rfl]; simp
    · intro k _ hk; simp [initList, hk]
    · simp
  have hout : (f w).length ≤
      stkSize (haltList h.tm (List.map h.outputAlphabet.invFun (id (f w)))).stk := by
    unfold stkSize
    have := Finset.single_le_sum (s := Finset.univ)
      (f := fun k => ((haltList h.tm (List.map h.outputAlphabet.invFun (id (f w)))).stk k).length)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ h.tm.k₁)
    refine le_trans ?_ this
    simp only [haltList, dite_true]
    rw [len_cast_list rfl]; simp
  have hm : ho.steps * c ≤ c * h.time.eval w.length := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ (by simpa using hle)
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
  simp only [id] at *
  omega

end Ha5
end Part1

section Part2
open QAlgorithms.Complexity QAdvFew.PoQOracle QiOPoQ QAlgorithms Matrix
open scoped MatrixOrder ComplexOrder

namespace Ha5

/-! ### trace norm bounds -/

lemma traceNorm_zero {ι : Type} [Fintype ι] [DecidableEq ι] :
    WildeQIT.traceNorm (0 : Matrix ι ι ℂ) = 0 := by
  simp [WildeQIT.traceNorm, CFC.sqrt_zero]

lemma diag_re_le_traceNorm {ι : Type} [Fintype ι] [DecidableEq ι] (Δ : Matrix ι ι ℂ)
    (hΔ : Δᴴ = Δ) (i : ι) : |(Δ i i).re| ≤ WildeQIT.traceNorm Δ := by
  have hsa : IsSelfAdjoint Δ := hΔ
  have habs : CFC.abs Δ = CFC.sqrt (Δᴴ * Δ) := rfl
  have h1 : 0 ≤ CFC.abs Δ - Δ := by
    rw [CFC.abs_sub_self Δ hsa]
    exact smul_nonneg (by norm_num) (CFC.negPart_nonneg Δ)
  have h2 : 0 ≤ CFC.abs Δ + Δ := by
    rw [CFC.abs_add_self Δ hsa]
    exact smul_nonneg (by norm_num) (CFC.posPart_nonneg Δ)
  have h3 : 0 ≤ CFC.abs Δ := CFC.abs_nonneg Δ
  rw [Matrix.nonneg_iff_posSemidef] at h1 h2 h3
  have d1 := (Complex.nonneg_iff.mp (h1.diag_nonneg (i := i))).1
  have d2 := (Complex.nonneg_iff.mp (h2.diag_nonneg (i := i))).1
  simp only [Matrix.sub_apply, Matrix.add_apply, Complex.sub_re, Complex.add_re] at d1 d2
  have htr : ((CFC.abs Δ) i i).re ≤ (Matrix.trace (CFC.abs Δ)).re := by
    rw [Matrix.trace, Complex.re_sum]
    exact Finset.single_le_sum (f := fun j => ((CFC.abs Δ) j j).re)
      (fun j _ => (Complex.nonneg_iff.mp (h3.diag_nonneg (i := j))).1) (Finset.mem_univ i)
  unfold WildeQIT.traceNorm
  rw [← habs]
  rw [abs_le]; constructor <;> linarith

lemma traceNorm_le {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    WildeQIT.traceNorm M ≤ ((Matrix.trace (Mᴴ * M)).re + Fintype.card ι) / 2 := by
  set S := CFC.sqrt (Mᴴ * M) with hS
  have hM : 0 ≤ Mᴴ * M := Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_conjTranspose_mul_self M)
  have hSS : S * S = Mᴴ * M := CFC.sqrt_mul_sqrt_self _ hM
  have hS0 : 0 ≤ S := CFC.sqrt_nonneg _
  have hSa : Sᴴ = S := (IsSelfAdjoint.of_nonneg hS0)
  have hP := (Matrix.posSemidef_conjTranspose_mul_self (S - 1)).trace_nonneg
  rw [Matrix.conjTranspose_sub, hSa, Matrix.conjTranspose_one] at hP
  have hexp : (S - 1) * (S - 1) = S * S - 2 • S + 1 := by
    rw [two_smul]; noncomm_ring
  rw [hexp] at hP
  have hre := (Complex.nonneg_iff.mp hP).1
  simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
    Complex.add_re, Complex.sub_re] at hre
  rw [hSS] at hre
  unfold WildeQIT.traceNorm
  rw [← hS]
  have : (2 • Matrix.trace S).re = 2 * (Matrix.trace S).re := by
    rw [two_smul, Complex.add_re]; ring
  rw [this] at hre
  simp only [Complex.natCast_re] at hre
  linarith

lemma re_star_mul_self (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im]
  ring

lemma trace_conjMul_re_le {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (B : ℝ)
    (hB : ∀ i j, ‖M i j‖ ≤ B) :
    (Matrix.trace (Mᴴ * M)).re ≤ (Fintype.card ι : ℝ) ^ 2 * B ^ 2 := by
  rw [Matrix.trace, Complex.re_sum]
  calc ∑ j, ((Mᴴ * M) j j).re = ∑ j, ∑ i, ‖M i j‖ ^ 2 := by
        apply Finset.sum_congr rfl; intro j _
        rw [Matrix.mul_apply, Complex.re_sum]
        apply Finset.sum_congr rfl; intro i _
        rw [Matrix.conjTranspose_apply]; exact re_star_mul_self _
    _ ≤ ∑ j : ι, ∑ i : ι, B ^ 2 :=
        Finset.sum_le_sum (fun j _ => Finset.sum_le_sum
          (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hB i j) 2))
    _ = (Fintype.card ι : ℝ) ^ 2 * B ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

lemma conj_single_apply {α β : Type} [Fintype β] [DecidableEq β] (V : Matrix α β ℂ) (x : β)
    (y y' : α) : (V * Matrix.single x x (1 : ℂ) * Vᴴ) y y' = V y x * star (V y' x) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single x]
  · rw [Matrix.mul_apply, Finset.sum_eq_single x]
    · simp [Matrix.single_apply, Matrix.conjTranspose_apply]
    · intro b _ hb; simp [Matrix.single_apply, Ne.symm hb]
    · simp
  · intro b _ hb
    rw [Matrix.mul_apply]
    have : ∀ a, Matrix.single x x (1:ℂ) a b = 0 := fun a => by
      simp [Matrix.single_apply, Ne.symm hb]
    simp [this]
  · simp

variable {G : GateSet}

lemma agree_eq (C : Circ G) (y y' : Fin (C.nin + C.nanc) → Bool)
    (h1 : (fun j => y (C.out.get j)) = (fun j => y' (C.out.get j)))
    (h2 : ∀ a, a ∉ C.out → y a = y' a) : y = y' := by
  funext a
  by_cases ha : a ∈ C.out
  · obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ha
    exact congrFun h1 j
  · exact h2 a ha

lemma chan_single_diag (C : Circ G) (x : Fin C.nin → Bool) (z : Fin C.out.length → Bool) :
    chan C (Matrix.single x x 1) z z = ∑ y, if (fun j => y (C.out.get j)) = z then
      ((circUnitary C * inMat C) y x * star ((circUnitary C * inMat C) y x)) else 0 := by
  simp only [chan, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_eq_single y]
  · have hσ := conj_single_apply (circUnitary C * inMat C) x y y
    by_cases hz : (fun j => y (C.out.get j)) = z
    · rw [if_pos ⟨hz, hz, fun _ _ => rfl⟩, if_pos hz, hσ]
    · rw [if_neg (fun h => hz h.1), if_neg hz]
  · intro y' _ hy'
    rw [if_neg]
    rintro ⟨h1, h2, h3⟩
    exact hy' (agree_eq C y y' (h1.trans h2.symm) h3).symm
  · simp

lemma outProb_nonneg (C : Circ G) (x : Fin C.nin → Bool) (z : Fin C.out.length → Bool) :
    0 ≤ outProb C x z := by
  unfold outProb
  rw [chan_single_diag, Complex.re_sum]
  apply Finset.sum_nonneg
  intro y _
  split_ifs
  · rw [mul_comm, re_star_mul_self]; positivity
  · simp

lemma chan_conjTranspose (C : Circ G) (A : Matrix (Fin C.nin → Bool) (Fin C.nin → Bool) ℂ) :
    chan C Aᴴ = (chan C A)ᴴ := by
  ext z z'
  simp only [chan, Matrix.of_apply, Matrix.conjTranspose_apply, star_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  have hσ : ((circUnitary C * inMat C) * Aᴴ * (circUnitary C * inMat C)ᴴ) a b =
      star (((circUnitary C * inMat C) * A * (circUnitary C * inMat C)ᴴ) b a) := by
    rw [← Matrix.conjTranspose_apply]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hag : (∀ c, c ∉ C.out → a c = b c) ↔ (∀ c, c ∉ C.out → b c = a c) :=
    ⟨fun h c hc => (h c hc).symm, fun h c hc => (h c hc).symm⟩
  by_cases h : ((fun j => a (C.out.get j)) = z ∧ (fun j => b (C.out.get j)) = z' ∧
      ∀ c, c ∉ C.out → a c = b c)
  · rw [if_pos h, if_pos ⟨h.2.1, h.1, hag.mp h.2.2⟩, hσ]
  · rw [if_neg h, if_neg (fun h' => h ⟨h'.2.1, h'.1, hag.mpr h'.2.2⟩), star_zero]

lemma chanAs_conjTranspose (C : Circ G) (n m : ℕ) (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    chanAs C n m Aᴴ = (chanAs C n m A)ᴴ := by
  unfold chanAs
  split_ifs with h
  · simp only [Matrix.reindex_apply]
    rw [← Matrix.conjTranspose_submatrix, chan_conjTranspose, Matrix.conjTranspose_submatrix]
  · simp

lemma idTensor_herm {R ι κ : Type} (Φ : Superop ι κ) (hΦ : ∀ A, Φ Aᴴ = (Φ A)ᴴ)
    (X : Matrix (R × ι) (R × ι) ℂ) (hX : Xᴴ = X) :
    (idTensorSuperop (R := R) Φ X)ᴴ = idTensorSuperop (R := R) Φ X := by
  ext p q
  simp only [idTensorSuperop, Matrix.conjTranspose_apply, Matrix.of_apply]
  have : (Matrix.of fun i i' => X (q.1, i) (p.1, i')) =
      (Matrix.of fun i i' => X (p.1, i) (q.1, i'))ᴴ := by
    ext i i'
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
    have h := congrFun (congrFun hX (q.1, i)) (p.1, i')
    rw [← h, Matrix.conjTranspose_apply]
  rw [this, hΦ, Matrix.conjTranspose_apply, star_star]

lemma vecMulVec_herm {ι : Type} (ψ : ι → ℂ) :
    (Matrix.vecMulVec ψ (star ψ))ᴴ = Matrix.vecMulVec ψ (star ψ) := by
  ext a b
  simp [Matrix.vecMulVec_apply, Matrix.conjTranspose_apply, mul_comm]

lemma chan_entry_bound (C : Circ G) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ ρ : Matrix (Fin C.nin → Bool) (Fin C.nin → Bool) ℂ, (∀ a b, ‖ρ a b‖ ≤ 1) →
      ∀ z z', ‖chan C ρ z z'‖ ≤ K := by
  set V := circUnitary C * inMat C with hV
  refine ⟨∑ y, ∑ y', ∑ a, ∑ b, ‖V y a‖ * ‖V y' b‖, by positivity, ?_⟩
  intro ρ hρ z z'
  simp only [chan, Matrix.of_apply]
  rw [← hV]
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun y _ => ?_)
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun y' _ => ?_)
  have hσ : ‖(V * ρ * Vᴴ) y y'‖ ≤ ∑ a, ∑ b, ‖V y a‖ * ‖V y' b‖ := by
    rw [Finset.sum_comm, Matrix.mul_apply]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun b _ => ?_)
    have hVr : ‖(V * ρ) y b‖ ≤ ∑ a, ‖V y a‖ := by
      rw [Matrix.mul_apply]
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun a _ => ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hρ a b)
    rw [norm_mul, Matrix.conjTranspose_apply, norm_star, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hVr (norm_nonneg _)
  split_ifs
  · exact hσ
  · rw [norm_zero]; positivity

lemma chanAs_entry_bound (C : Circ G) (n m : ℕ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ, (∀ a b, ‖ρ a b‖ ≤ 1) →
      ∀ z z', ‖chanAs C n m ρ z z'‖ ≤ K := by
  obtain ⟨K, hK0, hK⟩ := chan_entry_bound C
  refine ⟨K, hK0, fun ρ hρ z z' => ?_⟩
  unfold chanAs
  split_ifs with h
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    exact hK _ (fun a b => by simp only [Matrix.submatrix_apply]; exact hρ _ _) _ _
  · simpa using hK0

lemma unit_entry_le {ι : Type} [Fintype ι] (ψ : ι → ℂ) (hψ : ∑ p, Complex.normSq (ψ p) = 1)
    (a : ι) : ‖ψ a‖ ≤ 1 := by
  have h1 : Complex.normSq (ψ a) ≤ 1 := hψ ▸ Finset.single_le_sum
    (f := fun p => Complex.normSq (ψ p)) (fun p _ => Complex.normSq_nonneg _) (Finset.mem_univ a)
  rw [Complex.normSq_eq_norm_sq] at h1
  nlinarith [norm_nonneg (ψ a)]

lemma diamond_bdd {n m : ℕ} (Φ Ψ : Superop (Fin n → Bool) (Fin m → Bool)) (K1 K2 : ℝ)
    (h1 : ∀ ρ, (∀ a b, ‖ρ a b‖ ≤ 1) → ∀ z z', ‖Φ ρ z z'‖ ≤ K1)
    (h2 : ∀ ρ, (∀ a b, ‖ρ a b‖ ≤ 1) → ∀ z z', ‖Ψ ρ z z'‖ ≤ K2) :
    BddAbove (Set.range fun ψ : {v : (Fin n → Bool) × (Fin n → Bool) → ℂ //
        ∑ p, Complex.normSq (v p) = 1} =>
      WildeQIT.traceNorm
        (idTensorSuperop (R := Fin n → Bool) Φ (Matrix.vecMulVec ψ.1 (star ψ.1)) -
          idTensorSuperop (R := Fin n → Bool) Ψ (Matrix.vecMulVec ψ.1 (star ψ.1)))) := by
  refine ⟨((Fintype.card ((Fin n → Bool) × (Fin m → Bool)) : ℝ) ^ 2 * (K1 + K2) ^ 2 +
    Fintype.card ((Fin n → Bool) × (Fin m → Bool))) / 2, ?_⟩
  rintro _ ⟨ψ, rfl⟩
  refine le_trans (traceNorm_le _) ?_
  have hX : ∀ a b, ‖(Matrix.vecMulVec ψ.1 (star ψ.1)) a b‖ ≤ 1 := by
    intro a b
    rw [Matrix.vecMulVec_apply, norm_mul, Pi.star_apply, norm_star]
    exact mul_le_one₀ (unit_entry_le _ ψ.2 a) (norm_nonneg _) (unit_entry_le _ ψ.2 b)
  have hΔ : ∀ p q, ‖(idTensorSuperop (R := Fin n → Bool) Φ (Matrix.vecMulVec ψ.1 (star ψ.1)) -
          idTensorSuperop (R := Fin n → Bool) Ψ (Matrix.vecMulVec ψ.1 (star ψ.1))) p q‖ ≤
        K1 + K2 := by
    intro p q
    simp only [Matrix.sub_apply, idTensorSuperop, Matrix.of_apply]
    refine le_trans (norm_sub_le _ _) (add_le_add ?_ ?_)
    · exact h1 _ (fun i i' => by simp only [Matrix.of_apply]; exact hX _ _) _ _
    · exact h2 _ (fun i i' => by simp only [Matrix.of_apply]; exact hX _ _) _ _
  have := trace_conjMul_re_le _ _ hΔ
  linarith

lemma le_diamond {n m : ℕ} (Φ Ψ : Superop (Fin n → Bool) (Fin m → Bool)) (K1 K2 : ℝ)
    (h1 : ∀ ρ, (∀ a b, ‖ρ a b‖ ≤ 1) → ∀ z z', ‖Φ ρ z z'‖ ≤ K1)
    (h2 : ∀ ρ, (∀ a b, ‖ρ a b‖ ≤ 1) → ∀ z z', ‖Ψ ρ z z'‖ ≤ K2)
    (ψ : {v : (Fin n → Bool) × (Fin n → Bool) → ℂ // ∑ p, Complex.normSq (v p) = 1}) :
    WildeQIT.traceNorm
        (idTensorSuperop (R := Fin n → Bool) Φ (Matrix.vecMulVec ψ.1 (star ψ.1)) -
          idTensorSuperop (R := Fin n → Bool) Ψ (Matrix.vecMulVec ψ.1 (star ψ.1))) ≤
      diamond Φ Ψ := by
  unfold diamond
  exact le_ciSup (diamond_bdd Φ Ψ K1 K2 h1 h2) ψ

lemma diamond_self {n m : ℕ} (Φ : Superop (Fin n → Bool) (Fin m → Bool)) : diamond Φ Φ ≤ 0 := by
  unfold diamond
  apply Real.iSup_nonpos
  intro ψ
  rw [sub_self, traceNorm_zero]

@[simp] lemma arrowCongr_const {a b : Type} (e : a ≃ b) (β : Bool) :
    Equiv.arrowCongr e (Equiv.refl Bool) (fun _ => β) = fun _ => β := by
  funext i; simp [Equiv.arrowCongr]

lemma chanAs_single_diag (C : Circ G) (n m : ℕ) (h : C.nin = n ∧ C.out.length = m) (β : Bool) :
    chanAs C n m (Matrix.single (fun _ => false) (fun _ => false) 1) (fun _ => β) (fun _ => β) =
      chan C (Matrix.single (fun _ => false) (fun _ => false) 1) (fun _ => β) (fun _ => β) := by
  unfold chanAs
  rw [dif_pos h]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    Matrix.submatrix_single_equiv, Equiv.arrowCongr_symm, Equiv.refl_symm, arrowCongr_const]

lemma outProb_good (C D : Circ G) (β : Bool) (hC1 : C.nin = 1) (hC2 : C.out.length = 1)
    (hCh : chanAs C 1 1 = bitFlip β) (hD1 : D.nin = C.nin) (hD2 : D.out.length = C.out.length)
    (ε : ℝ) (hd : QiOPoQ.circDist D C ≤ ε) :
    1 - ε ≤ outProb D (fun _ => false) (fun _ => β) := by
  have hCval : chan C (Matrix.single (fun _ => false) (fun _ => false) 1) (fun _ => β)
      (fun _ => β) = 1 := by
    have := congrFun (congrFun (congrFun hCh
      (Matrix.single (fun _ => false) (fun _ => false) 1)) (fun _ => β)) (fun _ => β)
    rw [chanAs_single_diag C 1 1 ⟨hC1, hC2⟩ β] at this
    rw [this]
    simp only [bitFlip]
    rw [conj_single_apply]
    simp [xPow]
  have hDval := chanAs_single_diag D C.nin C.out.length ⟨hD1, hD2⟩ β
  let ψ0 : (Fin C.nin → Bool) × (Fin C.nin → Bool) → ℂ :=
    fun p => if p = ((fun _ => false), (fun _ => false)) then 1 else 0
  have hψ0 : ∑ p, Complex.normSq (ψ0 p) = 1 := by
    simp [ψ0, apply_ite Complex.normSq]
  obtain ⟨K1, -, hK1⟩ := chanAs_entry_bound D C.nin C.out.length
  obtain ⟨K2, -, hK2⟩ := chan_entry_bound C
  have hle := le_diamond (chanAs D C.nin C.out.length) (chan C) K1 K2 hK1 hK2 ⟨ψ0, hψ0⟩
  set X := Matrix.vecMulVec ψ0 (star ψ0) with hXdef
  set Δ := idTensorSuperop (R := Fin C.nin → Bool) (chanAs D C.nin C.out.length) X -
    idTensorSuperop (R := Fin C.nin → Bool) (chan C) X with hΔdef
  have hblk : (Matrix.of fun i i' => X ((fun _ => false), i) ((fun _ => false), i')) =
      Matrix.single (fun _ => false) (fun _ => false) 1 := by
    ext i i'
    simp only [hXdef, ψ0, Matrix.of_apply, Matrix.vecMulVec_apply, Matrix.single_apply,
      Pi.star_apply, Prod.mk.injEq, true_and]
    by_cases hi : i = fun _ => false <;> by_cases hi' : i' = fun _ => false <;>
      simp [hi, hi', eq_comm]
  have hherm : Δᴴ = Δ := by
    rw [hΔdef, Matrix.conjTranspose_sub,
      idTensor_herm _ (chanAs_conjTranspose D _ _) X (vecMulVec_herm ψ0),
      idTensor_herm _ (chan_conjTranspose C) X (vecMulVec_herm ψ0)]
  have hentry := diag_re_le_traceNorm Δ hherm ((fun _ => false), (fun _ => β))
  have hΔ : Δ ((fun _ => false), (fun _ => β)) ((fun _ => false), (fun _ => β)) =
      chan D (Matrix.single (fun _ => false) (fun _ => false) 1) (fun _ => β) (fun _ => β) - 1 := by
    rw [hΔdef]
    simp only [Matrix.sub_apply, idTensorSuperop, Matrix.of_apply]
    rw [hblk, hDval, hCval]
  rw [hΔ] at hentry
  unfold outProb
  unfold QiOPoQ.circDist at hd
  have h2 : WildeQIT.traceNorm Δ ≤ ε := le_trans hle hd
  rw [Complex.sub_re, Complex.one_re] at hentry
  have := abs_le.mp (le_trans hentry h2)
  linarith [this.1]

end Ha5
end Part2

section Part3
open QAlgorithms.Complexity QAdvFew.PoQOracle QiOPoQ QAlgorithms Matrix

namespace Ha5

/-! ### negligible arithmetic -/

lemma rpow_succ_bound (c K : ℝ) (n : ℕ) (hn : 1 ≤ n) (hK : K ≤ n) :
    K * (n : ℝ) ^ (-(c + 1)) ≤ (n : ℝ) ^ (-c) := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have : (n : ℝ) ^ (-(c + 1)) = (n : ℝ) ^ (-c) * (n : ℝ)⁻¹ := by
    rw [show -(c + 1) = -c + -1 by ring, Real.rpow_add hpos, Real.rpow_neg_one]
  rw [this]
  have h1 : 0 ≤ (n : ℝ) ^ (-c) := Real.rpow_nonneg hpos.le _
  calc K * ((n : ℝ) ^ (-c) * (n : ℝ)⁻¹) = (n : ℝ) ^ (-c) * (K / n) := by ring
    _ ≤ (n : ℝ) ^ (-c) * 1 := by
        apply mul_le_mul_of_nonneg_left _ h1
        rw [div_le_one hpos]; exact hK
    _ = _ := mul_one _

lemma negl_add {μ ν : ℕ → ℝ} (hμ : Negligible μ) (hν : Negligible ν) :
    Negligible (fun n => μ n + ν n) := by
  refine ⟨fun n => add_nonneg (hμ.1 n) (hν.1 n), fun c hc => ?_⟩
  filter_upwards [hμ.2 (c + 1) (by linarith), hν.2 (c + 1) (by linarith),
    Filter.eventually_ge_atTop 2] with n h1 h2 hn
  have := rpow_succ_bound c 2 n (by omega) (by exact_mod_cast hn)
  linarith

lemma poly_eval_le (p : Polynomial ℕ) (n : ℕ) (hn : 1 ≤ n) :
    p.eval n ≤ p.eval 1 * n ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [one_pow, mul_one]
  apply Nat.mul_le_mul_left
  exact Nat.pow_le_pow_right hn (by simpa [Nat.lt_succ_iff] using hi)

lemma negl_poly_mul {μ : ℕ → ℝ} (hμ : Negligible μ) (t : ℕ → ℕ) (p : Polynomial ℕ)
    (hp : ∀ n, t n ≤ p.eval n) : Negligible (fun n => (t n : ℝ) * μ n) := by
  refine ⟨fun n => mul_nonneg (Nat.cast_nonneg _) (hμ.1 n), fun c hc => ?_⟩
  set d := p.natDegree
  set A := p.eval 1
  filter_upwards [hμ.2 (c + d + 1) (by positivity), Filter.eventually_ge_atTop (A + 1)] with n h1 hn
  have hn1 : 1 ≤ n := by omega
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have htn : (t n : ℝ) ≤ (A : ℝ) * (n : ℝ) ^ (d : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast le_trans (hp n) (poly_eval_le p n hn1)
  have hsplit : (n : ℝ) ^ (d : ℝ) * (n : ℝ) ^ (-(c + d + 1)) = (n : ℝ) ^ (-(c + 1)) := by
    rw [← Real.rpow_add hpos]; ring_nf
  have hμn := hμ.1 n
  calc (t n : ℝ) * μ n ≤ ((A : ℝ) * (n : ℝ) ^ (d : ℝ)) * (n : ℝ) ^ (-(c + d + 1)) := by
        apply mul_le_mul htn h1 hμn (by positivity)
    _ = (A : ℝ) * (n : ℝ) ^ (-(c + 1)) := by rw [mul_assoc, hsplit]
    _ ≤ (n : ℝ) ^ (-c) := rpow_succ_bound c A n hn1 (by exact_mod_cast (by omega : A ≤ n))

lemma negl_zero : Negligible (fun _ => (0 : ℝ)) :=
  ⟨fun _ => le_refl 0, fun c _ => Filter.Eventually.of_forall
    (fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _)⟩

/-! ### padding facts -/

variable {G : GateSet}

lemma encNat_length (k : ℕ) : (encNat k).length = k + 1 := by simp [encNat]

lemma encCirc_length_ge (C : Circ G) : C.gates.length + C.nin + C.nanc ≤ (QiOPoQ.encCirc C).length := by
  simp only [QiOPoQ.encCirc, List.length_append, encNat_length]; omega

lemma pair_length (a b : Str) : (pair a b).length = 2 * (a.length + b.length) + 4 := by
  unfold pair; rw [tup_length]; simp

lemma unary_length (n : ℕ) : (unary n).length = n := by simp [unary]

lemma padding_polySize {V : ℕ → Circ G} {Cb : Bool → ℕ → Circ G} (hCb : IsPadding V Cb)
    (b : Bool) : PolySize (Cb b) := by
  obtain ⟨-, -, -, g, hg, hgeq⟩ := hCb
  obtain ⟨p, hp⟩ := polyTime_length_bound hg
  refine ⟨p.comp (Polynomial.C 2 * Polynomial.X + Polynomial.C 6), fun n => ?_⟩
  have h1 := hp (pair [b] (unary n))
  rw [hgeq, pair_length, unary_length] at h1
  have h2 := encCirc_length_ge (Cb b n)
  have : 2 * ([b].length + n) + 4 = 2 * n + 6 := by simp; ring
  rw [this] at h1
  simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C]
  constructor <;> omega

lemma padding_shape {V : ℕ → Circ G} {Cb : Bool → ℕ → Circ G} (hCb : IsPadding V Cb)
    (b : Bool) (n : ℕ) : (Cb b n).nin = 1 ∧ (Cb b n).out.length = 1 := by
  have := hCb.1 b n
  simp only [shape, Prod.mk.injEq] at this
  exact ⟨this.2.1, this.2.2.2⟩

lemma padding_inCBQP {V : ℕ → Circ G} {Cb : Bool → ℕ → Circ G} (hCb : IsPadding V Cb)
    (b : Bool) : InCBQP (Cb b) := by
  refine ⟨padding_polySize hCb b, fun n => (padding_shape hCb b n).1,
    fun n => (padding_shape hCb b n).2, fun _ => 0, negl_zero, fun n => ⟨b, ?_⟩⟩
  rw [hCb.2.2.1 b n]
  exact diamond_self _

/-! ### the honest prover -/

lemma runListExpect_nonneg : ∀ (Ds : List (Circ G)) (g : Str → ℝ), (∀ s, 0 ≤ g s) →
    0 ≤ runListExpect Ds g
  | [], g, hg => hg []
  | D :: Ds, g, hg => by
    simp only [runListExpect, zeroRunExpect]
    apply Finset.sum_nonneg; intro z _
    exact mul_nonneg (outProb_nonneg _ _ _) (runListExpect_nonneg Ds _ (fun s => hg _))

lemma qptExpect_nonneg (s : Str) (g : Str → ℝ) (hg : ∀ s, 0 ≤ g s) : 0 ≤ qptExpect G s g := by
  unfold qptExpect
  split
  · exact runListExpect_nonneg _ _ hg
  · exact hg _

lemma runListExpect_lower (ε : ℝ) (Ds : List (Circ G)) (bs : List Bool)
    (h : List.Forall₂ (fun D β => D.out.length = 1 ∧
      1 - ε ≤ outProb D (fun _ => false) (fun _ => β)) Ds bs) :
    ∀ (g : Str → ℝ), (∀ s, 0 ≤ g s) → (max 0 (1 - ε)) ^ Ds.length * g bs ≤ runListExpect Ds g := by
  induction h with
  | nil => intro g hg; simp [runListExpect]
  | @cons D β Ds bs hD hrest ih =>
    intro g hg
    obtain ⟨hlen, hp⟩ := hD
    simp only [runListExpect, zeroRunExpect, List.length_cons, pow_succ]
    have hofn : List.ofFn (fun _ : Fin D.out.length => β) = [β] := by
      rw [List.ofFn_const, hlen]; rfl
    have hih := ih (fun rest => g (List.ofFn (fun _ : Fin D.out.length => β) ++ rest))
      (fun s => hg _)
    rw [hofn] at hih
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun z => outProb D (fun _ => false) z *
        runListExpect Ds fun rest => g (List.ofFn z ++ rest))
      (fun z _ => mul_nonneg (outProb_nonneg _ _ _) (runListExpect_nonneg _ _ (fun s => hg _)))
      (Finset.mem_univ (fun _ => β)))
    simp only [hofn]
    have hm : max 0 (1 - ε) ≤ outProb D (fun _ => false) (fun _ => β) :=
      max_le (outProb_nonneg _ _ _) hp
    have heq : g (β :: bs) = g ([β] ++ bs) := rfl
    rw [heq]
    calc max 0 (1 - ε) ^ Ds.length * max 0 (1 - ε) * g ([β] ++ bs) =
        max 0 (1 - ε) * (max 0 (1 - ε) ^ Ds.length * g ([β] ++ bs)) := by ring
      _ ≤ outProb D (fun _ => false) (fun _ => β) * runListExpect Ds fun rest => g ([β] ++ rest) :=
        mul_le_mul hm hih (mul_nonneg (pow_nonneg (le_max_left _ _) _) (hg _))
          (outProb_nonneg _ _ _)

lemma decode_good (ε : ℝ) (l : List Str) (bs : List Bool)
    (h : List.Forall₂ (fun s β => ∃ D : Circ G, decCirc G s = some D ∧ D.out.length = 1 ∧
      1 - ε ≤ outProb D (fun _ => false) (fun _ => β)) l bs) :
    ∃ Ds, l.mapM (decCirc G) = some Ds ∧ List.Forall₂ (fun D β => D.out.length = 1 ∧
      1 - ε ≤ outProb D (fun _ => false) (fun _ => β)) Ds bs := by
  induction h with
  | nil => exact ⟨[], rfl, List.Forall₂.nil⟩
  | @cons s β l bs hs hrest ih =>
    obtain ⟨D, hD, hP⟩ := hs
    obtain ⟨Ds, hDs, hF⟩ := ih
    exact ⟨D :: Ds, by simp [List.mapM_cons, hD, hDs], List.Forall₂.cons hP hF⟩

end Ha5
end Part3

section Part4
open QAlgorithms.Complexity QAdvFew.PoQOracle QiOPoQ

namespace Ha5
open Classical

def goodObf (G : GateSet) (Cb : Bool → ℕ → Circ G) (μb : Bool → ℕ → ℝ) (n : ℕ) (β : Bool)
    (s : Str) : Prop :=
  ∃ D : Circ G, decCirc G s = some D ∧ D.nin = (Cb β n).nin ∧
    D.out.length = (Cb β n).out.length ∧ QiOPoQ.circDist D (Cb β n) ≤ μb β n

noncomputable def badObf (G : GateSet) (Obf : UPPT) (Cb : Bool → ℕ → Circ G)
    (μb : Bool → ℕ → ℝ) (n : ℕ) (β : Bool) (w : Str) : ℝ :=
  if goodObf G Cb μb n β (Obf.runWith (obfIn Cb β n) w) then 0 else 1

lemma badObf_nonneg (G : GateSet) (Obf : UPPT) (Cb : Bool → ℕ → Circ G)
    (μb : Bool → ℕ → ℝ) (n : ℕ) (β : Bool) (w : Str) : 0 ≤ badObf G Obf Cb μb n β w := by
  unfold badObf; split_ifs <;> norm_num

lemma ite_iff_eq (P Q : Prop) {i1 : Decidable P} {i2 : Decidable Q} (h : P ↔ Q) :
    @ite ℝ P i1 1 0 = @ite ℝ Q i2 1 0 := by
  by_cases hp : P
  · rw [if_pos hp, if_pos (h.mp hp)]
  · rw [if_neg hp, if_neg (fun hq => hp (h.mpr hq))]

lemma expect_congr (M : UPPT) (x : Str) (g1 g2 : Str → ℝ) (h : ∀ s, g1 s = g2 s) :
    M.expect x g1 = M.expect x g2 := by
  unfold UPPT.expect; congr 1; funext r; exact h _

lemma avg_badObf (G : GateSet) (Obf : UPPT) (Cb : Bool → ℕ → Circ G)
    (μb : Bool → ℕ → ℝ) (n : ℕ) (β : Bool) (B : ℕ)
    (hB : Obf.coins.eval (obfIn Cb β n).length ≤ B)
    (hc : 1 - μb β n ≤ Obf.expect (obfIn Cb β n)
      (fun s => if goodObf G Cb μb n β s then 1 else 0)) :
    avgCoins B (badObf G Obf Cb μb n β) ≤ μb β n := by
  set k := Obf.coins.eval (obfIn Cb β n).length with hk
  let ind : Str → ℝ := fun c =>
    if goodObf G Cb μb n β (Obf.run (pair (obfIn Cb β n) c)) then 1 else 0
  have h1 : avgCoins B (badObf G Obf Cb μb n β) =
      avgCoins B (fun w => (fun c => 1 - ind c) ((w.drop 0).take k)) := by
    apply avgCoins_congr; intro w _
    simp only [badObf, UPPT.runWith, List.drop_zero, ind, ← hk]
    by_cases hg : goodObf G Cb μb n β (Obf.run (pair (obfIn Cb β n) (w.take k)))
    · rw [if_pos hg, if_pos hg]; norm_num
    · rw [if_neg hg, if_neg hg]; norm_num
  have h2 := avgCoins_window B 0 k (by omega) (fun c => 1 - ind c)
  have h3 := avgCoins_sub_const k ind 1
  have h4 : Obf.expect (obfIn Cb β n) (fun s => if goodObf G Cb μb n β s then 1 else 0) =
      avgCoins k ind := rfl
  rw [h1, h2, h3]; rw [h4] at hc; linarith

variable {G : GateSet}

lemma E_lower (Obf : UPPT) (Cb : Bool → ℕ → Circ G) (f : Str → Str) (t : ℕ → ℕ) (n : ℕ)
    (r : Str) (hr : t n ≤ r.length) (ε : ℝ)
    (hgood : ∀ i : Fin (t n), ∃ D : Circ G,
      decCirc G (Obf.runWith (obfIn Cb ((r.take (t n)).getD i.val false) n)
        ((r.drop (t n + i.val * fig6Block Obf Cb n)).take (fig6Block Obf Cb n))) = some D ∧
      D.out.length = 1 ∧
      1 - ε ≤ outProb D (fun _ => false) (fun _ => (r.take (t n)).getD i.val false)) :
    max 0 (1 - ε) ^ (t n) ≤ qptExpect G (fig6Prove t n (fig6Challenge Obf Cb f t n r))
      (fun s => if fig6Verify f t n r (fig6Challenge Obf Cb f t n r) s then 1 else 0) := by
  have hch : fig6Challenge Obf Cb f t n r = tup (List.ofFn (fun i : Fin (t n) =>
      Obf.runWith (obfIn Cb ((r.take (t n)).getD i.val false) n)
        ((r.drop (t n + i.val * fig6Block Obf Cb n)).take (fig6Block Obf Cb n))) ++
      [f (r.take (t n))]) := rfl
  have hun := untuple_tup (List.ofFn (fun i : Fin (t n) =>
      Obf.runWith (obfIn Cb ((r.take (t n)).getD i.val false) n)
        ((r.drop (t n + i.val * fig6Block Obf Cb n)).take (fig6Block Obf Cb n))) ++
      [f (r.take (t n))])
  rw [← hch] at hun
  have hCslen : (List.ofFn (fun i : Fin (t n) =>
      Obf.runWith (obfIn Cb ((r.take (t n)).getD i.val false) n)
        ((r.drop (t n + i.val * fig6Block Obf Cb n)).take (fig6Block Obf Cb n)))).length = t n := by
    simp
  have hblen : (r.take (t n)).length = t n := by simp; omega
  have hprove : fig6Prove t n (fig6Challenge Obf Cb f t n r) = tup (List.ofFn (fun i : Fin (t n) =>
      Obf.runWith (obfIn Cb ((r.take (t n)).getD i.val false) n)
        ((r.drop (t n + i.val * fig6Block Obf Cb n)).take (fig6Block Obf Cb n)))) := by
    unfold fig6Prove; rw [hun]; simp only; rw [List.take_left' hCslen]
  have hver : fig6Verify f t n r (fig6Challenge Obf Cb f t n r) (r.take (t n)) = true := by
    unfold fig6Verify; rw [hun]; simp [hCslen, hblen]
  have hF : List.Forall₂ (fun s β => ∃ D : Circ G, decCirc G s = some D ∧ D.out.length = 1 ∧
      1 - ε ≤ outProb D (fun _ => false) (fun _ => β)) (List.ofFn (fun i : Fin (t n) =>
      Obf.runWith (obfIn Cb ((r.take (t n)).getD i.val false) n)
        ((r.drop (t n + i.val * fig6Block Obf Cb n)).take (fig6Block Obf Cb n)))) (r.take (t n)) := by
    rw [List.forall₂_iff_get]
    refine ⟨by rw [hCslen, hblen], fun i h1 h2 => ?_⟩
    have hi : i < t n := by rw [hCslen] at h1; exact h1
    have := hgood ⟨i, hi⟩
    have hg : (r.take (t n)).getD i false = (r.take (t n)).get ⟨i, h2⟩ :=
      List.getD_eq_get (r.take (t n)) false ⟨i, h2⟩
    rw [List.get_ofFn]
    simp only [Fin.val_mk, Fin.cast_mk] at this ⊢
    rw [← hg]
    exact this
  obtain ⟨Ds, hDs, hF2⟩ := decode_good ε _ _ hF
  have hlen : Ds.length = t n := by rw [hF2.length_eq, hblen]
  rw [hprove]
  unfold qptExpect
  rw [untuple_tup, Option.bind_some, hDs]
  simp only
  have key := runListExpect_lower ε Ds (r.take (t n)) hF2
    (fun s => if fig6Verify f t n r (fig6Challenge Obf Cb f t n r) s then 1 else 0)
    (fun s => by split_ifs <;> norm_num)
  simp only [hver, if_true, mul_one, hlen] at key
  exact key

theorem main (G : GateSet) (Obf : UPPT) (hcorr : IsObfCorrect G Obf)
    (V : ℕ → Circ G) (Cb : Bool → ℕ → Circ G) (hCb : IsPadding V Cb) (f : Str → Str)
    (t : ℕ → ℕ) (ht : IsAdmissibleRounds t) (ℓ : Polynomial ℕ) (hℓ : AdequateCoins Obf Cb t ℓ) :
    PoQComplete G ℓ (fig6Challenge Obf Cb f t) (fig6Prove t) (fig6Verify f t) := by
  obtain ⟨μ0, hμ0, hc0⟩ := hcorr (Cb false) (padding_inCBQP hCb false)
  obtain ⟨μ1, hμ1, hc1⟩ := hcorr (Cb true) (padding_inCBQP hCb true)
  obtain ⟨-, ⟨p, hp⟩, -⟩ := ht
  let μb : Bool → ℕ → ℝ := fun β => match β with | false => μ0 | true => μ1
  have hcb : ∀ β n, 1 - μb β n ≤ Obf.expect (obfIn Cb β n)
      (fun s => if goodObf G Cb μb n β s then 1 else 0) := by
    intro β n; cases β
    · exact le_of_le_of_eq (hc0 n) (expect_congr _ _ _ _ (fun s => ite_iff_eq _ _ Iff.rfl))
    · exact le_of_le_of_eq (hc1 n) (expect_congr _ _ _ _ (fun s => ite_iff_eq _ _ Iff.rfl))
  have hμb_le : ∀ β n, μb β n ≤ μ0 n + μ1 n := by
    intro β n; cases β
    · show μ0 n ≤ _; linarith [hμ1.1 n]
    · show μ1 n ≤ _; linarith [hμ0.1 n]
  have hε : Negligible (fun n => μ0 n + μ1 n) := negl_add hμ0 hμ1
  have hTε := negl_poly_mul hε t p hp
  refine ⟨fun n => (t n : ℝ) * (μ0 n + μ1 n) + (t n : ℝ) * (μ0 n + μ1 n),
    negl_add hTε hTε, fun n => ?_⟩
  have hε0 : 0 ≤ μ0 n + μ1 n := add_nonneg (hμ0.1 n) (hμ1.1 n)
  have hTL : t n + t n * fig6Block Obf Cb n ≤ ℓ.eval n := hℓ n
  have hwin : ∀ (i : Fin (t n)) (β : Bool), avgCoins (ℓ.eval n) (fun r => badObf G Obf Cb μb n β
      ((r.drop (t n + i.val * fig6Block Obf Cb n)).take (fig6Block Obf Cb n))) ≤ μb β n := by
    intro i β
    have hi : t n + i.val * fig6Block Obf Cb n + fig6Block Obf Cb n ≤ ℓ.eval n := by
      have : i.val * fig6Block Obf Cb n + fig6Block Obf Cb n ≤ t n * fig6Block Obf Cb n := by
        have := Nat.mul_le_mul_right (fig6Block Obf Cb n) (Nat.succ_le_of_lt i.isLt)
        rw [Nat.succ_mul] at this; exact this
      omega
    rw [avgCoins_window (ℓ.eval n) _ (fig6Block Obf Cb n) hi]
    apply avg_badObf
    · cases β
      · exact le_max_left _ _
      · exact le_max_right _ _
    · exact hcb β n
  have hper : ∀ r : Str, r.length = ℓ.eval n →
      (1 - (t n : ℝ) * (μ0 n + μ1 n)) - ∑ i : Fin (t n),
        (badObf G Obf Cb μb n false ((r.drop (t n + i.val * fig6Block Obf Cb n)).take
            (fig6Block Obf Cb n)) +
          badObf G Obf Cb μb n true ((r.drop (t n + i.val * fig6Block Obf Cb n)).take
            (fig6Block Obf Cb n))) ≤
      qptExpect G (fig6Prove t n (fig6Challenge Obf Cb f t n r))
        (fun s => if fig6Verify f t n r (fig6Challenge Obf Cb f t n r) s then 1 else 0) := by
    intro r hr
    have hsum_nonneg : 0 ≤ ∑ i : Fin (t n),
        (badObf G Obf Cb μb n false ((r.drop (t n + i.val * fig6Block Obf Cb n)).take
            (fig6Block Obf Cb n)) +
          badObf G Obf Cb μb n true ((r.drop (t n + i.val * fig6Block Obf Cb n)).take
            (fig6Block Obf Cb n))) :=
      Finset.sum_nonneg (fun i _ => add_nonneg (badObf_nonneg _ _ _ _ _ _ _)
        (badObf_nonneg _ _ _ _ _ _ _))
    by_cases hall : ∀ i : Fin (t n), goodObf G Cb μb n ((r.take (t n)).getD i.val false)
        (Obf.runWith (obfIn Cb ((r.take (t n)).getD i.val false) n)
          ((r.drop (t n + i.val * fig6Block Obf Cb n)).take (fig6Block Obf Cb n)))
    · have hE := E_lower Obf Cb f t n r (by omega) (μ0 n + μ1 n) (fun i => by
        obtain ⟨D, hD, hD1, hD2, hDd⟩ := hall i
        obtain ⟨hC1, hC2⟩ := padding_shape hCb ((r.take (t n)).getD i.val false) n
        refine ⟨D, hD, by rw [hD2, hC2], ?_⟩
        have := outProb_good (Cb ((r.take (t n)).getD i.val false) n) D
          ((r.take (t n)).getD i.val false) hC1 hC2
          (hCb.2.2.1 ((r.take (t n)).getD i.val false) n) hD1 hD2 _ hDd
        linarith [hμb_le ((r.take (t n)).getD i.val false) n])
      have hb : 1 - (t n : ℝ) * (μ0 n + μ1 n) ≤ max 0 (1 - (μ0 n + μ1 n)) ^ (t n) := by
        have h1 := one_add_mul_le_pow (a := max 0 (1 - (μ0 n + μ1 n)) - 1)
          (by have := le_max_left 0 (1 - (μ0 n + μ1 n)); linarith) (t n)
        have h2 : -(μ0 n + μ1 n) ≤ max 0 (1 - (μ0 n + μ1 n)) - 1 := by
          have := le_max_right 0 (1 - (μ0 n + μ1 n)); linarith
        have h3 : (t n : ℝ) * (-(μ0 n + μ1 n)) ≤ (t n : ℝ) * (max 0 (1 - (μ0 n + μ1 n)) - 1) :=
          mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
        simp only [add_sub_cancel] at h1
        linarith
      linarith
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      have h1 : badObf G Obf Cb μb n ((r.take (t n)).getD i.val false)
          ((r.drop (t n + i.val * fig6Block Obf Cb n)).take (fig6Block Obf Cb n)) = 1 := by
        unfold badObf; rw [if_neg hi]
      have h2 : 1 ≤ badObf G Obf Cb μb n false ((r.drop (t n + i.val * fig6Block Obf Cb n)).take
            (fig6Block Obf Cb n)) +
          badObf G Obf Cb μb n true ((r.drop (t n + i.val * fig6Block Obf Cb n)).take
            (fig6Block Obf Cb n)) := by
        cases hβ : (r.take (t n)).getD i.val false
        · rw [hβ] at h1; rw [h1]; linarith [badObf_nonneg G Obf Cb μb n true
            ((r.drop (t n + i.val * fig6Block Obf Cb n)).take (fig6Block Obf Cb n))]
        · rw [hβ] at h1; rw [h1]; linarith [badObf_nonneg G Obf Cb μb n false
            ((r.drop (t n + i.val * fig6Block Obf Cb n)).take (fig6Block Obf Cb n))]
      have h3 := Finset.single_le_sum (s := Finset.univ)
        (f := fun i : Fin (t n) =>
          badObf G Obf Cb μb n false ((r.drop (t n + i.val * fig6Block Obf Cb n)).take
            (fig6Block Obf Cb n)) +
          badObf G Obf Cb μb n true ((r.drop (t n + i.val * fig6Block Obf Cb n)).take
            (fig6Block Obf Cb n)))
        (fun j _ => add_nonneg (badObf_nonneg _ _ _ _ _ _ _) (badObf_nonneg _ _ _ _ _ _ _))
        (Finset.mem_univ i)
      have h4 := qptExpect_nonneg (G := G) (fig6Prove t n (fig6Challenge Obf Cb f t n r))
        (fun s => if fig6Verify f t n r (fig6Challenge Obf Cb f t n r) s then 1 else 0)
        (fun s => by split_ifs <;> norm_num)
      have h5 : 0 ≤ (t n : ℝ) * (μ0 n + μ1 n) := mul_nonneg (Nat.cast_nonneg _) hε0
      linarith
  have havg := avgCoins_mono (ℓ.eval n) _ _ hper
  rw [avgCoins_sub_const, avgCoins_sum] at havg
  have hsumb : ∑ i : Fin (t n), avgCoins (ℓ.eval n) (fun r =>
      badObf G Obf Cb μb n false ((r.drop (t n + i.val * fig6Block Obf Cb n)).take
            (fig6Block Obf Cb n)) +
          badObf G Obf Cb μb n true ((r.drop (t n + i.val * fig6Block Obf Cb n)).take
            (fig6Block Obf Cb n))) ≤ (t n : ℝ) * (μ0 n + μ1 n) := by
    calc _ ≤ ∑ i : Fin (t n), (μ0 n + μ1 n) := Finset.sum_le_sum (fun i _ => by
            rw [avgCoins_add_fun]
            have h1 := hwin i false
            have h2 := hwin i true
            have : μb false n + μb true n = μ0 n + μ1 n := rfl
            linarith)
      _ = (t n : ℝ) * (μ0 n + μ1 n) := by simp; ring
  show 1 - ((t n : ℝ) * (μ0 n + μ1 n) + (t n : ℝ) * (μ0 n + μ1 n)) ≤ _
  linarith

end Ha5
end Part4


open QiOPoQ in
theorem solution (G : GateSet) (Obf : UPPT) (hcorr : IsObfCorrect G Obf)
    (V : ℕ → Circ G) (Cb : Bool → ℕ → Circ G) (hCb : IsPadding V Cb) (f : Str → Str)
    (t : ℕ → ℕ) (ht : IsAdmissibleRounds t) (ℓ : Polynomial ℕ) (hℓ : AdequateCoins Obf Cb t ℓ) :
    PoQComplete G ℓ (fig6Challenge Obf Cb f t) (fig6Prove t) (fig6Verify f t) :=
  Ha5.main G Obf hcorr V Cb hCb f t ht ℓ hℓ
