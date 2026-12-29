import Definitions.Def_TrotterError_ProductFormula

open scoped Matrix.Norms.L2Operator
open scoped Nat
open Set

set_option linter.unusedSectionVars false

noncomputable section

namespace TE

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]

/-- `e^{τ X}` -/
def ex (τ : ℝ) (X : 𝔸) : 𝔸 := NormedSpace.exp ((τ : ℂ) • X)

/-- `ad_X Y = XY - YX` -/
def ad (X Y : 𝔸) : 𝔸 := X * Y - Y * X

lemma hasDerivAt_ex (X : 𝔸) (τ : ℝ) :
    HasDerivAt (fun s : ℝ => ex s X) (X * ex τ X) τ := by
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) X τ
  have e : ∀ s : ℝ, ex s X = NormedSpace.exp (s • X) := fun s => by
    simp only [ex, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    rfl
  simp only [e]
  exact h

lemma commute_ex (X : 𝔸) (τ : ℝ) : Commute X (ex τ X) :=
  ((Commute.refl X).smul_right (τ : ℂ)).exp_right

lemma ex_zero (X : 𝔸) : ex 0 X = 1 := by simp [ex]

lemma hasDerivAt_ex_sub (X : 𝔸) (τ s : ℝ) :
    HasDerivAt (fun r : ℝ => ex (τ - r) X) (-(X * ex (τ - s) X)) s := by
  have h1 : HasDerivAt (fun r : ℝ => τ - r) (-1) s := (hasDerivAt_id' s).const_sub τ
  have := (hasDerivAt_ex X (τ - s)).scomp s h1
  refine this.congr_deriv ?_
  simp

lemma norm_ex_le [NormOneClass 𝔸] (X : 𝔸) {s : ℝ} (hs : 0 ≤ s) :
    ‖ex s X‖ ≤ Real.exp (s * ‖X‖) := by
  have := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun r => ex r X)
    (f' := fun r => X * ex r X) (δ := 1) (K := ‖X‖) (ε := 0) (a := 0) (b := s)
    (fun r _ => (hasDerivAt_ex X r).continuousAt.continuousWithinAt)
    (fun r _ => (hasDerivAt_ex X r).hasDerivWithinAt)
    (by simp [ex_zero])
    (fun r _ => by simpa using norm_mul_le X (ex r X)) s ⟨hs, le_rfl⟩
  rw [gronwallBound_ε0] at this
  simpa [mul_comm] using this

/-- Derivative of the polynomial term `r ↦ (r^q / q!) • v`. -/
lemma hasDerivAt_polyterm (q : ℕ) (v : 𝔸) (r : ℝ) :
    HasDerivAt (fun s : ℝ => (s ^ (q + 1) / ((q + 1)! : ℝ)) • v) ((r ^ q / (q ! : ℝ)) • v) r := by
  have h := ((hasDerivAt_pow (q + 1) r).div_const ((q + 1)! : ℝ)).smul_const v
  refine h.congr_deriv ?_
  congr 1
  rw [Nat.add_sub_cancel, Nat.factorial_succ]
  push_cast
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- One-step moving lemma: `e^{τX} W = Σ_{q<m} (τ^q/q!) (ad_X^q W) e^{τX} + O(τ^m)`. -/
lemma onestep (X W : 𝔸) (β τ : ℝ) (hτ : 0 ≤ τ)
    (hβ : ∀ s ∈ Icc 0 τ, ‖ex s X‖ ≤ Real.exp (s * β)) (m : ℕ) :
    ‖ex τ X * W - ∑ q ∈ Finset.range m, (τ ^ q / (q ! : ℝ)) • ((ad X)^[q] W * ex τ X)‖
      ≤ τ ^ m * ‖(ad X)^[m] W‖ * Real.exp (τ * β) := by
  have key : ∀ m : ℕ, ∀ V : 𝔸, ∀ s ∈ Icc 0 τ,
      ‖ex s X * V * ex (τ - s) X -
          ∑ q ∈ Finset.range m, (s ^ q / (q ! : ℝ)) • ((ad X)^[q] V * ex τ X)‖
        ≤ s ^ m * ‖(ad X)^[m] V‖ * Real.exp (τ * β) := by
    intro m
    induction m with
    | zero =>
      intro V s hs
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, one_mul,
        Function.iterate_zero, id]
      have h1 := hβ s hs
      have h2 := hβ (τ - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      calc ‖ex s X * V * ex (τ - s) X‖ ≤ ‖ex s X‖ * ‖V‖ * ‖ex (τ - s) X‖ := norm_mul₃_le
        _ ≤ Real.exp (s * β) * ‖V‖ * Real.exp ((τ - s) * β) := by gcongr
        _ = ‖V‖ * Real.exp (τ * β) := by
          rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; ring_nf
    | succ m ih =>
      intro V s hs
      set G : ℝ → 𝔸 := fun r => ex r X * V * ex (τ - r) X -
          ∑ q ∈ Finset.range (m + 1), (r ^ q / (q ! : ℝ)) • ((ad X)^[q] V * ex τ X) with hGdef
      set G' : ℝ → 𝔸 := fun r => ex r X * (ad X V) * ex (τ - r) X -
          ∑ q ∈ Finset.range m, (r ^ q / (q ! : ℝ)) • ((ad X)^[q] (ad X V) * ex τ X) with hG'def
      have hG : ∀ r, HasDerivAt G (G' r) r := by
        intro r
        have hprod : HasDerivAt (fun r => ex r X * V * ex (τ - r) X)
            (ex r X * (ad X V) * ex (τ - r) X) r := by
          have := ((hasDerivAt_ex X r).mul_const V).mul (hasDerivAt_ex_sub X τ r)
          refine this.congr_deriv ?_
          have hc := (commute_ex X r).eq
          simp only [ad]
          rw [hc]
          noncomm_ring
        have hsum : HasDerivAt (fun r => ∑ q ∈ Finset.range (m + 1),
              (r ^ q / (q ! : ℝ)) • ((ad X)^[q] V * ex τ X))
            (∑ q ∈ Finset.range m, (r ^ q / (q ! : ℝ)) • ((ad X)^[q] (ad X V) * ex τ X)) r := by
          have : (fun r : ℝ => ∑ q ∈ Finset.range (m + 1),
                (r ^ q / (q ! : ℝ)) • ((ad X)^[q] V * ex τ X)) =
              fun r => (∑ q ∈ Finset.range m,
                (r ^ (q + 1) / ((q + 1)! : ℝ)) • ((ad X)^[q + 1] V * ex τ X)) +
                (V * ex τ X) := by
            funext r
            rw [Finset.sum_range_succ']
            simp
          rw [this]
          apply HasDerivAt.add_const
          apply HasDerivAt.fun_sum
          intro q _
          have := hasDerivAt_polyterm q ((ad X)^[q + 1] V * ex τ X) r
          rw [Function.iterate_succ_apply] at this
          exact this
        exact hprod.sub hsum
      have hG0 : G 0 = 0 := by
        simp only [hGdef, ex_zero, sub_zero, one_mul]
        rw [Finset.sum_range_succ']
        simp
      have bound : ∀ r ∈ Ico 0 s, ‖G' r‖ ≤ s ^ m * ‖(ad X)^[m + 1] V‖ * Real.exp (τ * β) := by
        intro r hr
        have := ih (ad X V) r ⟨hr.1, by linarith [hr.2, hs.2]⟩
        rw [Function.iterate_succ_apply]
        calc ‖G' r‖ ≤ r ^ m * ‖(ad X)^[m] (ad X V)‖ * Real.exp (τ * β) := this
          _ ≤ s ^ m * ‖(ad X)^[m] (ad X V)‖ * Real.exp (τ * β) := by
            gcongr
            · exact hr.1
            · exact hr.2.le
      have := norm_image_sub_le_of_norm_deriv_le_segment' (f := G)
        (fun r _ => (hG r).hasDerivWithinAt) bound s ⟨hs.1, le_rfl⟩
      rw [hG0, sub_zero] at this
      calc ‖G s‖ ≤ s ^ m * ‖(ad X)^[m + 1] V‖ * Real.exp (τ * β) * (s - 0) := this
        _ = s ^ (m + 1) * ‖(ad X)^[m + 1] V‖ * Real.exp (τ * β) := by ring
  have := key m W τ ⟨hτ, le_rfl⟩
  simpa [ex_zero] using this

end TE

namespace TE

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]

/-- `Pr τ [x₀, …, x_{n-1}] = e^{τ x_{n-1}} ⋯ e^{τ x₀}` -/
def Pr (τ : ℝ) : List 𝔸 → 𝔸
  | [] => 1
  | x :: xs => Pr τ xs * ex τ x

/-- degree-`j` coefficient of moving `W` to the left through `Pr τ xs` -/
def D : List 𝔸 → ℕ → 𝔸 → 𝔸
  | [], j, W => if j = 0 then W else 0
  | x :: xs, j, W => ∑ i ∈ Finset.range (j + 1), D xs (j - i) ((1 / (i ! : ℝ)) • (ad x)^[i] W)

/-- remainder constant -/
def cb : List 𝔸 → 𝔸 → ℕ → ℝ
  | [], W, m => if m = 0 then ‖W‖ else 0
  | x :: xs, W, m =>
      (∑ i ∈ Finset.range m, cb xs ((1 / (i ! : ℝ)) • (ad x)^[i] W) (m - i)) + ‖(ad x)^[m] W‖

lemma triangle {M : Type*} [AddCommMonoid M] (f : ℕ → ℕ → M) (m : ℕ) :
    ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range (m - i), f i j =
      ∑ l ∈ Finset.range m, ∑ i ∈ Finset.range (l + 1), f i (l - i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : ∀ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1 - i), f i j =
        (∑ j ∈ Finset.range (m - i), f i j) + f i (m - i) := by
      intro i hi
      have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [show m + 1 - i = (m - i) + 1 by omega, Finset.sum_range_succ]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib,
      Finset.sum_range_succ (fun i => ∑ j ∈ Finset.range (m - i), f i j) m, Nat.sub_self,
      Finset.range_zero, Finset.sum_empty, add_zero, ih,
      Finset.sum_range_succ (fun l => ∑ i ∈ Finset.range (l + 1), f i (l - i)) m]

lemma Pr_zero (xs : List 𝔸) : Pr 0 xs = 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Pr, ih, ex_zero]

lemma norm_Pr_le [NormOneClass 𝔸] (b : 𝔸 → ℝ) (τ : ℝ) :
    ∀ xs : List 𝔸, (∀ x ∈ xs, ‖ex τ x‖ ≤ Real.exp (τ * b x)) →
      ‖Pr τ xs‖ ≤ Real.exp (τ * (xs.map b).sum)
  | [], _ => by simp [Pr]
  | x :: xs, h => by
    have h1 := norm_Pr_le b τ xs (fun y hy => h y (List.mem_cons_of_mem x hy))
    have h2 := h x List.mem_cons_self
    simp only [Pr, List.map_cons, List.sum_cons]
    calc ‖Pr τ xs * ex τ x‖ ≤ ‖Pr τ xs‖ * ‖ex τ x‖ := norm_mul_le _ _
      _ ≤ Real.exp (τ * (xs.map b).sum) * Real.exp (τ * b x) := by gcongr
      _ = Real.exp (τ * (b x + (xs.map b).sum)) := by rw [← Real.exp_add]; ring_nf

/-- Iterated moving lemma. -/
lemma moving [NormOneClass 𝔸] (b : 𝔸 → ℝ) (τ : ℝ) (hτ : 0 ≤ τ) :
    ∀ xs : List 𝔸, (∀ x ∈ xs, ∀ s ∈ Icc 0 τ, ‖ex s x‖ ≤ Real.exp (s * b x)) →
      ∀ (W : 𝔸) (m : ℕ),
      ‖Pr τ xs * W - ∑ j ∈ Finset.range m, τ ^ j • (D xs j W * Pr τ xs)‖ ≤
        τ ^ m * cb xs W m * Real.exp (τ * (xs.map b).sum)
  | [], _, W, m => by
    rcases m with _ | m
    · simp [Pr, cb]
    · rw [Finset.sum_range_succ']
      simp [Pr, D, cb]
  | x :: xs, hb, W, m => by
    have hbx : ∀ s ∈ Icc 0 τ, ‖ex s x‖ ≤ Real.exp (s * b x) := hb x List.mem_cons_self
    have hbxs : ∀ y ∈ xs, ∀ s ∈ Icc 0 τ, ‖ex s y‖ ≤ Real.exp (s * b y) :=
      fun y hy => hb y (List.mem_cons_of_mem x hy)
    set e := ex τ x with he
    set P := Pr τ xs with hP
    set Wi : ℕ → 𝔸 := fun i => (1 / (i ! : ℝ)) • (ad x)^[i] W with hWi
    set Q := e * W - ∑ q ∈ Finset.range m, (τ ^ q / (q ! : ℝ)) • ((ad x)^[q] W * e) with hQ
    set R : ℕ → 𝔸 := fun i =>
      P * Wi i - ∑ j ∈ Finset.range (m - i), τ ^ j • (D xs j (Wi i) * P) with hR
    have hQb : ‖Q‖ ≤ τ ^ m * ‖(ad x)^[m] W‖ * Real.exp (τ * b x) :=
      onestep x W (b x) τ hτ hbx m
    have hRb : ∀ i, ‖R i‖ ≤ τ ^ (m - i) * cb xs (Wi i) (m - i) *
        Real.exp (τ * (xs.map b).sum) := fun i => moving b τ hτ xs hbxs (Wi i) (m - i)
    have hPb : ‖P‖ ≤ Real.exp (τ * (xs.map b).sum) :=
      norm_Pr_le b τ xs (fun y hy => hbxs y hy τ ⟨hτ, le_rfl⟩)
    have heb : ‖e‖ ≤ Real.exp (τ * b x) := hbx τ ⟨hτ, le_rfl⟩
    -- the identity
    have hid : Pr τ (x :: xs) * W -
        ∑ l ∈ Finset.range m, τ ^ l • (D (x :: xs) l W * Pr τ (x :: xs)) =
        (∑ i ∈ Finset.range m, τ ^ i • (R i * e)) + P * Q := by
      have hPx : Pr τ (x :: xs) = P * e := rfl
      have heW : e * W = (∑ q ∈ Finset.range m, (τ ^ q / (q ! : ℝ)) • ((ad x)^[q] W * e)) + Q := by
        rw [hQ]; abel
      have hterm : ∀ i ∈ Finset.range m,
          P * ((τ ^ i / (i ! : ℝ)) • ((ad x)^[i] W * e)) =
            (∑ j ∈ Finset.range (m - i), τ ^ (i + j) • (D xs j (Wi i) * (P * e))) +
              τ ^ i • (R i * e) := by
        intro i _
        have h1 : P * ((τ ^ i / (i ! : ℝ)) • ((ad x)^[i] W * e)) = τ ^ i • ((P * Wi i) * e) := by
          simp only [hWi, mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]
          congr 1
          ring
        have h2 : P * Wi i = (∑ j ∈ Finset.range (m - i), τ ^ j • (D xs j (Wi i) * P)) + R i := by
          simp only [hR]; abel
        rw [h1, h2, add_mul, smul_add, Finset.sum_mul, Finset.smul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        rw [smul_mul_assoc, smul_smul, ← pow_add, mul_assoc]
      have hD : ∀ l, D (x :: xs) l W = ∑ i ∈ Finset.range (l + 1), D xs (l - i) (Wi i) := by
        intro l; rfl
      rw [hPx, mul_assoc, heW, mul_add, Finset.mul_sum, Finset.sum_congr rfl hterm,
        Finset.sum_add_distrib]
      have htri := triangle (fun i j => τ ^ (i + j) • (D xs j (Wi i) * (P * e))) m
      rw [htri]
      have hl : ∀ l ∈ Finset.range m, τ ^ l • (D (x :: xs) l W * (P * e)) =
          ∑ i ∈ Finset.range (l + 1), τ ^ (i + (l - i)) • (D xs (l - i) (Wi i) * (P * e)) := by
        intro l _
        rw [hD, Finset.sum_mul, Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        have : i + (l - i) = l := by
          have := Finset.mem_range.mp hi; omega
        rw [this]
      rw [Finset.sum_congr rfl hl]
      abel
    rw [hid]
    have hsum : ‖∑ i ∈ Finset.range m, τ ^ i • (R i * e)‖ ≤
        ∑ i ∈ Finset.range m, τ ^ m * cb xs (Wi i) (m - i) *
          Real.exp (τ * (xs.map b).sum) * Real.exp (τ * b x) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
      intro i hi
      have him : i < m := Finset.mem_range.mp hi
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hτ i)]
      calc τ ^ i * ‖R i * e‖ ≤ τ ^ i * (‖R i‖ * ‖e‖) := by
            gcongr; exact norm_mul_le _ _
        _ ≤ τ ^ i * ((τ ^ (m - i) * cb xs (Wi i) (m - i) * Real.exp (τ * (xs.map b).sum)) *
              Real.exp (τ * b x)) := by
            gcongr
            · exact (norm_nonneg _).trans (hRb i)
            · exact hRb i
        _ = τ ^ m * cb xs (Wi i) (m - i) * Real.exp (τ * (xs.map b).sum) *
              Real.exp (τ * b x) := by
            rw [show m = i + (m - i) by omega, pow_add]
            simp only [Nat.add_sub_cancel_left]
            ring
    have hPQ : ‖P * Q‖ ≤ Real.exp (τ * (xs.map b).sum) *
        (τ ^ m * ‖(ad x)^[m] W‖ * Real.exp (τ * b x)) :=
      (norm_mul_le _ _).trans (by gcongr)
    calc ‖(∑ i ∈ Finset.range m, τ ^ i • (R i * e)) + P * Q‖
        ≤ ‖∑ i ∈ Finset.range m, τ ^ i • (R i * e)‖ + ‖P * Q‖ := norm_add_le _ _
      _ ≤ (∑ i ∈ Finset.range m, τ ^ m * cb xs (Wi i) (m - i) *
            Real.exp (τ * (xs.map b).sum) * Real.exp (τ * b x)) +
          Real.exp (τ * (xs.map b).sum) * (τ ^ m * ‖(ad x)^[m] W‖ * Real.exp (τ * b x)) :=
          add_le_add hsum hPQ
      _ = τ ^ m * cb (x :: xs) W m * Real.exp (τ * ((x :: xs).map b).sum) := by
        simp only [cb, List.map_cons, List.sum_cons]
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
        rw [show τ * (b x + (xs.map b).sum) = τ * (xs.map b).sum + τ * b x by ring, Real.exp_add]
        ring

/-- derivative of `Pr` -/
def dPr (τ : ℝ) : List 𝔸 → 𝔸
  | [] => 0
  | x :: xs => dPr τ xs * ex τ x + Pr τ xs * x * ex τ x

lemma hasDerivAt_Pr (τ : ℝ) : ∀ xs : List 𝔸, HasDerivAt (fun s => Pr s xs) (dPr τ xs) τ
  | [] => by simpa [Pr, dPr] using hasDerivAt_const τ (1 : 𝔸)
  | x :: xs => by
    have := (hasDerivAt_Pr τ xs).mul (hasDerivAt_ex x τ)
    refine this.congr_deriv ?_
    simp [dPr, mul_assoc]

/-- coefficients of the polynomial part -/
def coef : List 𝔸 → ℕ → 𝔸
  | [], _ => 0
  | x :: xs, j => coef xs j + D xs j x

/-- total remainder constant -/
def cc (p : ℕ) : List 𝔸 → ℝ
  | [] => 0
  | x :: xs => cc p xs + cb xs x p

lemma decomp [NormOneClass 𝔸] (b : 𝔸 → ℝ) (τ : ℝ) (hτ : 0 ≤ τ) (p : ℕ) :
    ∀ xs : List 𝔸, (∀ x ∈ xs, ∀ s ∈ Icc 0 τ, ‖ex s x‖ ≤ Real.exp (s * b x)) →
      ‖dPr τ xs - (∑ j ∈ Finset.range p, τ ^ j • coef xs j) * Pr τ xs‖ ≤
        τ ^ p * cc p xs * Real.exp (τ * (xs.map b).sum)
  | [], _ => by simp [dPr, coef, cc]
  | x :: xs, hb => by
    have hbx : ∀ s ∈ Icc 0 τ, ‖ex s x‖ ≤ Real.exp (s * b x) := hb x List.mem_cons_self
    have hbxs : ∀ y ∈ xs, ∀ s ∈ Icc 0 τ, ‖ex s y‖ ≤ Real.exp (s * b y) :=
      fun y hy => hb y (List.mem_cons_of_mem x hy)
    have ih := decomp b τ hτ p xs hbxs
    have hm := moving b τ hτ xs hbxs x p
    have heb : ‖ex τ x‖ ≤ Real.exp (τ * b x) := hbx τ ⟨hτ, le_rfl⟩
    have hid : dPr τ (x :: xs) - (∑ j ∈ Finset.range p, τ ^ j • coef (x :: xs) j) * Pr τ (x :: xs)
        = (dPr τ xs - (∑ j ∈ Finset.range p, τ ^ j • coef xs j) * Pr τ xs) * ex τ x +
          (Pr τ xs * x - ∑ j ∈ Finset.range p, τ ^ j • (D xs j x * Pr τ xs)) * ex τ x := by
      simp only [dPr, coef, Pr, smul_add, Finset.sum_add_distrib, add_mul, sub_mul,
        Finset.sum_mul, smul_mul_assoc, mul_assoc]
      abel
    rw [hid]
    calc _ ≤ ‖(dPr τ xs - (∑ j ∈ Finset.range p, τ ^ j • coef xs j) * Pr τ xs) * ex τ x‖ +
          ‖(Pr τ xs * x - ∑ j ∈ Finset.range p, τ ^ j • (D xs j x * Pr τ xs)) * ex τ x‖ :=
          norm_add_le _ _
      _ ≤ (τ ^ p * cc p xs * Real.exp (τ * (xs.map b).sum)) * Real.exp (τ * b x) +
          (τ ^ p * cb xs x p * Real.exp (τ * (xs.map b).sum)) * Real.exp (τ * b x) := by
          gcongr
          · exact (norm_mul_le _ _).trans (mul_le_mul ih heb (norm_nonneg _)
              ((norm_nonneg _).trans ih))
          · exact (norm_mul_le _ _).trans (mul_le_mul hm heb (norm_nonneg _)
              ((norm_nonneg _).trans hm))
      _ = τ ^ p * cc p (x :: xs) * Real.exp (τ * ((x :: xs).map b).sum) := by
          simp only [cc, List.map_cons, List.sum_cons]
          rw [show τ * (b x + (xs.map b).sum) = τ * (xs.map b).sum + τ * b x by ring,
            Real.exp_add]
          ring

end TE

namespace TE

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]

lemma exp_add_comm' {x y : 𝔸} (h : Commute x y) :
    NormedSpace.exp (x + y) = NormedSpace.exp x * NormedSpace.exp y :=
  NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) h
    ((NormedSpace.expSeries_radius_eq_top ℂ 𝔸).symm ▸ edist_lt_top _ _)
    ((NormedSpace.expSeries_radius_eq_top ℂ 𝔸).symm ▸ edist_lt_top _ _)

lemma ex_neg_mul (τ : ℝ) (H : 𝔸) : ex τ (-H) * ex τ H = 1 := by
  unfold ex
  rw [smul_neg, ← exp_add_comm' ((Commute.refl _).neg_left), neg_add_cancel,
    NormedSpace.exp_zero]

lemma ex_mul_neg (τ : ℝ) (H : 𝔸) : ex τ H * ex τ (-H) = 1 := by
  unfold ex
  rw [smul_neg, ← exp_add_comm' ((Commute.refl _).neg_right), add_neg_cancel,
    NormedSpace.exp_zero]

lemma norm_ex_sub_one [NormOneClass 𝔸] (X : 𝔸) {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖ex τ X - 1‖ ≤ τ * (‖X‖ * Real.exp (τ * ‖X‖)) := by
  have := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun s => ex s X)
    (f' := fun s => X * ex s X) (C := ‖X‖ * Real.exp (τ * ‖X‖)) (a := 0) (b := τ)
    (fun s _ => (hasDerivAt_ex X s).hasDerivWithinAt)
    (fun s hs => by
      calc ‖X * ex s X‖ ≤ ‖X‖ * ‖ex s X‖ := norm_mul_le _ _
        _ ≤ ‖X‖ * Real.exp (s * ‖X‖) := by gcongr; exact norm_ex_le X hs.1
        _ ≤ ‖X‖ * Real.exp (τ * ‖X‖) := by gcongr; exact hs.2.le)
    τ ⟨hτ, le_rfl⟩
  simp only [ex_zero, sub_zero] at this
  calc _ ≤ _ := this
    _ = _ := by ring

lemma sum_norm_nonneg (xs : List 𝔸) : 0 ≤ (xs.map (‖·‖)).sum :=
  List.sum_nonneg (by intro a ha; obtain ⟨y, _, rfl⟩ := List.mem_map.mp ha; exact norm_nonneg _)

lemma norm_Pr_sub_one [NormOneClass 𝔸] {τ : ℝ} (hτ : 0 ≤ τ) : ∀ xs : List 𝔸,
    ‖Pr τ xs - 1‖ ≤ τ * (xs.map (‖·‖)).sum * Real.exp (τ * (xs.map (‖·‖)).sum)
  | [] => by simp [Pr]
  | x :: xs => by
    have ih := norm_Pr_sub_one hτ xs
    have hS := sum_norm_nonneg xs
    have h1 : Pr τ (x :: xs) - 1 = (Pr τ xs - 1) * ex τ x + (ex τ x - 1) := by
      simp only [Pr]; noncomm_ring
    have he := norm_ex_le x hτ
    have he1 := norm_ex_sub_one x hτ
    rw [h1]
    simp only [List.map_cons, List.sum_cons]
    have hexp1 : Real.exp (τ * ‖x‖) ≤ Real.exp (τ * (‖x‖ + (xs.map (‖·‖)).sum)) := by
      gcongr; linarith
    calc ‖(Pr τ xs - 1) * ex τ x + (ex τ x - 1)‖
        ≤ ‖Pr τ xs - 1‖ * ‖ex τ x‖ + ‖ex τ x - 1‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) le_rfl)
      _ ≤ (τ * (xs.map (‖·‖)).sum * Real.exp (τ * (xs.map (‖·‖)).sum)) * Real.exp (τ * ‖x‖) +
          τ * (‖x‖ * Real.exp (τ * ‖x‖)) := by gcongr
      _ = τ * (xs.map (‖·‖)).sum * Real.exp (τ * (‖x‖ + (xs.map (‖·‖)).sum)) +
          τ * ‖x‖ * Real.exp (τ * ‖x‖) := by
          rw [show τ * (‖x‖ + (xs.map (‖·‖)).sum) = τ * (xs.map (‖·‖)).sum + τ * ‖x‖ by ring,
            Real.exp_add]; ring
      _ ≤ τ * (xs.map (‖·‖)).sum * Real.exp (τ * (‖x‖ + (xs.map (‖·‖)).sum)) +
          τ * ‖x‖ * Real.exp (τ * (‖x‖ + (xs.map (‖·‖)).sum)) := by gcongr
      _ = τ * (‖x‖ + (xs.map (‖·‖)).sum) * Real.exp (τ * (‖x‖ + (xs.map (‖·‖)).sum)) := by ring

lemma le_zero_of_le_mul (a L δ : ℝ) (hδ : 0 < δ) (h : ∀ s ∈ Ioc 0 δ, a ≤ L * s) : a ≤ 0 := by
  by_contra ha
  push Not at ha
  rcases le_or_gt L 0 with hL | hL
  · have := h δ ⟨hδ, le_rfl⟩
    nlinarith
  · set s := min δ (a / (2 * L)) with hs
    have hs0 : 0 < s := lt_min hδ (by positivity)
    have hs1 : s ≤ a / (2 * L) := min_le_right _ _
    have h2 := h s ⟨hs0, min_le_left _ _⟩
    have h3 : L * s ≤ a / 2 := by
      calc L * s ≤ L * (a / (2 * L)) := by gcongr
        _ = a / 2 := by field_simp
    linarith

lemma sum_ite_zero_smul (τ : ℝ) (H : 𝔸) {p : ℕ} (hp : 0 < p) :
    ∑ i ∈ Finset.range p, τ ^ i • (if i = 0 then H else 0) = H := by
  simp only [smul_ite, smul_zero]
  rw [Finset.sum_ite_eq' (Finset.range p) 0 (fun i => τ ^ i • H)]
  simp [Finset.mem_range, hp]

/-- The order condition forces the polynomial part to equal `H`. -/
lemma coef_vanish [NormOneClass 𝔸] (xs : List 𝔸) (H : 𝔸) (p : ℕ) (c₀ t₀ : ℝ) (hc₀ : 0 ≤ c₀)
    (ht₀ : 0 < t₀)
    (hord : ∀ τ ∈ Icc 0 t₀, ‖Pr τ xs - ex τ H‖ ≤ c₀ * τ ^ (p + 1)) :
    ∀ j < p, coef xs j - (if j = 0 then H else 0) = 0 := by
  set d : ℕ → 𝔸 := fun i => coef xs i - (if i = 0 then H else 0) with hd
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj
  have hdz : ∀ i < j, d i = 0 := fun i hi => ih i hi (by omega)
  set S := (xs.map (‖·‖)).sum with hSdef
  have hS : 0 ≤ S := sum_norm_nonneg xs
  set Dsum := ∑ i ∈ Finset.range p, ‖d i‖ with hDsum
  have hDsum0 : 0 ≤ Dsum := Finset.sum_nonneg (fun i _ => norm_nonneg _)
  set δ := min 1 t₀ with hδ
  have hδ0 : 0 < δ := lt_min one_pos ht₀
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδt : δ ≤ t₀ := min_le_right _ _
  -- polynomial facts
  set Pol : ℝ → 𝔸 := fun τ => ∑ i ∈ Finset.range p, τ ^ i • coef xs i with hPol
  have hQ : ∀ τ : ℝ, Pol τ - H = ∑ i ∈ Finset.range p, τ ^ i • d i := by
    intro τ
    simp only [hPol, hd, smul_sub, Finset.sum_sub_distrib]
    rw [sum_ite_zero_smul τ H (by omega)]
  have hQb : ∀ τ ∈ Icc (0:ℝ) 1, ‖Pol τ - H‖ ≤ τ ^ j * Dsum := by
    intro τ hτ
    rw [hQ, hDsum, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro i _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hτ.1 i)]
    rcases lt_or_ge i j with hij | hij
    · rw [hdz i hij]; simp only [norm_zero, mul_zero]; exact le_refl _
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hτ.1 hτ.2 hij) (norm_nonneg _)
  have hQb2 : ∀ τ ∈ Icc (0:ℝ) 1, ‖Pol τ - H - τ ^ j • d j‖ ≤ τ ^ (j + 1) * Dsum := by
    intro τ hτ
    have hsplit : Pol τ - H - τ ^ j • d j =
        ∑ i ∈ Finset.range p, (τ ^ i • d i - if i = j then τ ^ i • d i else 0) := by
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' (Finset.range p) j (fun i => τ ^ i • d i),
        if_pos (Finset.mem_range.mpr hj), hQ]
    rw [hsplit, hDsum, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro i _
    by_cases hij : i = j
    · subst hij; simp only [if_true, sub_self, norm_zero]
      exact mul_nonneg (pow_nonneg hτ.1 _) (norm_nonneg _)
    · rw [if_neg hij, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hτ.1 i)]
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · rw [hdz i hlt]; simp only [norm_zero, mul_zero]; exact le_refl _
      · exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hτ.1 hτ.2 hgt) (norm_nonneg _)
  -- the functions
  set g : ℝ → 𝔸 := fun τ => ex τ (-H) * Pr τ xs with hg
  set v : 𝔸 := ((j ! : ℝ)) • d j with hv
  set Φ : ℝ → 𝔸 := fun τ => g τ - 1 - (τ ^ (j + 1) / ((j + 1)! : ℝ)) • v with hΦ
  set Φ' : ℝ → 𝔸 := fun τ => ex τ (-H) * (dPr τ xs - H * Pr τ xs) - τ ^ j • d j with hΦ'
  have hΦd : ∀ τ, HasDerivAt Φ (Φ' τ) τ := by
    intro τ
    have h1 := (hasDerivAt_ex (-H) τ).mul (hasDerivAt_Pr τ xs)
    have h2 := (h1.sub_const (1 : 𝔸)).sub (hasDerivAt_polyterm j v τ)
    refine h2.congr_deriv ?_
    have hc := (commute_ex (-H) τ).eq
    have hv' : (τ ^ j / (j ! : ℝ)) • v = τ ^ j • d j := by
      rw [hv, smul_smul]
      congr 1
      have : (j ! : ℝ) ≠ 0 := by positivity
      field_simp
    rw [hv', hΦ']
    simp only []
    rw [hc]
    noncomm_ring
  have hΦ0 : Φ 0 = 0 := by
    simp [hΦ, hg, ex_zero, Pr_zero]
  -- bound on Φ'
  set K := ‖H‖ * Real.exp ‖H‖ * Dsum * Real.exp S + Dsum * S * Real.exp S + Dsum +
    Real.exp ‖H‖ * |cc p xs| * Real.exp S with hK
  have hK0 : 0 ≤ K := by positivity
  have hΦ'b : ∀ τ ∈ Icc (0:ℝ) 1, ‖Φ' τ‖ ≤ K * τ ^ (j + 1) := by
    intro τ hτ
    have hτ0 := hτ.1
    have hτ1 := hτ.2
    have hid : Φ' τ = (ex τ (-H) - 1) * (Pol τ - H) * Pr τ xs + (Pol τ - H) * (Pr τ xs - 1) +
        ((Pol τ - H) - τ ^ j • d j) + ex τ (-H) * (dPr τ xs - Pol τ * Pr τ xs) := by
      simp only [hΦ']
      noncomm_ring
    set E := ex τ (-H)
    set Pτ := Pr τ xs
    set Q := Pol τ - H
    set Rt := dPr τ xs - Pol τ * Pτ
    have hRt : ‖Rt‖ ≤ τ ^ p * cc p xs * Real.exp (τ * S) :=
      decomp (fun x => ‖x‖) τ hτ0 p xs (fun x _ s hs => norm_ex_le x hs.1)
    have hE1 : ‖E - 1‖ ≤ τ * (‖H‖ * Real.exp ‖H‖) := by
      have := norm_ex_sub_one (-H) hτ0
      rw [norm_neg] at this
      calc ‖E - 1‖ ≤ τ * (‖H‖ * Real.exp (τ * ‖H‖)) := this
        _ ≤ τ * (‖H‖ * Real.exp ‖H‖) := by
          gcongr; nlinarith [norm_nonneg H]
    have hE : ‖E‖ ≤ Real.exp ‖H‖ := by
      have := norm_ex_le (-H) hτ0
      rw [norm_neg] at this
      calc ‖E‖ ≤ Real.exp (τ * ‖H‖) := this
        _ ≤ Real.exp ‖H‖ := by gcongr; nlinarith [norm_nonneg H]
    have hP : ‖Pτ‖ ≤ Real.exp S := by
      have := norm_Pr_le (fun x => ‖x‖) τ xs (fun x _ => norm_ex_le x hτ0)
      calc ‖Pτ‖ ≤ Real.exp (τ * S) := this
        _ ≤ Real.exp S := by gcongr; nlinarith
    have hP1 : ‖Pτ - 1‖ ≤ τ * S * Real.exp S := by
      have := norm_Pr_sub_one hτ0 xs
      calc ‖Pτ - 1‖ ≤ τ * S * Real.exp (τ * S) := this
        _ ≤ τ * S * Real.exp S :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (mul_nonneg hτ0 hS)
    have hQ1 := hQb τ hτ
    have hQ2 := hQb2 τ hτ
    have hRt' : ‖Rt‖ ≤ τ ^ (j + 1) * (|cc p xs| * Real.exp S) := by
      calc ‖Rt‖ ≤ τ ^ p * cc p xs * Real.exp (τ * S) := hRt
        _ ≤ τ ^ p * |cc p xs| * Real.exp S := by
          gcongr
          · exact le_abs_self _
          · nlinarith
        _ ≤ τ ^ (j + 1) * |cc p xs| * Real.exp S := by
          have := pow_le_pow_of_le_one hτ0 hτ1 (show j + 1 ≤ p by omega)
          have h2 : 0 ≤ |cc p xs| * Real.exp S := by positivity
          nlinarith
        _ = _ := by ring
    rw [hid]
    have hpos1 : 0 ≤ τ ^ j := pow_nonneg hτ0 j
    calc ‖(E - 1) * Q * Pτ + Q * (Pτ - 1) + (Q - τ ^ j • d j) + E * Rt‖
        ≤ ‖E - 1‖ * ‖Q‖ * ‖Pτ‖ + ‖Q‖ * ‖Pτ - 1‖ + ‖Q - τ ^ j • d j‖ + ‖E‖ * ‖Rt‖ := by
          refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
            ((norm_add_le _ _).trans (add_le_add norm_mul₃_le (norm_mul_le _ _))) le_rfl))
            (norm_mul_le _ _))
      _ ≤ (τ * (‖H‖ * Real.exp ‖H‖)) * (τ ^ j * Dsum) * Real.exp S +
          (τ ^ j * Dsum) * (τ * S * Real.exp S) + τ ^ (j + 1) * Dsum +
          Real.exp ‖H‖ * (τ ^ (j + 1) * (|cc p xs| * Real.exp S)) := by
          gcongr
      _ = K * τ ^ (j + 1) := by rw [hK, pow_succ]; ring
  -- mean value
  have hmain : ∀ s ∈ Ioc 0 δ,
      ((j ! : ℝ) / ((j + 1)! : ℝ)) * ‖d j‖ ≤ ((K + Real.exp ‖H‖ * c₀) * 1) * s := by
    intro s hs
    have hs0 : 0 < s := hs.1
    have hs1 : s ≤ 1 := hs.2.trans hδ1
    have hMV := norm_image_sub_le_of_norm_deriv_le_segment' (f := Φ) (f' := Φ')
      (C := K * s ^ (j + 1)) (a := 0) (b := s)
      (fun r _ => (hΦd r).hasDerivWithinAt)
      (fun r hr => (hΦ'b r ⟨hr.1, by linarith [hr.2]⟩).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1 hr.2.le _) hK0)) s ⟨hs0.le, le_rfl⟩
    rw [hΦ0, sub_zero, sub_zero] at hMV
    have hg1 : ‖g s - 1‖ ≤ Real.exp ‖H‖ * c₀ * s ^ (j + 2) := by
      have hid : g s - 1 = ex s (-H) * (Pr s xs - ex s H) := by
        simp only [hg, mul_sub, ex_neg_mul]
      rw [hid]
      have hE : ‖ex s (-H)‖ ≤ Real.exp ‖H‖ := by
        have := norm_ex_le (-H) hs0.le
        rw [norm_neg] at this
        calc ‖ex s (-H)‖ ≤ Real.exp (s * ‖H‖) := this
          _ ≤ Real.exp ‖H‖ := by gcongr; nlinarith [norm_nonneg H]
      have ho := hord s ⟨hs0.le, hs.2.trans hδt⟩
      calc ‖ex s (-H) * (Pr s xs - ex s H)‖ ≤ ‖ex s (-H)‖ * ‖Pr s xs - ex s H‖ := norm_mul_le _ _
        _ ≤ Real.exp ‖H‖ * (c₀ * s ^ (p + 1)) := by gcongr
        _ ≤ Real.exp ‖H‖ * (c₀ * s ^ (j + 2)) := by
          have := pow_le_pow_of_le_one hs0.le hs1 (show j + 2 ≤ p + 1 by omega)
          have h2 : 0 ≤ Real.exp ‖H‖ * c₀ := by positivity
          nlinarith
        _ = _ := by ring
    have hvn : ‖(s ^ (j + 1) / ((j + 1)! : ℝ)) • v‖ =
        s ^ (j + 1) * (((j ! : ℝ) / ((j + 1)! : ℝ)) * ‖d j‖) := by
      rw [hv, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      ring
    have hvid : (s ^ (j + 1) / ((j + 1)! : ℝ)) • v = (g s - 1) - Φ s := by
      simp only [hΦ]; abel
    have hle : s ^ (j + 1) * (((j ! : ℝ) / ((j + 1)! : ℝ)) * ‖d j‖) ≤
        s ^ (j + 1) * ((K + Real.exp ‖H‖ * c₀) * s) := by
      rw [← hvn, hvid]
      calc ‖(g s - 1) - Φ s‖ ≤ ‖g s - 1‖ + ‖Φ s‖ := norm_sub_le _ _
        _ ≤ Real.exp ‖H‖ * c₀ * s ^ (j + 2) + K * s ^ (j + 1) * s := add_le_add hg1 hMV
        _ = s ^ (j + 1) * ((K + Real.exp ‖H‖ * c₀) * s) := by ring
    have := le_of_mul_le_mul_left hle (pow_pos hs0 (j + 1))
    linarith
  have h0 := le_zero_of_le_mul _ _ δ hδ0 hmain
  have hc : 0 < (j ! : ℝ) / ((j + 1)! : ℝ) := by positivity
  have : ‖d j‖ ≤ 0 := by
    by_contra hcon
    push Not at hcon
    have := mul_pos hc hcon
    linarith
  exact norm_le_zero_iff.mp this

end TE

namespace TE

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]

theorem core_bound [NormOneClass 𝔸] (xs : List 𝔸) (H : 𝔸) (p : ℕ) (b : 𝔸 → ℝ) (βH t : ℝ)
    (ht : 0 ≤ t) (hb0 : ∀ x ∈ xs, 0 ≤ b x) (hβH : 0 ≤ βH)
    (hb : ∀ x ∈ xs, ∀ s ∈ Icc 0 t, ‖ex s x‖ ≤ Real.exp (s * b x))
    (hH1 : ∀ s ∈ Icc 0 t, ‖ex s H‖ ≤ Real.exp (s * βH))
    (hH2 : ∀ s ∈ Icc 0 t, ‖ex s (-H)‖ ≤ Real.exp (s * βH))
    (hpol : 1 ≤ p → ∀ j < p, coef xs j - (if j = 0 then H else 0) = 0)
    (Kc : ℝ) (hKc0 : 0 ≤ Kc) (hKc : cc p xs + (if p = 0 then ‖H‖ else 0) ≤ Kc) :
    ‖Pr t xs - ex t H‖ ≤ t ^ (p + 1) * Kc * Real.exp (t * (βH + (xs.map b).sum)) ∧
    ‖ex t (-H) * Pr t xs - 1‖ ≤ t ^ (p + 1) * Kc * Real.exp (t * (βH + (xs.map b).sum)) := by
  set Sb := (xs.map b).sum with hSb
  have hSb0 : 0 ≤ Sb := List.sum_nonneg (by
    intro a ha; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha; exact hb0 y hy)
  -- bound on F
  have hF : ∀ τ ∈ Icc 0 t, ‖dPr τ xs - H * Pr τ xs‖ ≤ τ ^ p * Kc * Real.exp (τ * Sb) := by
    intro τ hτ
    have hb' : ∀ x ∈ xs, ∀ s ∈ Icc 0 τ, ‖ex s x‖ ≤ Real.exp (s * b x) :=
      fun x hx s hs => hb x hx s ⟨hs.1, hs.2.trans hτ.2⟩
    have hdec := decomp b τ hτ.1 p xs hb'
    have hPn : ‖Pr τ xs‖ ≤ Real.exp (τ * Sb) :=
      norm_Pr_le b τ xs (fun x hx => hb' x hx τ ⟨hτ.1, le_rfl⟩)
    have hcc0 : 0 ≤ cc p xs * Real.exp (τ * Sb) ∨ True := Or.inr trivial
    rcases Nat.eq_zero_or_pos p with hp | hp
    · subst hp
      simp only [Finset.range_zero, Finset.sum_empty, zero_mul, sub_zero, pow_zero,
        one_mul] at hdec ⊢
      simp only [if_true] at hKc
      calc ‖dPr τ xs - H * Pr τ xs‖ ≤ ‖dPr τ xs‖ + ‖H * Pr τ xs‖ := norm_sub_le _ _
        _ ≤ cc 0 xs * Real.exp (τ * Sb) + ‖H‖ * Real.exp (τ * Sb) := by
          gcongr
          exact (norm_mul_le _ _).trans (by gcongr)
        _ = (cc 0 xs + ‖H‖) * Real.exp (τ * Sb) := by ring
        _ ≤ Kc * Real.exp (τ * Sb) := by gcongr
    · have hP : (∑ j ∈ Finset.range p, τ ^ j • coef xs j) = H := by
        have : ∀ j ∈ Finset.range p, τ ^ j • coef xs j = τ ^ j • (if j = 0 then H else 0) := by
          intro j hj
          rw [sub_eq_zero.mp (hpol hp j (Finset.mem_range.mp hj))]
        rw [Finset.sum_congr rfl this, sum_ite_zero_smul τ H hp]
      rw [hP] at hdec
      have hpne : p ≠ 0 := by omega
      simp only [hpne, if_false, add_zero] at hKc
      calc ‖dPr τ xs - H * Pr τ xs‖ ≤ τ ^ p * cc p xs * Real.exp (τ * Sb) := hdec
        _ ≤ τ ^ p * Kc * Real.exp (τ * Sb) := by
          have := pow_nonneg hτ.1 p
          gcongr
  have hmono : ∀ τ ∈ Icc 0 t, Real.exp (τ * βH) * (τ ^ p * Kc * Real.exp (τ * Sb)) ≤
      t ^ p * Kc * Real.exp (t * (βH + Sb)) := by
    intro τ hτ
    have h1 : τ ^ p ≤ t ^ p := pow_le_pow_left₀ hτ.1 hτ.2 p
    have h2 : Real.exp (τ * βH) * Real.exp (τ * Sb) ≤ Real.exp (t * (βH + Sb)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [hτ.1, hτ.2]
    calc Real.exp (τ * βH) * (τ ^ p * Kc * Real.exp (τ * Sb)) =
        (τ ^ p * Kc) * (Real.exp (τ * βH) * Real.exp (τ * Sb)) := by ring
      _ ≤ (t ^ p * Kc) * Real.exp (t * (βH + Sb)) := by
          gcongr
      _ = _ := by ring
  constructor
  · -- additive error
    set h : ℝ → 𝔸 := fun τ => ex (t - τ) H * Pr τ xs with hh
    have hd : ∀ τ, HasDerivAt h (ex (t - τ) H * (dPr τ xs - H * Pr τ xs)) τ := by
      intro τ
      have := (hasDerivAt_ex_sub H t τ).mul (hasDerivAt_Pr τ xs)
      refine this.congr_deriv ?_
      have hc := (commute_ex H (t - τ)).eq
      rw [mul_sub, ← mul_assoc, ← hc]
      noncomm_ring
    have hbd : ∀ τ ∈ Ico 0 t, ‖ex (t - τ) H * (dPr τ xs - H * Pr τ xs)‖ ≤
        t ^ p * Kc * Real.exp (t * (βH + Sb)) := by
      intro τ hτ
      have hτ' : τ ∈ Icc 0 t := ⟨hτ.1, hτ.2.le⟩
      have hE : ‖ex (t - τ) H‖ ≤ Real.exp (τ * βH) * Real.exp ((t - τ) * βH) /
          Real.exp (τ * βH) := by
        rw [mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
        exact hH1 (t - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
      have hE' : ‖ex (t - τ) H‖ ≤ Real.exp (t * βH) := by
        calc ‖ex (t - τ) H‖ ≤ Real.exp ((t - τ) * βH) :=
              hH1 (t - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
          _ ≤ Real.exp (t * βH) := by
              apply Real.exp_le_exp.mpr; nlinarith [hτ.1]
      have h1 : τ ^ p ≤ t ^ p := pow_le_pow_left₀ hτ.1 hτ.2.le p
      have h2 : Real.exp (t * βH) * Real.exp (τ * Sb) ≤ Real.exp (t * (βH + Sb)) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith [hτ.1, hτ.2]
      calc ‖ex (t - τ) H * (dPr τ xs - H * Pr τ xs)‖
          ≤ ‖ex (t - τ) H‖ * ‖dPr τ xs - H * Pr τ xs‖ := norm_mul_le _ _
        _ ≤ Real.exp (t * βH) * (τ ^ p * Kc * Real.exp (τ * Sb)) := by
            gcongr
            exact hF τ hτ'
        _ = (τ ^ p * Kc) * (Real.exp (t * βH) * Real.exp (τ * Sb)) := by ring
        _ ≤ (t ^ p * Kc) * Real.exp (t * (βH + Sb)) := by gcongr
        _ = _ := by ring
    have hMV := norm_image_sub_le_of_norm_deriv_le_segment' (f := h)
      (fun τ _ => (hd τ).hasDerivWithinAt) hbd t ⟨ht, le_rfl⟩
    have ht1 : h t = Pr t xs := by simp [hh, ex_zero]
    have ht0 : h 0 = ex t H := by simp [hh, Pr_zero]
    rw [ht1, ht0] at hMV
    calc ‖Pr t xs - ex t H‖ ≤ t ^ p * Kc * Real.exp (t * (βH + Sb)) * (t - 0) := hMV
      _ = _ := by ring
  · -- multiplicative error
    set g : ℝ → 𝔸 := fun τ => ex τ (-H) * Pr τ xs with hg
    have hd : ∀ τ, HasDerivAt g (ex τ (-H) * (dPr τ xs - H * Pr τ xs)) τ := by
      intro τ
      have := (hasDerivAt_ex (-H) τ).mul (hasDerivAt_Pr τ xs)
      refine this.congr_deriv ?_
      have hc := (commute_ex (-H) τ).eq
      rw [hc]
      noncomm_ring
    have hbd : ∀ τ ∈ Ico 0 t, ‖ex τ (-H) * (dPr τ xs - H * Pr τ xs)‖ ≤
        t ^ p * Kc * Real.exp (t * (βH + Sb)) := by
      intro τ hτ
      have hτ' : τ ∈ Icc 0 t := ⟨hτ.1, hτ.2.le⟩
      calc ‖ex τ (-H) * (dPr τ xs - H * Pr τ xs)‖
          ≤ ‖ex τ (-H)‖ * ‖dPr τ xs - H * Pr τ xs‖ := norm_mul_le _ _
        _ ≤ Real.exp (τ * βH) * (τ ^ p * Kc * Real.exp (τ * Sb)) := by
            gcongr
            · exact hH2 τ hτ'
            · exact hF τ hτ'
        _ ≤ _ := hmono τ hτ'
    have hMV := norm_image_sub_le_of_norm_deriv_le_segment' (f := g)
      (fun τ _ => (hd τ).hasDerivWithinAt) hbd t ⟨ht, le_rfl⟩
    have ht0 : g 0 = 1 := by simp [hg, ex_zero, Pr_zero]
    rw [ht0] at hMV
    calc ‖ex t (-H) * Pr t xs - 1‖ ≤ t ^ p * Kc * Real.exp (t * (βH + Sb)) * (t - 0) := hMV
      _ = _ := by ring

end TE

namespace TE

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]

/-- sum over all `ad`-sequences of length `m` from `ys` applied to `V` (innermost first) -/
def nu (ys : List 𝔸) : 𝔸 → ℕ → ℝ
  | V, 0 => ‖V‖
  | V, m + 1 => (ys.map (fun y => nu ys (ad y V) m)).sum

lemma nu_nonneg (ys : List 𝔸) : ∀ (m : ℕ) (V : 𝔸), 0 ≤ nu ys V m
  | 0, V => norm_nonneg V
  | m + 1, V => List.sum_nonneg (by
      intro a ha; obtain ⟨y, _, rfl⟩ := List.mem_map.mp ha; exact nu_nonneg ys m _)

lemma ad_smul (c : ℂ) (y V : 𝔸) : ad y (c • V) = c • ad y V := by
  simp only [ad, mul_smul_comm, smul_mul_assoc, smul_sub]

lemma smul_ad (c : ℂ) (y V : 𝔸) : ad (c • y) V = c • ad y V := by
  simp only [ad, mul_smul_comm, smul_mul_assoc, smul_sub]

lemma nu_smul (ys : List 𝔸) : ∀ (m : ℕ) (c : ℂ) (V : 𝔸), nu ys (c • V) m = ‖c‖ * nu ys V m
  | 0, c, V => by simp [nu, norm_smul]
  | m + 1, c, V => by
    simp only [nu, ad_smul, nu_smul ys m]
    rw [List.sum_map_mul_left]

lemma nu_smul_real (ys : List 𝔸) (m : ℕ) (c : ℝ) (V : 𝔸) : nu ys (c • V) m = |c| * nu ys V m := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), nu_smul]
  simp

lemma nu_mono_cons (x : 𝔸) (ys : List 𝔸) : ∀ (m : ℕ) (V : 𝔸), nu ys V m ≤ nu (x :: ys) V m
  | 0, V => le_rfl
  | m + 1, V => by
    simp only [nu, List.map_cons, List.sum_cons]
    have h1 : (ys.map (fun y => nu ys (ad y V) m)).sum ≤
        (ys.map (fun y => nu (x :: ys) (ad y V) m)).sum :=
      List.sum_le_sum (fun y _ => nu_mono_cons x ys m _)
    have h2 := nu_nonneg (x :: ys) m (ad x V)
    linarith

lemma nu_key (x : 𝔸) (xs : List 𝔸) : ∀ (m : ℕ) (V : 𝔸),
    ∑ i ∈ Finset.range (m + 1), nu xs ((ad x)^[i] V) (m - i) ≤ nu (x :: xs) V m
  | 0, V => by simp [nu]
  | m + 1, V => by
    rw [Finset.sum_range_succ']
    simp only [Function.iterate_zero, id, Nat.sub_zero]
    have hshift : ∑ i ∈ Finset.range (m + 1), nu xs ((ad x)^[i + 1] V) (m + 1 - (i + 1)) =
        ∑ i ∈ Finset.range (m + 1), nu xs ((ad x)^[i] (ad x V)) (m - i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Function.iterate_succ_apply, show m + 1 - (i + 1) = m - i by omega]
    rw [hshift]
    have ih := nu_key x xs m (ad x V)
    have hcons : nu (x :: xs) V (m + 1) = nu (x :: xs) (ad x V) m +
        (xs.map (fun y => nu (x :: xs) (ad y V) m)).sum := by
      simp [nu]
    have hmono : nu xs V (m + 1) ≤ (xs.map (fun y => nu (x :: xs) (ad y V) m)).sum := by
      simp only [nu]
      exact List.sum_le_sum (fun y _ => nu_mono_cons x xs m _)
    rw [hcons]
    linarith

lemma cb_le_nu : ∀ (xs : List 𝔸) (W : 𝔸) (m : ℕ), cb xs W m ≤ nu xs W m
  | [], W, 0 => by simp [cb, nu]
  | [], W, m + 1 => by simp [cb, nu]
  | x :: xs, W, m => by
    simp only [cb]
    have h1 : ∀ i ∈ Finset.range m, cb xs ((1 / (i ! : ℝ)) • (ad x)^[i] W) (m - i) ≤
        nu xs ((ad x)^[i] W) (m - i) := by
      intro i _
      calc cb xs ((1 / (i ! : ℝ)) • (ad x)^[i] W) (m - i)
          ≤ nu xs ((1 / (i ! : ℝ)) • (ad x)^[i] W) (m - i) := cb_le_nu xs _ _
        _ = |1 / (i ! : ℝ)| * nu xs ((ad x)^[i] W) (m - i) := nu_smul_real _ _ _ _
        _ ≤ 1 * nu xs ((ad x)^[i] W) (m - i) := by
          gcongr
          · exact nu_nonneg _ _ _
          · rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
            exact_mod_cast Nat.factorial_pos i
        _ = nu xs ((ad x)^[i] W) (m - i) := one_mul _
    have h2 := nu_key x xs m W
    rw [Finset.sum_range_succ, Nat.sub_self] at h2
    have h3 : ‖(ad x)^[m] W‖ = nu xs ((ad x)^[m] W) 0 := rfl
    rw [h3]
    linarith [Finset.sum_le_sum h1]

lemma cc_le_nu (p : ℕ) : ∀ ys : List 𝔸, cc p ys ≤ (ys.map (fun x => nu ys x p)).sum
  | [] => by simp [cc]
  | x :: xs => by
    simp only [cc, List.map_cons, List.sum_cons]
    have ih := cc_le_nu p xs
    have h1 := cb_le_nu xs x p
    have h2 := nu_mono_cons x xs p x
    have h3 : (xs.map (fun y => nu xs y p)).sum ≤ (xs.map (fun y => nu (x :: xs) y p)).sum :=
      List.sum_le_sum (fun y _ => nu_mono_cons x xs p y)
    linarith

/-- iterated `ad` along a sequence of summands, innermost first -/
def itc {Γ : ℕ} (Hf : Fin Γ → 𝔸) : (m : ℕ) → 𝔸 → (Fin m → Fin Γ) → 𝔸
  | 0, V, _ => V
  | m + 1, V, γ => itc Hf m (ad (Hf (γ 0)) V) (Fin.tail γ)

lemma nu_ofFn_eq {Γ : ℕ} (Hf : Fin Γ → 𝔸) : ∀ (m : ℕ) (V : 𝔸),
    nu (List.ofFn Hf) V m = ∑ γ : Fin m → Fin Γ, ‖itc Hf m V γ‖
  | 0, V => by simp [nu, itc]
  | m + 1, V => by
    simp only [nu, List.map_ofFn, List.sum_ofFn, Function.comp, nu_ofFn_eq Hf m]
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => Fin Γ)).sum_comp, Fintype.sum_prod_type]
    simp [Fin.consEquiv, itc]

lemma itc_last {Γ : ℕ} (Hf : Fin Γ → 𝔸) : ∀ (m : ℕ) (V : 𝔸) (γ : Fin (m + 1) → Fin Γ),
    itc Hf (m + 1) V γ = ad (Hf (γ (Fin.last m))) (itc Hf m V (Fin.init γ))
  | 0, V, γ => by simp [itc]
  | m + 1, V, γ => by
    rw [itc, itc_last Hf m (ad (Hf (γ 0)) V) (Fin.tail γ)]
    show _ = ad _ (itc Hf m (ad (Hf (Fin.init γ 0)) V) (Fin.tail (Fin.init γ)))
    have h1 : Fin.tail γ (Fin.last m) = γ (Fin.last (m + 1)) := by
      simp [Fin.tail]
    rw [h1, Fin.tail_init_eq_init_tail]
    rfl

/-- scaling lemma: replacing the list of scaled summands by the summands themselves -/
lemma nu_scale {K Γ : ℕ} (Υ : ℝ) (hΥ : 0 ≤ Υ) (X : Fin K → 𝔸) (Hf : Fin Γ → 𝔸)
    (σ : Fin K → Fin Γ) (a : Fin K → ℝ) (ha : ∀ k, |a k| ≤ 1)
    (hX : ∀ k, X k = ((a k : ℝ) : ℂ) • Hf (σ k))
    (hfib : ∀ f : Fin Γ → ℝ, (∀ g, 0 ≤ f g) → ∑ k, f (σ k) ≤ Υ * ∑ g, f g) :
    ∀ (m : ℕ) (V : 𝔸), nu (List.ofFn X) V m ≤ Υ ^ m * nu (List.ofFn Hf) V m
  | 0, V => by simp [nu]
  | m + 1, V => by
    simp only [nu, List.map_ofFn, List.sum_ofFn, Function.comp]
    calc ∑ k, nu (List.ofFn X) (ad (X k) V) m
        ≤ ∑ k, Υ ^ m * nu (List.ofFn Hf) (ad (X k) V) m :=
          Finset.sum_le_sum (fun k _ => nu_scale Υ hΥ X Hf σ a ha hX hfib m _)
      _ = ∑ k, Υ ^ m * (|a k| * nu (List.ofFn Hf) (ad (Hf (σ k)) V) m) := by
          apply Finset.sum_congr rfl
          intro k _
          rw [hX k, smul_ad, nu_smul]
          simp
      _ ≤ ∑ k, Υ ^ m * nu (List.ofFn Hf) (ad (Hf (σ k)) V) m := by
          apply Finset.sum_le_sum
          intro k _
          have := nu_nonneg (List.ofFn Hf) m (ad (Hf (σ k)) V)
          have h1 := ha k
          have h2 := abs_nonneg (a k)
          have h3 : 0 ≤ Υ ^ m := pow_nonneg hΥ m
          gcongr
          nlinarith
      _ = Υ ^ m * ∑ k, nu (List.ofFn Hf) (ad (Hf (σ k)) V) m := by rw [Finset.mul_sum]
      _ ≤ Υ ^ m * (Υ * ∑ g, nu (List.ofFn Hf) (ad (Hf g) V) m) := by
          gcongr
          exact hfib (fun g => nu (List.ofFn Hf) (ad (Hf g) V) m)
            (fun g => nu_nonneg _ _ _)
      _ = Υ ^ (m + 1) * ∑ g, nu (List.ofFn Hf) (ad (Hf g) V) m := by ring

end TE

namespace TE


open TrotterError TrotterError.ProductFormula

lemma Pr_eq_prod {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] (τ : ℝ) :
    ∀ xs : List 𝔸, Pr τ xs = (xs.map (fun x => ex τ x)).reverse.prod
  | [] => rfl
  | x :: xs => by simp [Pr, Pr_eq_prod τ xs]

lemma itc_nested {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] {Γ : ℕ}
    (Hf : Fin Γ → 𝔸) : ∀ (p : ℕ) (γ : Fin (p + 1) → Fin Γ),
    nestedComm (fun j => Hf (γ j)) = itc Hf p (Hf (γ 0)) (Fin.tail γ)
  | 0, γ => rfl
  | p + 1, γ => by
    rw [itc_last Hf p (Hf (γ 0)) (Fin.tail γ)]
    show comm (Hf (γ (Fin.last (p + 1))))
      (nestedComm (fun j : Fin (p + 1) => Hf (γ j.castSucc))) = _
    rw [show (fun j : Fin (p + 1) => Hf (γ j.castSucc)) = fun j => Hf (Fin.init γ j) from rfl,
      itc_nested Hf p (Fin.init γ), Fin.tail_init_eq_init_tail]
    rfl

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma S_eq_Pr {Υ Γ : ℕ} (F : ProductFormula Υ Γ) (H : Fin Γ → Op ι) (t : ℝ) :
    F.S H t = Pr t (List.ofFn (F.X H)) := by
  rw [Pr_eq_prod, List.map_ofFn, List.ofFn_mul, List.reverse_flatten, List.prod_flatten,
    List.map_reverse, List.map_map, List.map_ofFn]
  unfold ProductFormula.S lprod
  congr 2
  apply congrArg
  funext i
  simp only [Function.comp]
  congr 2
  apply congrArg
  funext j
  have he : ∀ h : (i : ℕ) * Γ + j < Υ * Γ,
      finProdFinEquiv.symm (⟨i * Γ + j, h⟩ : Fin (Υ * Γ)) = (i, j) := by
    intro h
    rw [Equiv.symm_apply_eq]
    ext
    simp only [finProdFinEquiv_apply_val]
    ring
  simp only [ProductFormula.X, he, eT, ex, smul_smul]
  push_cast
  ring_nf

lemma alphaTilde_eq {Γ : ℕ} (p : ℕ) (H : Fin Γ → Op ι) :
    alphaTilde p H = ∑ g, nu (List.ofFn H) (H g) p := by
  unfold alphaTilde
  simp only [itc_nested H p, nu_ofFn_eq]
  rw [← (Fin.consEquiv (fun _ : Fin (p + 1) => Fin Γ)).sum_comp, Fintype.sum_prod_type]
  simp [Fin.consEquiv]

lemma alphaTilde_nonneg {Γ : ℕ} (p : ℕ) (H : Fin Γ → Op ι) : 0 ≤ alphaTilde p H :=
  Finset.sum_nonneg (fun _ _ => norm_nonneg _)

lemma fiber_sum {Υ Γ : ℕ} (F : ProductFormula Υ Γ) (f : Fin Γ → ℝ) :
    ∑ k : Fin (Υ * Γ), f (F.π (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) =
      Υ * ∑ g, f g := by
  rw [← finProdFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  simp only [Equiv.sum_comp]
  simp

lemma norm_ex_antiHerm [Nonempty ι] {X : Op ι} (hX : IsAntiHermitian X) (s : ℝ) :
    ‖ex s X‖ ≤ 1 := by
  have hstar : star (ex s X) = ex s (-X) := by
    unfold ex
    rw [NormedSpace.star_exp]
    congr 1
    rw [star_smul, Complex.star_def, Complex.conj_ofReal, Matrix.star_eq_conjTranspose,
      show X.conjTranspose = -X from hX]
  have h1 : star (ex s X) * ex s X = 1 := by rw [hstar, ex_neg_mul]
  have h2 : ‖ex s X‖ * ‖ex s X‖ = 1 := by
    rw [← CStarRing.norm_star_mul_self, h1, norm_one]
  nlinarith [norm_nonneg (ex s X)]

lemma antiHerm_smul {X : Op ι} (hX : IsAntiHermitian X) (a : ℝ) :
    IsAntiHermitian (((a : ℝ) : ℂ) • X) := by
  unfold IsAntiHermitian at *
  rw [Matrix.conjTranspose_smul, hX, Complex.star_def, Complex.conj_ofReal, smul_neg]

lemma antiHerm_sum {Γ : ℕ} {H : Fin Γ → Op ι} (hH : ∀ γ, IsAntiHermitian (H γ)) :
    IsAntiHermitian (Hsum H) := by
  unfold IsAntiHermitian Hsum at *
  rw [Matrix.conjTranspose_sum]
  simp only [hH, Finset.sum_neg_distrib]

lemma antiHerm_neg {X : Op ι} (hX : IsAntiHermitian X) : IsAntiHermitian (-X) := by
  unfold IsAntiHermitian at *
  rw [Matrix.conjTranspose_neg, hX]

lemma cc_bound {Υ Γ : ℕ} (p : ℕ) (H : Fin Γ → Op ι) (F : ProductFormula Υ Γ)
    (hF : F.CoeffBounded) :
    cc p (List.ofFn (F.X H)) ≤ (Υ : ℝ) ^ (p + 1) * alphaTilde p H := by
  set σ : Fin (Υ * Γ) → Fin Γ :=
    fun k => F.π (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 with hσ
  set a : Fin (Υ * Γ) → ℝ :=
    fun k => F.a (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 with ha
  have hab : ∀ k, |a k| ≤ 1 := fun k => hF _ _
  have hX : ∀ k, F.X H k = ((a k : ℝ) : ℂ) • H (σ k) := fun k => rfl
  have hfib : ∀ f : Fin Γ → ℝ, (∀ g, 0 ≤ f g) → ∑ k, f (σ k) ≤ (Υ : ℝ) * ∑ g, f g :=
    fun f _ => (fiber_sum F f).le
  have hΥ0 : (0 : ℝ) ≤ Υ := Nat.cast_nonneg _
  calc cc p (List.ofFn (F.X H))
      ≤ ((List.ofFn (F.X H)).map (fun x => nu (List.ofFn (F.X H)) x p)).sum := cc_le_nu p _
    _ = ∑ k, nu (List.ofFn (F.X H)) (F.X H k) p := by
        rw [List.map_ofFn, List.sum_ofFn]; rfl
    _ ≤ ∑ k, (Υ : ℝ) ^ p * nu (List.ofFn H) (F.X H k) p :=
        Finset.sum_le_sum (fun k _ => nu_scale (Υ : ℝ) hΥ0 (F.X H) H σ a hab hX hfib p _)
    _ = ∑ k, (Υ : ℝ) ^ p * (|a k| * nu (List.ofFn H) (H (σ k)) p) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [hX k, nu_smul]
        simp
    _ ≤ ∑ k, (Υ : ℝ) ^ p * nu (List.ofFn H) (H (σ k)) p := by
        apply Finset.sum_le_sum
        intro k _
        have := nu_nonneg (List.ofFn H) p (H (σ k))
        have h1 := hab k
        have h3 : 0 ≤ (Υ : ℝ) ^ p := pow_nonneg hΥ0 p
        have h4 : |a k| * nu (List.ofFn H) (H (σ k)) p ≤ nu (List.ofFn H) (H (σ k)) p := by
          nlinarith [abs_nonneg (a k)]
        exact mul_le_mul_of_nonneg_left h4 h3
    _ = (Υ : ℝ) ^ p * ∑ k, nu (List.ofFn H) (H (σ k)) p := by rw [Finset.mul_sum]
    _ = (Υ : ℝ) ^ p * ((Υ : ℝ) * ∑ g, nu (List.ofFn H) (H g) p) := by
        rw [fiber_sum F (fun g => nu (List.ofFn H) (H g) p)]
    _ = (Υ : ℝ) ^ (p + 1) * alphaTilde p H := by rw [alphaTilde_eq]; ring

lemma sumnorm_bound {Υ Γ : ℕ} (H : Fin Γ → Op ι) (F : ProductFormula Υ Γ)
    (hF : F.CoeffBounded) :
    ((List.ofFn (F.X H)).map (fun x => ‖x‖)).sum ≤ (Υ : ℝ) * ∑ γ, ‖H γ‖ := by
  rw [List.map_ofFn, List.sum_ofFn]
  calc ∑ k, ‖F.X H k‖ ≤ ∑ k : Fin (Υ * Γ),
        ‖H (F.π (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)‖ := by
        apply Finset.sum_le_sum
        intro k _
        simp only [ProductFormula.X, norm_smul, Complex.norm_real,
          Real.norm_eq_abs]
        have := hF (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
        have h2 := norm_nonneg (H (F.π (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2))
        nlinarith [abs_nonneg (F.a (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)]
    _ = (Υ : ℝ) * ∑ γ, ‖H γ‖ := fiber_sum F (fun g => ‖H g‖)

theorem inst_bound [Nonempty ι] {Υ Γ : ℕ} (p : ℕ) (hΥ : 1 ≤ Υ) (H : Fin Γ → Op ι)
    (F : ProductFormula Υ Γ) (hF : F.CoeffBounded) (hO : F.IsOrder p H) (t : ℝ) (ht : 0 ≤ t) :
    (‖F.S H t - eT t (Hsum H)‖ ≤
        ((Υ : ℝ) ^ (p + 1) + 1) * alphaTilde p H * t ^ (p + 1) *
          Real.exp (2 * t * Υ * ∑ γ, ‖H γ‖) ∧
      ‖eT (-t) (Hsum H) * F.S H t - 1‖ ≤
        ((Υ : ℝ) ^ (p + 1) + 1) * alphaTilde p H * t ^ (p + 1) *
          Real.exp (2 * t * Υ * ∑ γ, ‖H γ‖)) ∧
    ((∀ γ, IsAntiHermitian (H γ)) →
      ‖F.S H t - eT t (Hsum H)‖ ≤ ((Υ : ℝ) ^ (p + 1) + 1) * alphaTilde p H * t ^ (p + 1) ∧
        ‖eT (-t) (Hsum H) * F.S H t - 1‖ ≤
          ((Υ : ℝ) ^ (p + 1) + 1) * alphaTilde p H * t ^ (p + 1)) := by
  set xs := List.ofFn (F.X H) with hxs
  set Hs := Hsum H with hHs
  have hS : ∀ τ, F.S H τ = Pr τ xs := fun τ => S_eq_Pr F H τ
  have heT : ∀ τ, eT τ Hs = ex τ Hs := fun τ => rfl
  have heTn : eT (-t) Hs = ex t (-Hs) := by
    unfold eT ex
    congr 1
    push_cast
    rw [neg_smul, smul_neg]
  obtain ⟨c, hc, t₀, ht₀, hord⟩ := hO
  have hord' : ∀ τ ∈ Icc 0 t₀, ‖Pr τ xs - ex τ Hs‖ ≤ c * τ ^ (p + 1) := by
    intro τ hτ
    have := hord τ (by rw [abs_of_nonneg hτ.1]; exact hτ.2)
    simp only at this
    rw [hS, heT, abs_of_nonneg hτ.1] at this
    exact this
  have hpol : 1 ≤ p → ∀ j < p, coef xs j - (if j = 0 then Hs else 0) = 0 :=
    fun _ => coef_vanish xs Hs p c t₀ hc.le ht₀ hord'
  set α := alphaTilde p H with hα
  have hα0 : 0 ≤ α := alphaTilde_nonneg p H
  have hcc : cc p xs ≤ (Υ : ℝ) ^ (p + 1) * α := cc_bound p H F hF
  have hN : ‖Hs‖ ≤ ∑ γ, ‖H γ‖ := norm_sum_le _ _
  have hH0 : (if p = 0 then ‖Hs‖ else 0) ≤ α := by
    split_ifs with hp
    · subst hp
      rw [hα, alphaTilde_eq]
      exact hN
    · exact hα0
  set Kc := ((Υ : ℝ) ^ (p + 1) + 1) * α with hKcdef
  have hKc0 : 0 ≤ Kc := by positivity
  have hKc : cc p xs + (if p = 0 then ‖Hs‖ else 0) ≤ Kc := by
    rw [hKcdef]; linarith
  have hS0 : ∀ τ, F.S H τ = Pr τ xs := hS
  refine ⟨?_, ?_⟩
  · -- general case
    have hcore := core_bound xs Hs p (fun x => ‖x‖) ‖Hs‖ t ht (fun _ _ => norm_nonneg _)
      (norm_nonneg _) (fun x _ s hs => norm_ex_le x hs.1) (fun s hs => norm_ex_le Hs hs.1)
      (fun s hs => by simpa using norm_ex_le (-Hs) hs.1) hpol Kc hKc0 hKc
    have hsn := sumnorm_bound H F hF
    have hN0 : 0 ≤ ∑ γ, ‖H γ‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    have hΥ1 : (1 : ℝ) ≤ Υ := by exact_mod_cast hΥ
    have hexp : Real.exp (t * (‖Hs‖ + (xs.map (fun x => ‖x‖)).sum)) ≤
        Real.exp (2 * t * Υ * ∑ γ, ‖H γ‖) := by
      apply Real.exp_le_exp.mpr
      have : ‖Hs‖ + (xs.map (fun x => ‖x‖)).sum ≤ 2 * Υ * ∑ γ, ‖H γ‖ := by nlinarith
      nlinarith
    have hfin : t ^ (p + 1) * Kc * Real.exp (t * (‖Hs‖ + (xs.map (fun x => ‖x‖)).sum)) ≤
        ((Υ : ℝ) ^ (p + 1) + 1) * α * t ^ (p + 1) * Real.exp (2 * t * Υ * ∑ γ, ‖H γ‖) := by
      have h0 : 0 ≤ t ^ (p + 1) * Kc := by positivity
      calc t ^ (p + 1) * Kc * Real.exp (t * (‖Hs‖ + (xs.map (fun x => ‖x‖)).sum))
          ≤ t ^ (p + 1) * Kc * Real.exp (2 * t * Υ * ∑ γ, ‖H γ‖) :=
            mul_le_mul_of_nonneg_left hexp h0
        _ = _ := by rw [hKcdef]; ring
    refine ⟨?_, ?_⟩
    · rw [hS, heT]; exact hcore.1.trans hfin
    · rw [hS, heTn]; exact hcore.2.trans hfin
  · -- anti-Hermitian case
    intro hAH
    have hHsA : IsAntiHermitian Hs := antiHerm_sum hAH
    have hxA : ∀ x ∈ xs, IsAntiHermitian x := by
      intro x hx
      rw [hxs, List.mem_ofFn] at hx
      obtain ⟨k, rfl⟩ := hx
      exact antiHerm_smul (hAH _) _
    have hcore := core_bound xs Hs p (fun _ => 0) 0 t ht (fun _ _ => le_rfl) le_rfl
      (fun x hx s _ => by simpa using norm_ex_antiHerm (hxA x hx) s)
      (fun s _ => by simpa using norm_ex_antiHerm hHsA s)
      (fun s _ => by simpa using norm_ex_antiHerm (antiHerm_neg hHsA) s) hpol Kc hKc0 hKc
    have hz : ((xs.map (fun _ => (0 : ℝ))).sum) = 0 := by simp
    rw [hz, add_zero, mul_zero, Real.exp_zero, mul_one] at hcore
    have hfin : t ^ (p + 1) * Kc = ((Υ : ℝ) ^ (p + 1) + 1) * α * t ^ (p + 1) := by
      rw [hKcdef]; ring
    refine ⟨?_, ?_⟩
    · rw [hS, heT, ← hfin]; exact hcore.1
    · rw [hS, heTn, ← hfin]; exact hcore.2

end TE

end

open TrotterError TrotterError.ProductFormula

theorem solution (p Υ : ℕ) (hΥ : 1 ≤ Υ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Γ : ℕ) (H : Fin Γ → Op ι)
        (F : ProductFormula Υ Γ), F.CoeffBounded → F.IsOrder p H → ∀ t : ℝ, 0 ≤ t →
          (‖F.S H t - eT t (Hsum H)‖ ≤
              C * alphaTilde p H * t ^ (p + 1) * Real.exp (2 * t * Υ * ∑ γ, ‖H γ‖) ∧
            ‖eT (-t) (Hsum H) * F.S H t - 1‖ ≤
              C * alphaTilde p H * t ^ (p + 1) * Real.exp (2 * t * Υ * ∑ γ, ‖H γ‖)) ∧
          ((∀ γ, IsAntiHermitian (H γ)) →
            ‖F.S H t - eT t (Hsum H)‖ ≤ C * alphaTilde p H * t ^ (p + 1) ∧
              ‖eT (-t) (Hsum H) * F.S H t - 1‖ ≤ C * alphaTilde p H * t ^ (p + 1)) := by
  refine ⟨(Υ : ℝ) ^ (p + 1) + 1, by positivity, ?_⟩
  intro ι _ _ Γ H F hF hO t ht
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hz : ∀ M : Op ι, ‖M‖ = 0 := fun M => by rw [Subsingleton.elim M 0, norm_zero]
    have hα0 := TE.alphaTilde_nonneg p H
    have hR' : 0 ≤ ((Υ : ℝ) ^ (p + 1) + 1) * alphaTilde p H * t ^ (p + 1) := by positivity
    have hR : 0 ≤ ((Υ : ℝ) ^ (p + 1) + 1) * alphaTilde p H * t ^ (p + 1) *
        Real.exp (2 * t * Υ * ∑ γ, ‖H γ‖) := by positivity
    exact ⟨⟨by rw [hz]; exact hR, by rw [hz]; exact hR⟩,
      fun _ => ⟨by rw [hz]; exact hR', by rw [hz]; exact hR'⟩⟩
  · exact TE.inst_bound p hΥ H F hF hO t ht
