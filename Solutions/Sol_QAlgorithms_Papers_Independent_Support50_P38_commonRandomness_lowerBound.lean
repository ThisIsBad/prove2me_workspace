import Definitions.Def_QAlgorithms_Papers_Independent_Support50_P38

set_option maxHeartbeats 1000000

noncomputable section
namespace P38
open scoped BigOperators
open Filter
open QAlgorithms.Papers.Independent.Support50.P38
open QAlgorithms.Papers.Independent.Information100.P56 (IsLaw)
open QAlgorithms.Papers.Independent.Frontier30.P12 (IsStochastic)
open QAlgorithms.Papers.Independent.Information100.P27 (shannon labelInformation)

attribute [local instance] Classical.propDecidable



/-- sum over words of a product is the product of the sums -/
lemma sum_words {B : Type} [Fintype B] {n : ℕ} (h : Fin n → B → ℝ) :
    ∑ y : Fin n → B, ∏ i, h i (y i) = ∏ i, ∑ b, h i b := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

lemma wordChannel_nonneg {A B : Type} [Fintype B] {n : ℕ} {w : A → B → ℝ} (hw : IsStochastic w)
    (x : Fin n → A) (y : Fin n → B) : 0 ≤ wordChannel w x y :=
  Finset.prod_nonneg fun i _ => (hw (x i)).1 _

lemma wordChannel_sum {A B : Type} [Fintype B] {n : ℕ} {w : A → B → ℝ} (hw : IsStochastic w)
    (x : Fin n → A) : ∑ y, wordChannel w x y = 1 := by
  unfold wordChannel
  rw [sum_words (fun i b => w (x i) b)]
  simp [(hw _).2]

lemma wordChannel_law {A B : Type} [Fintype B] {n : ℕ} {w : A → B → ℝ} (hw : IsStochastic w) :
    IsStochastic (wordChannel (n := n) w) :=
  fun x => ⟨wordChannel_nonneg hw x, wordChannel_sum hw x⟩

lemma wordMass_nonneg {A : Type} [Fintype A] {n : ℕ} {p : A → ℝ} (hp : IsLaw p)
    (x : Fin n → A) : 0 ≤ wordMass p x := Finset.prod_nonneg fun i _ => hp.1 _

lemma wordMass_sum {A : Type} [Fintype A] {n : ℕ} {p : A → ℝ} (hp : IsLaw p) :
    ∑ x : Fin n → A, wordMass p x = 1 := by
  unfold wordMass
  rw [sum_words (fun _ b => p b)]
  simp [hp.2]

lemma marginal_word {A B : Type} [Fintype A] {n : ℕ} (p : A → ℝ) (w : A → B → ℝ)
    (y : Fin n → B) :
    ∑ x, wordMass p x * wordChannel w x y = wordMass (sourceOutputMarginal p w) y := by
  unfold wordMass wordChannel sourceOutputMarginal
  simp_rw [← Finset.prod_mul_distrib]
  rw [sum_words (fun i a => p a * w a (y i))]

lemma marginal_law {A B : Type} [Fintype A] [Fintype B] {p : A → ℝ} {w : A → B → ℝ}
    (hp : IsLaw p) (hw : IsStochastic w) : IsLaw (sourceOutputMarginal p w) := by
  constructor
  · intro b; exact Finset.sum_nonneg fun a _ => mul_nonneg (hp.1 a) ((hw a).1 b)
  · unfold sourceOutputMarginal
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, (hw _).2, mul_one]
    exact hp.2

/-- exponential tail bound for sums of independent bounded variables -/
lemma tail {B : Type} [Fintype B] {n : ℕ} (hn : 0 < n) (q g : Fin n → B → ℝ)
    (hq : ∀ i, IsLaw (q i)) (c : ℝ) (hc : 0 < c)
    (hg : ∀ i b, 0 < q i b → |g i b - ∑ b', q i b' * g i b'| ≤ c) (s : ℝ) :
    ∑ y : Fin n → B, (if ∑ i, ∑ b, q i b * g i b + c * Real.sqrt n * s ≤ ∑ i, g i (y i)
      then ∏ i, q i (y i) else 0) ≤ Real.exp (1 - s) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
  have hsq1 : 1 ≤ Real.sqrt n := by
    rw [Real.one_le_sqrt]; exact_mod_cast hn
  set t : ℝ := 1 / (c * Real.sqrt n) with ht
  have htpos : 0 < t := by positivity
  set mu : Fin n → ℝ := fun i => ∑ b, q i b * g i b with hmu
  have hmgf : ∀ i, ∑ b, q i b * Real.exp (t * (g i b - mu i)) ≤ Real.exp (1 / n) := by
    intro i
    have h1 : ∀ b, q i b * Real.exp (t * (g i b - mu i)) ≤
        q i b * (1 + 1 / n) + t * (q i b * g i b) - t * mu i * q i b := by
      intro b
      rcases (hq i).1 b |>.eq_or_lt with h0 | h0
      · simp [← h0]
      · have hz : |t * (g i b - mu i)| ≤ 1 / Real.sqrt n := by
          rw [abs_mul, abs_of_pos htpos]
          calc t * |g i b - mu i| ≤ t * c := by
                exact mul_le_mul_of_nonneg_left (hg i b h0) htpos.le
            _ = 1 / Real.sqrt n := by rw [ht]; field_simp
        have hz1 : |t * (g i b - mu i)| ≤ 1 := hz.trans (by rw [div_le_one hsq]; exact hsq1)
        have h2 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le hz1)).2
        have h3 : (t * (g i b - mu i)) ^ 2 ≤ 1 / n := by
          rw [← sq_abs]
          calc |t * (g i b - mu i)| ^ 2 ≤ (1 / Real.sqrt n) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) hz 2
            _ = 1 / n := by rw [div_pow, Real.sq_sqrt hn'.le, one_pow]
        nlinarith
    calc _ ≤ ∑ b, (q i b * (1 + 1 / n) + t * (q i b * g i b) - t * mu i * q i b) :=
          Finset.sum_le_sum fun b _ => h1 b
      _ = 1 + 1 / n := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
            ← Finset.mul_sum, (hq i).2]; simp [hmu]
      _ ≤ _ := by have := Real.add_one_le_exp (1 / (n:ℝ)); linarith
  calc _ ≤ ∑ y : Fin n → B, Real.exp (-s) * ∏ i, (q i (y i) * Real.exp (t * (g i (y i) - mu i))) := by
        refine Finset.sum_le_sum fun y _ => ?_
        have hP : 0 ≤ ∏ i, q i (y i) := Finset.prod_nonneg fun i _ => (hq i).1 _
        rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum, Finset.sum_sub_distrib]
        split_ifs with h
        · have : 0 ≤ -s + t * (∑ i, g i (y i) - ∑ i, mu i) := by
            have h5 : c * Real.sqrt n * s ≤ ∑ i, g i (y i) - ∑ i, mu i := by
              simp only [hmu]; linarith
            have := mul_le_mul_of_nonneg_left h5 htpos.le
            have h6 : t * (c * Real.sqrt n * s) = s := by rw [ht]; field_simp
            linarith
          have h7 := Real.one_le_exp this
          rw [Real.exp_add] at h7
          nlinarith
        · positivity
    _ = Real.exp (-s) * ∏ i, ∑ b, q i b * Real.exp (t * (g i b - mu i)) := by
        rw [← Finset.mul_sum, sum_words (fun i b => q i b * Real.exp (t * (g i b - mu i)))]
    _ ≤ Real.exp (-s) * ∏ i : Fin n, Real.exp (1 / n) := by
        refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun i _ => ?_) fun i _ => hmgf i)
          (Real.exp_pos _).le
        exact Finset.sum_nonneg fun b _ => mul_nonneg ((hq i).1 b) (Real.exp_pos _).le
    _ = _ := by
        rw [← Real.exp_sum, ← Real.exp_add]; congr 1
        simp; field_simp; ring

/-- natural-log bounds -/
lemma logb_eq (x : ℝ) : Real.logb 2 x = Real.log x / Real.log 2 := rfl

lemma tv_nonneg {A : Type} [Fintype A] (p q : A → ℝ) : 0 ≤ tv p q :=
  div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)

/-- tv between laws as the sum of positive deficits -/
lemma tv_eq_max {A : Type} [Fintype A] {p q : A → ℝ} (h : ∑ a, p a = ∑ a, q a) :
    tv p q = ∑ a, max (p a - q a) 0 := by
  have h1 : ∀ a, |p a - q a| = 2 * max (p a - q a) 0 - (p a - q a) := by
    intro a
    rcases le_total 0 (p a - q a) with h | h
    · rw [abs_of_nonneg h, max_eq_left h]; ring
    · rw [abs_of_nonpos h, max_eq_right h]; ring
  unfold tv
  simp_rw [h1]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, h, sub_self, sub_zero, ← Finset.mul_sum]
  ring

/-- event bound -/
lemma tv_event {A : Type} [Fintype A] {p q : A → ℝ} (h : ∑ a, p a = ∑ a, q a) (S : A → Prop)
    [DecidablePred S] : ∑ a, (if S a then p a else 0) ≤ tv p q + ∑ a, (if S a then q a else 0) := by
  rw [tv_eq_max h, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  split_ifs
  · have := le_max_left (p a - q a) 0; linarith
  · have := le_max_right (p a - q a) 0; linarith

lemma tv_le_one {A : Type} [Fintype A] {p q : A → ℝ} (hp : IsLaw p) (hq : IsLaw q) :
    tv p q ≤ 1 := by
  rw [tv_eq_max (hp.2.trans hq.2.symm), ← hp.2]
  refine Finset.sum_le_sum fun a _ => max_le ?_ (hp.1 a)
  have := hq.1 a; linarith

/-- one-sided domination on an event controls tv -/
lemma tv_le_of_dom {A : Type} [Fintype A] {p q : A → ℝ} (hp : IsLaw p) (hq : IsLaw q)
    (G : A → Prop) [DecidablePred G] (ε : ℝ) (he : 0 ≤ ε) (h : ∀ a, G a → (1 - ε) * p a ≤ q a) :
    tv p q ≤ ε + ∑ a, (if G a then 0 else p a) := by
  rw [tv_eq_max (hp.2.trans hq.2.symm)]
  calc _ ≤ ∑ a, (ε * p a + if G a then 0 else p a) := by
        refine Finset.sum_le_sum fun a _ => ?_
        have h1 := hp.1 a; have h2 := hq.1 a
        have h3 : 0 ≤ ε * p a := mul_nonneg he h1
        split_ifs with hG
        · refine max_le ?_ (by linarith); have := h a hG; linarith
        · refine max_le ?_ (by linarith); linarith
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, hp.2, mul_one]

lemma output_law {A B : Type} [Fintype B] {n : ℕ} (c : SharedCode A B n) :
    IsStochastic c.output := by
  intro x
  constructor
  · intro y
    exact Finset.sum_nonneg fun s _ => mul_nonneg (c.seed_law.1 s)
      (Finset.sum_nonneg fun m _ => mul_nonneg ((c.enc_law s x).1 m) ((c.dec_law s m).1 y))
  · unfold SharedCode.output
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have : ∀ s, ∑ y, ∑ m, c.enc s x m * c.dec s m y = 1 := by
      intro s
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, (c.dec_law s _).2, mul_one]
      exact (c.enc_law s x).2
    simp_rw [this, mul_one]
    exact c.seed_law.2

lemma sum_fun {ι B : Type} [Fintype ι] [DecidableEq ι] [Fintype B] (h : ι → B → ℝ) :
    ∑ y : ι → B, ∏ i, h i (y i) = ∏ i, ∑ b, h i b := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

lemma exists_lt_one {Ω : Type} [Fintype Ω] (P F : Ω → ℝ) (hP : ∀ o, 0 ≤ P o) (h1 : ∑ o, P o = 1)
    (h : ∑ o, P o * F o < 1) : ∃ o, F o < 1 := by
  by_contra hc
  push Not at hc
  have : ∑ o, P o ≤ ∑ o, P o * F o :=
    Finset.sum_le_sum fun o _ => by nlinarith [hP o, hc o]
  linarith

/-- covering with a shared random codebook -/
lemma cov {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y] (W : X → Y → ℝ) (hW : ∀ x, IsLaw (W x))
    (q : Y → ℝ) (hq : IsLaw q) (G : X → Y → Prop) [∀ x, DecidablePred (G x)] (L d ε : ℝ) (hL : 0 < L) (hd : 0 < d)
    (he : 0 < ε) (he1 : ε ≤ 1 / 2) (hG : ∀ x y, G x y → W x y ≤ L * q y ∧ d ≤ q y)
    (S M : ℕ) (hS : 0 < S) (hM : 0 < M)
    (h : S * Fintype.card X * Real.exp (-(ε ^ 2 * (M / L))) +
      Fintype.card Y * Real.exp (-(ε ^ 2 / 4 * (S * M * d))) < 1) :
    ∃ (out : Fin S → Fin M → Y) (enc : Fin S → X → Fin M → ℝ), (∀ s, IsStochastic (enc s)) ∧
      ∀ x, tv (W x) (fun y => ∑ s, (1 / (S:ℝ)) * ∑ m, enc s x m * (if y = out s m then 1 else 0)) ≤
        3 * ε + ∑ y, (if G x y then 0 else W x y) := by
  have hS' : (0:ℝ) < S := by exact_mod_cast hS
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  set f : X → Y → ℝ := fun x y => if G x y then W x y / q y else 0 with hf
  have hqG : ∀ x y, G x y → 0 < q y := fun x y hg => hd.trans_le (hG x y hg).2
  have hf0 : ∀ x y, 0 ≤ f x y := by
    intro x y; simp only [hf]; split_ifs with hg
    · exact div_nonneg ((hW x).1 y) (hqG x y hg).le
    · exact le_rfl
  have hfL : ∀ x y, f x y ≤ L := by
    intro x y; simp only [hf]; split_ifs with hg
    · rw [div_le_iff₀ (hqG x y hg)]; exact (hG x y hg).1
    · exact hL.le
  have hfE : ∀ x, ∑ y, q y * f x y ≤ 1 := by
    intro x
    rw [← (hW x).2]
    refine Finset.sum_le_sum fun y _ => ?_
    simp only [hf]; split_ifs with hg
    · rw [mul_div_cancel₀ _ (hqG x y hg).ne']
    · simpa using (hW x).1 y
  set P : (Fin S × Fin M → Y) → ℝ := fun ys => ∏ j, q (ys j) with hP
  have hP0 : ∀ ys, 0 ≤ P ys := fun ys => Finset.prod_nonneg fun j _ => hq.1 _
  have hP1 : ∑ ys, P ys = 1 := by
    simp only [hP]; rw [sum_fun (fun _ b => q b)]; simp [hq.2]
  set F1 : (Fin S × X) → (Fin S × Fin M → Y) → ℝ := fun a ys =>
    Real.exp (ε * ((∑ m, f a.2 (ys (a.1, m))) / L - (1 + 2 * ε) * (M / L))) with hF1
  set F2 : Y → (Fin S × Fin M → Y) → ℝ := fun y ys => if d ≤ q y then
    Real.exp (ε / 2 * ((1 - ε) * (S * M * q y) - ∑ j, if y = ys j then 1 else 0)) else 0 with hF2
  have e1 : ∀ a, ∑ ys, P ys * F1 a ys ≤ Real.exp (-(ε ^ 2 * (M / L))) := by
    rintro ⟨s, x⟩
    have h1 : ∀ ys, P ys * F1 (s, x) ys = Real.exp (-(ε * ((1 + 2 * ε) * (M / L)))) *
        ∏ j : Fin S × Fin M, (q (ys j) * if j.1 = s then Real.exp (ε * (f x (ys j) / L)) else 1) := by
      intro ys
      simp only [hP, hF1]
      rw [Finset.prod_mul_distrib, Fintype.prod_prod_type (f := fun j : Fin S × Fin M =>
        if j.1 = s then Real.exp (ε * (f x (ys j) / L)) else 1)]
      have : ∀ s', ∏ m : Fin M, (if s' = s then Real.exp (ε * (f x (ys (s', m)) / L)) else 1) =
          if s' = s then Real.exp (∑ m, ε * (f x (ys (s', m)) / L)) else 1 := by
        intro s'; split_ifs with hs
        · rw [Real.exp_sum]
        · simp
      simp only [this, Finset.prod_ite_eq', Finset.mem_univ, if_true]
      rw [mul_sub, sub_eq_add_neg, Real.exp_add, ← Finset.mul_sum, ← Finset.sum_div]
      ring
    simp_rw [h1]
    rw [← Finset.mul_sum, sum_fun (fun (j : Fin S × Fin M) b =>
      q b * if j.1 = s then Real.exp (ε * (f x b / L)) else 1),
      Fintype.prod_prod_type]
    have h2 : ∑ b, q b * Real.exp (ε * (f x b / L)) ≤ Real.exp ((ε + ε ^ 2) / L) := by
      calc _ ≤ ∑ b, (q b + (ε + ε ^ 2) / L * (q b * f x b)) := by
            refine Finset.sum_le_sum fun b _ => ?_
            have hu0 : 0 ≤ f x b / L := div_nonneg (hf0 x b) hL.le
            have hu1 : f x b / L ≤ 1 := by rw [div_le_one hL]; exact hfL x b
            have h3 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := ε * (f x b / L))
              (by rw [abs_of_nonneg (by positivity)]; nlinarith))).2
            have h4 : Real.exp (ε * (f x b / L)) ≤ 1 + (ε + ε ^ 2) * (f x b / L) := by
              have : (ε * (f x b / L)) ^ 2 ≤ ε ^ 2 * (f x b / L) := by
                rw [mul_pow]; refine mul_le_mul_of_nonneg_left ?_ (by positivity); nlinarith
              linarith
            have := mul_le_mul_of_nonneg_left h4 (hq.1 b)
            calc _ ≤ _ := this
              _ = _ := by ring
        _ ≤ 1 + (ε + ε ^ 2) / L * 1 := by
            rw [Finset.sum_add_distrib, hq.2, ← Finset.mul_sum]
            have := mul_le_mul_of_nonneg_left (hfE x) (show 0 ≤ (ε + ε ^ 2) / L by positivity)
            linarith
        _ ≤ _ := by have := Real.add_one_le_exp ((ε + ε ^ 2) / L); linarith
    have h3 : ∏ s' : Fin S, ∏ m : Fin M, ∑ b, (q b * if (s', m).1 = s then
        Real.exp (ε * (f x b / L)) else 1) ≤ Real.exp ((ε + ε ^ 2) / L * M) := by
      have : ∀ s' : Fin S, ∏ m : Fin M, ∑ b, (q b * if (s', m).1 = s then
          Real.exp (ε * (f x b / L)) else 1) =
          if s' = s then (∑ b, q b * Real.exp (ε * (f x b / L))) ^ M else 1 := by
        intro s'; by_cases hs : s' = s <;> simp [hs, hq.2]
      simp only [this, Finset.prod_ite_eq', Finset.mem_univ, if_true]
      calc _ ≤ (Real.exp ((ε + ε ^ 2) / L)) ^ M := pow_le_pow_left₀
            (Finset.sum_nonneg fun b _ => mul_nonneg (hq.1 b) (Real.exp_pos _).le) h2 M
        _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
    calc _ ≤ Real.exp (-(ε * ((1 + 2 * ε) * (M / L)))) * Real.exp ((ε + ε ^ 2) / L * M) :=
          mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have e2 : ∀ y, ∑ ys, P ys * F2 y ys ≤ Real.exp (-(ε ^ 2 / 4 * (S * M * d))) := by
    intro y
    by_cases hy : d ≤ q y
    swap
    · simp [hF2, hy, (Real.exp_pos _).le]
    have h1 : ∀ ys, P ys * F2 y ys = Real.exp (ε / 2 * ((1 - ε) * (S * M * q y))) *
        ∏ j : Fin S × Fin M, (q (ys j) * Real.exp (-(ε / 2) * if y = ys j then 1 else 0)) := by
      intro ys
      simp only [hP, hF2, hy, if_true]
      rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum, mul_sub, sub_eq_add_neg,
        Real.exp_add, neg_mul]
      ring
    simp_rw [h1]
    rw [← Finset.mul_sum, sum_fun (fun (j : Fin S × Fin M) b =>
      q b * Real.exp (-(ε / 2) * if y = b then 1 else 0))]
    have h2 : ∑ b, q b * Real.exp (-(ε / 2) * if y = b then 1 else 0) ≤
        Real.exp (-(q y * (ε / 2 - ε ^ 2 / 4))) := by
      have h3 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := -(ε / 2))
        (by rw [abs_neg, abs_of_nonneg (by positivity)]; linarith))).2
      calc _ = ∑ b, (q b + if y = b then q b * (Real.exp (-(ε / 2)) - 1) else 0) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            split_ifs <;> simp <;> ring
        _ = 1 + q y * (Real.exp (-(ε / 2)) - 1) := by
            rw [Finset.sum_add_distrib, hq.2]; simp
        _ ≤ 1 + q y * (-(ε / 2) + ε ^ 2 / 4) := by
            have := mul_le_mul_of_nonneg_left (show Real.exp (-(ε / 2)) - 1 ≤ -(ε/2) + ε ^ 2 / 4 by
              linarith) (hq.1 y)
            linarith
        _ ≤ _ := by
            have := Real.add_one_le_exp (-(q y * (ε / 2 - ε ^ 2 / 4))); linarith
    calc _ ≤ Real.exp (ε / 2 * ((1 - ε) * (S * M * q y))) *
          ∏ _j : Fin S × Fin M, Real.exp (-(q y * (ε / 2 - ε ^ 2 / 4))) := by
          refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun j _ => ?_) fun j _ => h2)
            (Real.exp_pos _).le
          exact Finset.sum_nonneg fun b _ => mul_nonneg (hq.1 b) (Real.exp_pos _).le
      _ = Real.exp (-(ε ^ 2 / 4 * (S * M * q y))) := by
          rw [← Real.exp_sum, ← Real.exp_add]; congr 1
          simp; ring
      _ ≤ _ := by
          apply Real.exp_le_exp.2
          have : (S:ℝ) * M * d ≤ S * M * q y := mul_le_mul_of_nonneg_left hy (by positivity)
          have := mul_le_mul_of_nonneg_left this (show 0 ≤ ε ^ 2 / 4 by positivity)
          linarith
  obtain ⟨ys, hys⟩ := exists_lt_one P (fun ys => ∑ a, F1 a ys + ∑ y, F2 y ys) hP0 hP1 (by
    refine lt_of_le_of_lt ?_ h
    simp_rw [mul_add, Finset.mul_sum]
    rw [Finset.sum_add_distrib]
    refine add_le_add ?_ ?_ <;> rw [Finset.sum_comm]
    · calc _ ≤ ∑ _a : Fin S × X, Real.exp (-(ε ^ 2 * (M / L))) := Finset.sum_le_sum fun a _ => e1 a
        _ = _ := by simp
    · calc _ ≤ ∑ _y : Y, Real.exp (-(ε ^ 2 / 4 * (S * M * d))) := Finset.sum_le_sum fun a _ => e2 a
        _ = _ := by simp)
  have F10 : ∀ a ys, 0 ≤ F1 a ys := fun a ys => (Real.exp_pos _).le
  have F20 : ∀ a ys, 0 ≤ F2 a ys := fun a ys => by
    simp only [hF2]; split_ifs; exacts [(Real.exp_pos _).le, le_rfl]
  have g1 : ∀ s x, ∑ m, f x (ys (s, m)) ≤ (1 + 2 * ε) * M := by
    intro s x
    have h1 : F1 (s, x) ys < 1 := by
      have := Finset.single_le_sum (fun a _ => F10 a ys) (Finset.mem_univ (s, x))
      have := Finset.sum_nonneg (fun a (_ : a ∈ Finset.univ) => F20 a ys)
      linarith
    simp only [hF1, Real.exp_lt_one_iff] at h1
    have h2 : (∑ m, f x (ys (s, m))) / L - (1 + 2 * ε) * (M / L) < 0 := by
      by_contra hc; push Not at hc
      have := mul_nonneg he.le hc; linarith
    have h3 : (∑ m, f x (ys (s, m))) / L < ((1 + 2 * ε) * M) / L := by
      rw [mul_div_assoc]; linarith
    exact ((div_lt_div_iff_of_pos_right hL).1 h3).le
  have g2 : ∀ y, d ≤ q y → (1 - ε) * (S * M * q y) ≤ ∑ j, if y = ys j then (1:ℝ) else 0 := by
    intro y hy
    have h1 : F2 y ys < 1 := by
      have := Finset.single_le_sum (fun a _ => F20 a ys) (Finset.mem_univ y)
      have := Finset.sum_nonneg (fun a (_ : a ∈ Finset.univ) => F10 a ys)
      linarith
    simp only [hF2, hy, if_true, Real.exp_lt_one_iff] at h1
    by_contra hc; push Not at hc
    have := mul_nonneg (show 0 ≤ ε / 2 by positivity) (sub_nonneg.2 hc.le); linarith
  set D : ℝ := (1 + 2 * ε) * M with hD
  have hDpos : 0 < D := by positivity
  let m0 : Fin M := ⟨0, hM⟩
  set enc : Fin S → X → Fin M → ℝ := fun s x m => f x (ys (s, m)) / D +
    if m = m0 then 1 - (∑ m, f x (ys (s, m))) / D else 0 with henc
  have hres : ∀ s x, 0 ≤ 1 - (∑ m, f x (ys (s, m))) / D := by
    intro s x; rw [sub_nonneg, div_le_one hDpos]; exact g1 s x
  have henc0 : ∀ s x m, f x (ys (s, m)) / D ≤ enc s x m := by
    intro s x m; simp only [henc]; split_ifs
    · have := hres s x; linarith
    · simp
  have hlaw : ∀ s, IsStochastic (enc s) := by
    intro s x
    refine ⟨fun m => (div_nonneg (hf0 _ _) hDpos.le).trans (henc0 s x m), ?_⟩
    simp only [henc]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' , ← Finset.sum_div]
    simp
  refine ⟨fun s m => ys (s, m), enc, hlaw, fun x => ?_⟩
  refine tv_le_of_dom (hW x) ⟨fun y => ?_, ?_⟩ (G x) (3 * ε) (by positivity) ?_
  · refine Finset.sum_nonneg fun s _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ => ?_)
    refine mul_nonneg ((hlaw s x).1 m) ?_
    split_ifs <;> norm_num
  · rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have : ∀ s, ∑ y, ∑ m, enc s x m * (if y = ys (s, m) then (1:ℝ) else 0) = 1 := by
      intro s; rw [Finset.sum_comm]; simp [(hlaw s x).2]
    simp_rw [this]; simp; field_simp
  · intro y hg
    have hqy := hqG x y hg
    have hfy : f x y * q y = W x y := by simp only [hf, hg, if_true]; field_simp
    calc (1 - 3 * ε) * W x y ≤ (1 - ε) / (1 + 2 * ε) * W x y := by
          refine mul_le_mul_of_nonneg_right ?_ ((hW x).1 y)
          rw [le_div_iff₀ (by positivity)]; nlinarith
      _ = f x y / (S * D) * ((1 - ε) * (S * M * q y)) := by
          rw [← hfy, hD]; field_simp
      _ ≤ f x y / (S * D) * ∑ j, (if y = ys j then (1:ℝ) else 0) :=
          mul_le_mul_of_nonneg_left (g2 y (hG x y hg).2) (div_nonneg (hf0 x y) (by positivity))
      _ = ∑ s, (1 / (S:ℝ)) * ∑ m, f x (ys (s, m)) / D * (if y = ys (s, m) then 1 else 0) := by
          rw [Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          split_ifs with hh
          · rw [← hh]; field_simp
          · simp
      _ ≤ _ := by
          refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (henc0 s x m) ?_) (by positivity)
          split_ifs <;> norm_num

/-- information density mean of a letter -/
def Dl {A B : Type} [Fintype A] [Fintype B] (p : A → ℝ) (w : A → B → ℝ) (a : A) : ℝ :=
  ∑ b, w a b * Real.log (w a b / sourceOutputMarginal p w b)

def hl {A B : Type} [Fintype A] [Fintype B] (p : A → ℝ) (w : A → B → ℝ) (a : A) : ℝ :=
  ∑ b, w a b * (-Real.log (sourceOutputMarginal p w b))

def LogBd {A B : Type} [Fintype A] [Fintype B] (p : A → ℝ) (w : A → B → ℝ) (Λ : ℝ) : Prop :=
  ∀ a b, 0 < p a → 0 < w a b → |Real.log (w a b / sourceOutputMarginal p w b)| ≤ Λ ∧
    |Real.log (sourceOutputMarginal p w b)| ≤ Λ

lemma marg_pos {A B : Type} [Fintype A] [Fintype B] {p : A → ℝ} {w : A → B → ℝ}
    (hp : IsLaw p) (hw : IsStochastic w) {a : A} {b : B} (ha : 0 < p a) (hb : 0 < w a b) :
    0 < sourceOutputMarginal p w b := by
  unfold sourceOutputMarginal
  refine (mul_pos ha hb).trans_le ?_
  exact Finset.single_le_sum (f := fun a => p a * w a b)
    (fun a _ => mul_nonneg (hp.1 a) ((hw a).1 b)) (Finset.mem_univ a)

lemma mean_bd {B : Type} [Fintype B] {q g : B → ℝ} (hq : IsLaw q) {Λ : ℝ}
    (h : ∀ b, 0 < q b → |g b| ≤ Λ) (b : B) (hb : 0 < q b) :
    |g b - ∑ b', q b' * g b'| ≤ 2 * Λ := by
  have h1 : |∑ b', q b' * g b'| ≤ Λ := by
    calc _ ≤ ∑ b', |q b' * g b'| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b', q b' * Λ := by
        refine Finset.sum_le_sum fun b' _ => ?_
        rw [abs_mul, abs_of_nonneg (hq.1 b')]
        rcases (hq.1 b').eq_or_lt with h0 | h0
        · simp [← h0]
        · exact mul_le_mul_of_nonneg_left (h b' h0) h0.le
      _ = Λ := by rw [← Finset.sum_mul, hq.2, one_mul]
  have h2 := h b hb
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- the simulation lemma, functional form -/
lemma sim0 {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] {p : A → ℝ} {w : A → B → ℝ}
    (hp : IsLaw p) (hw : IsStochastic w) {n : ℕ} (hn : 0 < n) {Λ : ℝ} (hΛ : 0 < Λ)
    (hb : LogBd p w Λ) (I H s ε : ℝ) (he : 0 < ε) (he1 : ε ≤ 1 / 2)
    (S M : ℕ) (hS : 0 < S) (hM : 0 < M)
    (h : S * (Fintype.card A : ℝ) ^ n *
        Real.exp (-(ε ^ 2 * (M / Real.exp (I + 2 * Λ * Real.sqrt n * s)))) +
      (Fintype.card B : ℝ) ^ n *
        Real.exp (-(ε ^ 2 / 4 * (S * M * Real.exp (-(H + 2 * Λ * Real.sqrt n * s))))) < 1) :
    ∃ (out : Fin S → Fin M → SourceWord B n) (enc : Fin S → SourceWord A n → Fin M → ℝ),
      (∀ s, IsStochastic (enc s)) ∧
      ∀ x : SourceWord A n, (∀ i, 0 < p (x i)) → ∑ i, Dl p w (x i) ≤ I → ∑ i, hl p w (x i) ≤ H →
        tv (wordChannel w x) (fun y => ∑ s, (1 / (S:ℝ)) * ∑ m, enc s x m *
          (if y = out s m then 1 else 0)) ≤ 3 * ε + 2 * Real.exp (1 - s) := by
  set Q := sourceOutputMarginal p w with hQ
  have hQl : IsLaw Q := marginal_law hp hw
  set T := 2 * Λ * Real.sqrt n * s with hT
  set G : SourceWord A n → SourceWord B n → Prop := fun x y =>
    (∀ i, 0 < p (x i)) ∧ (∀ i, 0 < w (x i) (y i)) ∧
      ∑ i, Real.log (w (x i) (y i) / Q (y i)) ≤ I + T ∧ ∑ i, -Real.log (Q (y i)) ≤ H + T with hG
  have hGd : ∀ x y, G x y → wordChannel w x y ≤ Real.exp (I + T) * wordMass Q y ∧
      Real.exp (-(H + T)) ≤ wordMass Q y := by
    rintro x y ⟨h1, h2, h3, h4⟩
    have hpos : ∀ i, 0 < Q (y i) := fun i => marg_pos hp hw (h1 i) (h2 i)
    constructor
    · have : wordChannel w x y = Real.exp (∑ i, Real.log (w (x i) (y i) / Q (y i))) *
          wordMass Q y := by
        rw [Real.exp_sum]; unfold wordChannel wordMass
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Real.exp_log (div_pos (h2 i) (hpos i)), div_mul_cancel₀ _ (hpos i).ne']
      rw [this]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h3) (wordMass_nonneg hQl y)
    · have : wordMass Q y = Real.exp (-∑ i, -Real.log (Q (y i))) := by
        rw [Finset.sum_neg_distrib, neg_neg, Real.exp_sum]; unfold wordMass
        exact Finset.prod_congr rfl fun i _ => (Real.exp_log (hpos i)).symm
      rw [this]; exact Real.exp_le_exp.2 (by linarith)
  have hcA : (Fintype.card (SourceWord A n) : ℝ) = (Fintype.card A : ℝ) ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
  have hcB : (Fintype.card (SourceWord B n) : ℝ) = (Fintype.card B : ℝ) ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
  rw [← hcA, ← hcB] at h
  have hq1 : IsLaw (wordMass (n := n) Q) := ⟨wordMass_nonneg hQl, wordMass_sum hQl⟩
  obtain ⟨out, enc, hlaw, htv⟩ := cov (wordChannel w) (wordChannel_law hw) (wordMass Q) hq1 G
    (Real.exp (I + T)) (Real.exp (-(H + T))) ε (Real.exp_pos _) (Real.exp_pos _) he he1 hGd
    S M hS hM h
  refine ⟨out, enc, hlaw, ?_⟩
  intro x hx hI hH
  have h0 := htv x
  have e1 := tail hn (fun i => w (x i)) (fun i b => Real.log (w (x i) b / Q b)) (fun i => hw (x i))
    (2 * Λ) (by positivity)
    (fun i b hpos => mean_bd (hw (x i)) (fun b' hb' => (hb (x i) b' (hx i) hb').1) b hpos) s
  have e2 := tail hn (fun i => w (x i)) (fun i b => -Real.log (Q b)) (fun i => hw (x i))
    (2 * Λ) (by positivity)
    (fun i b hpos => mean_bd (hw (x i)) (g := fun b => -Real.log (Q b))
      (fun b' hb' => by rw [abs_neg]; exact (hb (x i) b' (hx i) hb').2) b hpos) s
  have e3 : ∑ y, (if G x y then 0 else wordChannel w x y) ≤ 2 * Real.exp (1 - s) := by
    rw [two_mul]
    refine le_trans ?_ (add_le_add e1 e2)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ => ?_
    have hP : 0 ≤ ∏ i, w (x i) (y i) := wordChannel_nonneg hw x y
    by_cases hg : G x y
    · rw [if_pos hg]
      refine add_nonneg ?_ ?_ <;> split_ifs <;> first | exact hP | exact le_rfl
    · rw [if_neg hg]
      by_cases hpos : ∀ i, 0 < w (x i) (y i)
      · have : ¬ (∑ i, Real.log (w (x i) (y i) / Q (y i)) ≤ I + T ∧
            ∑ i, -Real.log (Q (y i)) ≤ H + T) := fun hh => hg ⟨hx, hpos, hh.1, hh.2⟩
        rw [not_and_or, not_le, not_le] at this
        rcases this with h1 | h1
        · rw [if_pos (by change ∑ i, Dl p w (x i) + T ≤ _; linarith)]
          have : wordChannel w x y = ∏ i, w (x i) (y i) := rfl
          rw [this]
          refine le_add_of_nonneg_right ?_
          split_ifs <;> first | exact hP | exact le_rfl
        · rw [add_comm, if_pos (by change ∑ i, hl p w (x i) + T ≤ _; linarith)]
          have : wordChannel w x y = ∏ i, w (x i) (y i) := rfl
          rw [this]
          refine le_add_of_nonneg_right ?_
          split_ifs <;> first | exact hP | exact le_rfl
      · push Not at hpos
        obtain ⟨i, hi⟩ := hpos
        have : wordChannel w x y = 0 := Finset.prod_eq_zero (Finset.mem_univ i)
          (le_antisymm hi ((hw _).1 _))
        rw [this]
        refine add_nonneg ?_ ?_ <;> split_ifs <;> first | exact hP | exact le_rfl
  have e4 : tv (wordChannel w x) (fun y => ∑ s, (1 / (S:ℝ)) * ∑ m, enc s x m *
      (if y = out s m then 1 else 0)) ≤ 3 * ε + 2 * Real.exp (1 - s) := h0.trans (by linarith)
  exact e4

/-- the simulation lemma -/
lemma sim {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] {p : A → ℝ} {w : A → B → ℝ}
    (hp : IsLaw p) (hw : IsStochastic w) {n : ℕ} (hn : 0 < n) {Λ : ℝ} (hΛ : 0 < Λ)
    (hb : LogBd p w Λ) (I H s ε : ℝ) (he : 0 < ε) (he1 : ε ≤ 1 / 2)
    (S M : ℕ) (hS : 0 < S) (hM : 0 < M)
    (h : S * (Fintype.card A : ℝ) ^ n *
        Real.exp (-(ε ^ 2 * (M / Real.exp (I + 2 * Λ * Real.sqrt n * s)))) +
      (Fintype.card B : ℝ) ^ n *
        Real.exp (-(ε ^ 2 / 4 * (S * M * Real.exp (-(H + 2 * Λ * Real.sqrt n * s))))) < 1) :
    ∃ c : SharedCode A B n, c.size = M ∧ c.seeds = S ∧ c.Uniform ∧ c.PassiveFeedback ∧
      ∀ x : SourceWord A n, (∀ i, 0 < p (x i)) → ∑ i, Dl p w (x i) ≤ I → ∑ i, hl p w (x i) ≤ H →
        tv (wordChannel w x) (c.output x) ≤ 3 * ε + 2 * Real.exp (1 - s) := by
  obtain ⟨out, enc, hlaw, h4⟩ := sim0 hp hw hn hΛ hb I H s ε he he1 S M hS hM h
  refine ⟨{ size := M, size_pos := hM, seeds := S, seeds_pos := hS, seed := fun _ => 1 / (S:ℝ)
            seed_law := ⟨fun _ => by positivity, by
              have : (S:ℝ) ≠ 0 := by exact_mod_cast hS.ne'
              simp [this]⟩
            enc := enc, enc_law := hlaw
            dec := fun s m y => if y = out s m then 1 else 0
            dec_law := fun s m => ⟨fun y => by dsimp only; split_ifs <;> norm_num, by simp⟩ },
    rfl, rfl, fun _ => rfl, ⟨out, fun s m y => rfl⟩, h4⟩

lemma log2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

lemma shannon_log {Y : Type} [Fintype Y] (q : Y → ℝ) :
    shannon q * Real.log 2 = ∑ i, q i * (-Real.log (q i)) := by
  unfold shannon
  rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [logb_eq]; have := log2_pos.ne'; field_simp

lemma sum_p_hl {A B : Type} [Fintype A] [Fintype B] (p : A → ℝ) (w : A → B → ℝ) :
    ∑ a, p a * hl p w a = shannon (sourceOutputMarginal p w) * Real.log 2 := by
  rw [shannon_log]
  unfold hl
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul]
  rfl

lemma sum_p_Dl {A B : Type} [Fintype A] [Fintype B] {p : A → ℝ} {w : A → B → ℝ}
    (hp : IsLaw p) (hw : IsStochastic w) :
    ∑ a, p a * Dl p w a = sourceInformationBits p w * Real.log 2 := by
  unfold sourceInformationBits sourceConditionalEntropyBits
  rw [sub_mul, ← sum_p_hl, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_assoc, shannon_log, ← mul_sub]
  rcases (hp.1 a).eq_or_lt with h0 | h0
  · simp [← h0]
  congr 1
  unfold Dl hl
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rcases ((hw a).1 b).eq_or_lt with h1 | h1
  · simp [← h1]
  rw [Real.log_div h1.ne' (marg_pos hp hw h0 h1).ne']; ring

lemma exists_logBd {A B : Type} [Fintype A] [Fintype B] (p : A → ℝ) (w : A → B → ℝ) :
    ∃ Λ : ℝ, 0 < Λ ∧ LogBd p w Λ := by
  have h1 : 0 ≤ ∑ a, ∑ b, |Real.log (w a b / sourceOutputMarginal p w b)| :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _
  have h2 : 0 ≤ ∑ b, |Real.log (sourceOutputMarginal p w b)| :=
    Finset.sum_nonneg fun b _ => abs_nonneg _
  refine ⟨1 + ∑ a, ∑ b, |Real.log (w a b / sourceOutputMarginal p w b)| +
    ∑ b, |Real.log (sourceOutputMarginal p w b)|, by linarith, fun a b _ _ => ⟨?_, ?_⟩⟩
  · have h3 := Finset.single_le_sum (f := fun b => |Real.log (w a b / sourceOutputMarginal p w b)|)
      (fun b _ => abs_nonneg _) (Finset.mem_univ b)
    have h4 := Finset.single_le_sum
      (f := fun a => ∑ b, |Real.log (w a b / sourceOutputMarginal p w b)|)
      (fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _) (Finset.mem_univ a)
    (try simp only at h3 h4); linarith
  · have h3 := Finset.single_le_sum (f := fun b => |Real.log (sourceOutputMarginal p w b)|)
      (fun b _ => abs_nonneg _) (Finset.mem_univ b)
    (try simp only at h3); linarith

lemma abs_mean {B : Type} [Fintype B] {q g : B → ℝ} (hq : IsLaw q) {Λ : ℝ}
    (h : ∀ b, 0 < q b → |g b| ≤ Λ) : |∑ b', q b' * g b'| ≤ Λ := by
  calc _ ≤ ∑ b', |q b' * g b'| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ b', q b' * Λ := by
      refine Finset.sum_le_sum fun b' _ => ?_
      rw [abs_mul, abs_of_nonneg (hq.1 b')]
      rcases (hq.1 b').eq_or_lt with h0 | h0
      · simp [← h0]
      · exact mul_le_mul_of_nonneg_left (h b' h0) h0.le
    _ = Λ := by rw [← Finset.sum_mul, hq.2, one_mul]

/-- upper tail for a function of iid source letters -/
lemma tail_p {A : Type} [Fintype A] {n : ℕ} (hn : 0 < n) {p g : A → ℝ} (hp : IsLaw p) {Λ : ℝ}
    (hΛ : 0 < Λ) (hg : ∀ a, 0 < p a → |g a| ≤ Λ) (s : ℝ) :
    ∑ x : Fin n → A, (if n * (∑ a, p a * g a) + 2 * Λ * Real.sqrt n * s ≤ ∑ i, g (x i)
      then wordMass p x else 0) ≤ Real.exp (1 - s) := by
  have := tail hn (fun _ => p) (fun _ => g) (fun _ => hp) (2 * Λ) (by positivity)
    (fun i b hb => mean_bd hp hg b hb) s
  simpa [wordMass] using this

/-- the joint law puts mass near 1 on words with large information density -/
lemma dens_prob {A B : Type} [Fintype A] [Fintype B] {p : A → ℝ} {w : A → B → ℝ}
    (hp : IsLaw p) (hw : IsStochastic w) {n : ℕ} (hn : 0 < n) {Λ : ℝ} (hΛ : 0 < Λ)
    (hb : LogBd p w Λ) (s : ℝ) :
    1 - 2 * Real.exp (1 - s) ≤ ∑ x : SourceWord A n, wordMass p x * ∑ y : SourceWord B n,
      if 0 < wordMass (sourceOutputMarginal p w) y ∧
        Real.exp (n * (sourceInformationBits p w * Real.log 2) - 4 * Λ * Real.sqrt n * s) *
          wordMass (sourceOutputMarginal p w) y ≤ wordChannel w x y
      then wordChannel w x y else 0 := by
  set Q := sourceOutputMarginal p w with hQ
  set R := n * (sourceInformationBits p w * Real.log 2) - 4 * Λ * Real.sqrt n * s with hR
  set K := 2 * Λ * Real.sqrt n * s with hK
  have hDb : ∀ a, 0 < p a → |-Dl p w a| ≤ Λ := by
    intro a ha; rw [abs_neg]; exact abs_mean (hw a) fun b hb' => (hb a b ha hb').1
  have t1 := tail_p hn hp hΛ hDb s
  have e1 : (n:ℝ) * ∑ a, p a * -Dl p w a = -(n * (sourceInformationBits p w * Real.log 2)) := by
    rw [← sum_p_Dl hp hw]; simp [Finset.sum_neg_distrib]
  rw [e1] at t1
  have t2 : ∀ x : SourceWord A n, (∀ i, 0 < p (x i)) →
      ∑ y : SourceWord B n, (if ∑ i, -Dl p w (x i) + K ≤ ∑ i, -Real.log (w (x i) (y i) / Q (y i))
        then wordChannel w x y else 0) ≤ Real.exp (1 - s) := by
    intro x hx
    have := tail hn (fun i => w (x i)) (fun i b => -Real.log (w (x i) b / Q b)) (fun i => hw (x i))
      (2 * Λ) (by positivity) (fun i b hpos => mean_bd (hw (x i))
        (g := fun b => -Real.log (w (x i) b / Q b))
        (fun b' hb' => by rw [abs_neg]; exact (hb (x i) b' (hx i) hb').1) b hpos) s
    have e2 : ∀ i, -Dl p w (x i) = ∑ b, w (x i) b * -Real.log (w (x i) b / Q b) := by
      intro i; unfold Dl; simp [Finset.sum_neg_distrib, hQ]
    simp_rw [e2]
    exact this
  have key : ∀ x : SourceWord A n, wordMass p x -
      (if -(n * (sourceInformationBits p w * Real.log 2)) + 2 * Λ * Real.sqrt n * s ≤
        ∑ i, -Dl p w (x i) then wordMass p x else 0) - wordMass p x * Real.exp (1 - s) ≤
      wordMass p x * ∑ y : SourceWord B n, if 0 < wordMass Q y ∧
        Real.exp R * wordMass Q y ≤ wordChannel w x y then wordChannel w x y else 0 := by
    intro x
    have hrhs : 0 ≤ ∑ y : SourceWord B n, if 0 < wordMass Q y ∧
        Real.exp R * wordMass Q y ≤ wordChannel w x y then wordChannel w x y else 0 :=
      Finset.sum_nonneg fun y _ => by split_ifs; exacts [wordChannel_nonneg hw x y, le_rfl]
    rcases (wordMass_nonneg hp x).eq_or_lt with h0 | h0
    · simp [← h0]
    split_ifs with h1
    · have := mul_nonneg h0.le hrhs
      have := mul_nonneg h0.le (Real.exp_pos (1 - s)).le
      linarith
    have hx : ∀ i, 0 < p (x i) := by
      intro i; refine (hp.1 _).lt_of_ne' fun h => h0.ne' (Finset.prod_eq_zero (Finset.mem_univ i) h)
    have h2 := t2 x hx
    have h3 : 1 - Real.exp (1 - s) ≤ ∑ y : SourceWord B n, if 0 < wordMass Q y ∧
        Real.exp R * wordMass Q y ≤ wordChannel w x y then wordChannel w x y else 0 := by
      rw [sub_le_iff_le_add]
      refine le_trans (wordChannel_sum hw x).ge (le_trans ?_ (add_le_add le_rfl h2))
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y _ => ?_
      rcases (wordChannel_nonneg hw x y).eq_or_lt with h4 | h4
      · simp [← h4]
      have hwpos : ∀ i, 0 < w (x i) (y i) := fun i =>
        ((hw _).1 _).lt_of_ne' fun h => h4.ne' (Finset.prod_eq_zero (Finset.mem_univ i) h)
      have hQpos : ∀ i, 0 < Q (y i) := fun i => marg_pos hp hw (hx i) (hwpos i)
      have hQy : 0 < wordMass Q y := Finset.prod_pos fun i _ => hQpos i
      by_cases h5 : ∑ i, -Dl p w (x i) + K ≤ ∑ i, -Real.log (w (x i) (y i) / Q (y i))
      · rw [if_pos h5]
        refine le_add_of_nonneg_left ?_
        split_ifs; exacts [h4.le, le_rfl]
      · rw [if_pos, if_neg h5, add_zero]
        refine ⟨hQy, ?_⟩
        have h6 : wordChannel w x y = Real.exp (∑ i, Real.log (w (x i) (y i) / Q (y i))) *
            wordMass Q y := by
          rw [Real.exp_sum]; unfold wordChannel wordMass
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [Real.exp_log (div_pos (hwpos i) (hQpos i)), div_mul_cancel₀ _ (hQpos i).ne']
        rw [h6]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hQy.le
        rw [Finset.sum_neg_distrib] at h5 h1
        rw [Finset.sum_neg_distrib] at h5
        rw [hR]; linarith
    have := mul_le_mul_of_nonneg_left h3 h0.le
    linarith
  have := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => key x
  refine le_trans ?_ this
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, wordMass_sum hp, ← Finset.sum_mul,
    wordMass_sum hp]
  linarith

/-- one-shot strong converse, arbitrary shared randomness -/
lemma conv_I {A B : Type} [Fintype A] [Fintype B] {p : A → ℝ} {w : A → B → ℝ}
    (hp : IsLaw p) (hw : IsStochastic w) {n : ℕ} (hn : 0 < n) {Λ : ℝ} (hΛ : 0 < Λ)
    (hb : LogBd p w Λ) (s error : ℝ) (c : SharedCode A B n)
    (hc : sourceAverageBlockError p w c.output ≤ error) :
    1 - error - 2 * Real.exp (1 - s) ≤ c.size *
      Real.exp (-(n * (sourceInformationBits p w * Real.log 2) - 4 * Λ * Real.sqrt n * s)) := by
  have h1 := dens_prob hp hw hn hΛ hb s
  set Q := sourceOutputMarginal p w with hQ
  set R := n * (sourceInformationBits p w * Real.log 2) - 4 * Λ * Real.sqrt n * s with hR
  set E : SourceWord A n → SourceWord B n → Prop := fun x y => 0 < wordMass Q y ∧
        Real.exp R * wordMass Q y ≤ wordChannel w x y with hE
  have h2 : ∀ x, ∑ y, (if E x y then wordChannel w x y else 0) ≤
      tv (wordChannel w x) (c.output x) + ∑ y, (if E x y then c.output x y else 0) :=
    fun x => tv_event ((wordChannel_sum hw x).trans (output_law c x).2.symm) (E x)
  have h3 : ∀ y, ∑ x, wordMass p x * (if E x y then 1 else 0) ≤ Real.exp (-R) := by
    intro y
    by_cases hy : 0 < wordMass Q y
    · calc _ ≤ ∑ x, (wordMass p x * wordChannel w x y) * (Real.exp (-R) / wordMass Q y) := by
            refine Finset.sum_le_sum fun x _ => ?_
            rw [mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (wordMass_nonneg hp x)
            split_ifs with h
            · rw [Real.exp_neg, ← mul_div_assoc, le_div_iff₀ hy, one_mul, ← div_eq_mul_inv,
                le_div_iff₀ (Real.exp_pos _), mul_comm]
              exact h.2
            · exact mul_nonneg (wordChannel_nonneg hw x y) (by positivity)
        _ = _ := by
            rw [← Finset.sum_mul, marginal_word]
            change wordMass Q y * (Real.exp (-R) / wordMass Q y) = _
            field_simp
    · have : ∀ x, ¬ E x y := fun x h => hy h.1
      simp [this, (Real.exp_pos _).le]
  have h4 : ∑ x, wordMass p x * ∑ y, (if E x y then c.output x y else 0) ≤
      c.size * Real.exp (-R) := by
    calc _ ≤ ∑ x, wordMass p x * ∑ y, (if E x y then 1 else 0) *
          ∑ s, c.seed s * ∑ m, c.dec s m y := by
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun y _ => ?_) (wordMass_nonneg hp x)
          split_ifs
          · rw [one_mul]
            refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun m _ => ?_) (c.seed_law.1 s)
            have : c.enc s x m ≤ 1 := by
              rw [← (c.enc_law s x).2]
              exact Finset.single_le_sum (fun m _ => (c.enc_law s x).1 m) (Finset.mem_univ m)
            exact mul_le_of_le_one_left ((c.dec_law s m).1 y) this
          · simp
      _ = ∑ y, (∑ s, c.seed s * ∑ m, c.dec s m y) *
            ∑ x, wordMass p x * (if E x y then 1 else 0) := by
          simp_rw [Finset.mul_sum (s := (Finset.univ : Finset (SourceWord B n)))]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          ring
      _ ≤ ∑ y, (∑ s, c.seed s * ∑ m, c.dec s m y) * Real.exp (-R) := by
          refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h3 y) ?_
          exact Finset.sum_nonneg fun s _ => mul_nonneg (c.seed_law.1 s)
            (Finset.sum_nonneg fun m _ => (c.dec_law s m).1 y)
      _ = _ := by
          rw [← Finset.sum_mul, Finset.sum_comm]
          simp_rw [← Finset.mul_sum]
          congr 1
          have : ∀ s, ∑ y, ∑ m, c.dec s m y = c.size := by
            intro s; rw [Finset.sum_comm]; simp [(c.dec_law s _).2]
          simp_rw [this, ← Finset.sum_mul, c.seed_law.2, one_mul]
  have h5 : ∑ x, wordMass p x * ∑ y, (if E x y then wordChannel w x y else 0) ≤
      sourceAverageBlockError p w c.output +
        ∑ x, wordMass p x * ∑ y, (if E x y then c.output x y else 0) := by
    unfold sourceAverageBlockError
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (h2 x) (wordMass_nonneg hp x)
  linarith

lemma Q_bd {A B : Type} [Fintype A] [Fintype B] {p : A → ℝ} {w : A → B → ℝ}
    (hp : IsLaw p) (hw : IsStochastic w) {Λ : ℝ} (hb : LogBd p w Λ) (b : B)
    (hbb : 0 < sourceOutputMarginal p w b) : |Real.log (sourceOutputMarginal p w b)| ≤ Λ := by
  unfold sourceOutputMarginal at hbb
  obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hbb.ne'
  have h1 : 0 < p a := (hp.1 a).lt_of_ne' fun h => ha (by rw [h, zero_mul])
  have h2 : 0 < w a b := ((hw a).1 b).lt_of_ne' fun h => ha (by rw [h, mul_zero])
  exact (hb a b h1 h2).2

/-- output-entropy converse for feedback codes -/
lemma conv_H {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] {p : A → ℝ} {w : A → B → ℝ}
    (hp : IsLaw p) (hw : IsStochastic w) {n : ℕ} (hn : 0 < n) {Λ : ℝ} (hΛ : 0 < Λ)
    (hb : LogBd p w Λ) (s error : ℝ) (c : SharedCode A B n) (hf : c.PassiveFeedback)
    (hc : sourceAverageBlockError p w c.output ≤ error) :
    1 - error - Real.exp (1 - s) ≤ c.seeds * c.size *
      Real.exp (-(n * (shannon (sourceOutputMarginal p w) * Real.log 2)
        - 2 * Λ * Real.sqrt n * s)) := by
  obtain ⟨out, hout⟩ := hf
  set Q := sourceOutputMarginal p w with hQ
  have hQl : IsLaw Q := marginal_law hp hw
  set R := n * (shannon Q * Real.log 2) - 2 * Λ * Real.sqrt n * s with hR
  set T : Finset (SourceWord B n) := Finset.univ.image fun sm : Fin c.seeds × Fin c.size =>
    out sm.1 sm.2 with hT
  have hTc : (T.card : ℝ) ≤ c.seeds * c.size := by
    have := Finset.card_image_le (s := (Finset.univ : Finset (Fin c.seeds × Fin c.size)))
      (f := fun sm => out sm.1 sm.2)
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at this
    exact_mod_cast this
  have t1 := tail_p hn hQl (g := fun b => Real.log (Q b)) hΛ (fun b hbb => Q_bd hp hw hb b hbb) s
  have e1 : (n:ℝ) * ∑ b, Q b * Real.log (Q b) = -(n * (shannon Q * Real.log 2)) := by
    rw [shannon_log]; simp [Finset.sum_neg_distrib]
  rw [e1] at t1
  have h1 : ∑ y, (if y ∉ T then wordMass Q y else 0) ≤ error := by
    refine le_trans ?_ hc
    have : ∀ y, (if y ∉ T then wordMass Q y else 0) =
        ∑ x, wordMass p x * (if y ∉ T then wordChannel w x y else 0) := by
      intro y; by_cases hy : y ∈ T
      · simp [hy]
      · simp only [hy, not_false_iff, if_true]; exact (marginal_word p w y).symm
    simp_rw [this]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (wordMass_nonneg hp x)
    refine (tv_event ((wordChannel_sum hw x).trans (output_law c x).2.symm) (fun y => y ∉ T)).trans ?_
    refine (add_le_of_nonpos_right (Finset.sum_nonpos fun y _ => ?_))
    by_cases hy : y ∈ T
    · simp [hy]
    · simp only [hy, not_false_iff, if_true]
      refine le_of_eq (Finset.sum_eq_zero fun s _ => ?_)
      rw [Finset.sum_eq_zero fun m _ => ?_, mul_zero]
      rw [hout, if_neg, mul_zero]
      rintro rfl
      exact hy (Finset.mem_image.2 ⟨(s, m), Finset.mem_univ _, rfl⟩)
  have h2 : ∑ y : SourceWord B n, wordMass Q y ≤ ∑ y, ((if y ∉ T then wordMass Q y else 0) +
      (if -(n * (shannon Q * Real.log 2)) + 2 * Λ * Real.sqrt n * s ≤ ∑ i, Real.log (Q (y i))
        then wordMass Q y else 0) + if y ∈ T then Real.exp (-R) else 0) := by
    refine Finset.sum_le_sum fun y _ => ?_
    have hy0 := wordMass_nonneg hQl y
    by_cases hy : y ∈ T
    · by_cases h3 : -(n * (shannon Q * Real.log 2)) + 2 * Λ * Real.sqrt n * s ≤
          ∑ i, Real.log (Q (y i))
      · simp only [hy, h3, not_true, if_false, if_true]; linarith [Real.exp_pos (-R)]
      · simp only [hy, h3, not_true, if_false, if_true, zero_add]
        rcases hy0.eq_or_lt with h0 | h0
        · rw [← h0]; exact (Real.exp_pos _).le
        have hpos : ∀ i, 0 < Q (y i) := fun i =>
          (hQl.1 _).lt_of_ne' fun h => h0.ne' (Finset.prod_eq_zero (Finset.mem_univ i) h)
        have : wordMass Q y = Real.exp (∑ i, Real.log (Q (y i))) := by
          rw [Real.exp_sum]; exact Finset.prod_congr rfl fun i _ => (Real.exp_log (hpos i)).symm
        rw [this]; apply Real.exp_le_exp.2; rw [hR]; linarith
    · simp only [hy, not_false_iff, if_true, if_false, add_zero]
      refine le_add_of_nonneg_right ?_
      split_ifs; exacts [hy0, le_rfl]
  rw [wordMass_sum hQl, Finset.sum_add_distrib, Finset.sum_add_distrib] at h2
  have h3 : ∑ y, (if y ∈ T then Real.exp (-R) else 0) ≤ c.seeds * c.size * Real.exp (-R) := by
    simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hTc (Real.exp_pos _).le
  linarith

/-- from an exponential inequality to a logarithmic one -/
lemma log_of_exp {δ M R : ℝ} (hδ : 0 < δ) (hM : 0 < M) (h : δ ≤ M * Real.exp (-R)) :
    R + Real.log δ ≤ Real.log M := by
  have := Real.log_le_log hδ h
  rw [Real.log_mul hM.ne' (Real.exp_pos _).ne', Real.log_exp] at this
  linarith

/-- square-root converse, with explicit constant -/
lemma sqrt_conv {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] {p : A → ℝ} {w : A → B → ℝ}
    (hp : IsLaw p) (hw : IsStochastic w) (error : ℝ) (he1 : error < 1) :
    ∃ k : ℝ, 0 < k ∧ ∀ n : ℕ, 0 < n → ∀ c : SharedCode A B n,
      sourceAverageBlockError p w c.output ≤ error →
        n * sourceInformationBits p w - k * Real.sqrt n ≤ Real.logb 2 (c.size : ℝ) ∧
        (c.PassiveFeedback → n * shannon (sourceOutputMarginal p w) - k * Real.sqrt n ≤
          Real.logb 2 ((c.seeds : ℝ) * c.size)) := by
  obtain ⟨Λ, hΛ, hb⟩ := exists_logBd p w
  set δ := (1 - error) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set s := 1 + |Real.log (δ / 2)| with hs
  have hs0 : 0 < s := by positivity
  have hexp : 2 * Real.exp (1 - s) ≤ δ := by
    have : Real.exp (1 - s) ≤ δ / 2 := by
      rw [← Real.exp_log (show 0 < δ / 2 by positivity)]
      apply Real.exp_le_exp.2; rw [hs]
      have := neg_abs_le (Real.log (δ / 2)); linarith
    linarith
  have hl2 := log2_pos
  refine ⟨(4 * Λ * s + |Real.log δ|) / Real.log 2, by positivity, fun n hn c hc => ?_⟩
  have hsq1 : 1 ≤ Real.sqrt n := by rw [Real.one_le_sqrt]; exact_mod_cast hn
  have hMpos : (0:ℝ) < c.size := by exact_mod_cast c.size_pos
  have hSpos : (0:ℝ) < c.seeds := by exact_mod_cast c.seeds_pos
  have habs : -(|Real.log δ| * Real.sqrt n) ≤ Real.log δ := by
    have := neg_abs_le (Real.log δ)
    have := mul_le_mul_of_nonneg_left hsq1 (abs_nonneg (Real.log δ)); linarith
  have fin : ∀ I V : ℝ, n * (I * Real.log 2) - 4 * Λ * Real.sqrt n * s + Real.log δ ≤ Real.log V →
      n * I - (4 * Λ * s + |Real.log δ|) / Real.log 2 * Real.sqrt n ≤ Real.logb 2 V := by
    intro I V h
    rw [logb_eq, le_div_iff₀ hl2, sub_mul]
    have : (4 * Λ * s + |Real.log δ|) / Real.log 2 * Real.sqrt n * Real.log 2 =
      4 * Λ * Real.sqrt n * s + |Real.log δ| * Real.sqrt n := by field_simp
    rw [this]; linarith
  constructor
  · have h1 := conv_I hp hw hn hΛ hb s error c hc
    exact fin _ _ (log_of_exp hδ0 hMpos (le_trans (by linarith) h1))
  · intro hf
    have h1 := conv_H hp hw hn hΛ hb s error c hf hc
    refine fin _ _ (le_trans ?_ (log_of_exp hδ0 (mul_pos hSpos hMpos) (le_trans
      (by linarith [Real.exp_pos (1 - s)]) h1)))
    have : 0 ≤ Λ * Real.sqrt n * s := by positivity
    linarith

/-- ordinary code on an arbitrary finite message type -/
lemma mkCode {A B : Type} [Fintype B] {n : ℕ} {M : Type} [Fintype M] [Nonempty M]
    (e : SourceWord A n → M → ℝ) (he : IsStochastic e) (d : M → SourceWord B n → ℝ)
    (hd : IsStochastic d) :
    ∃ c : DistributionCompressionCode A B n, c.size = Fintype.card M ∧
      c.output = fun x y => ∑ m, e x m * d m y := by
  let φ := Fintype.equivFin M
  refine ⟨{ size := Fintype.card M, size_pos := Fintype.card_pos
            enc := fun x i => e x (φ.symm i)
            enc_law := fun x => ⟨fun i => (he x).1 _, by
              rw [← (he x).2]; exact Equiv.sum_comp φ.symm (e x)⟩
            dec := fun i => d (φ.symm i), dec_law := fun i => hd _ }, rfl, ?_⟩
  funext x y
  exact Equiv.sum_comp φ.symm (fun m => e x m * d m y)

/-- feedback code on an arbitrary finite message type -/
lemma mkFeedback {A B : Type} [Fintype B] [DecidableEq B] {n S : ℕ} (hS : 0 < S) {M : Type}
    [Fintype M] [Nonempty M] (out : Fin S → M → SourceWord B n)
    (e : Fin S → SourceWord A n → M → ℝ) (he : ∀ s, IsStochastic (e s)) :
    ∃ c : SharedCode A B n, c.size = Fintype.card M ∧ c.seeds = S ∧ c.Uniform ∧
      c.PassiveFeedback ∧ c.output = fun x y =>
        ∑ s, (1 / (S:ℝ)) * ∑ m, e s x m * (if y = out s m then 1 else 0) := by
  let φ := Fintype.equivFin M
  refine ⟨{ size := Fintype.card M, size_pos := Fintype.card_pos, seeds := S, seeds_pos := hS
            seed := fun _ => 1 / (S:ℝ)
            seed_law := ⟨fun _ => by positivity, by
              have : (S:ℝ) ≠ 0 := by exact_mod_cast hS.ne'
              simp [this]⟩
            enc := fun s x i => e s x (φ.symm i)
            enc_law := fun s x => ⟨fun i => (he s x).1 _, by
              rw [← (he s x).2]; exact Equiv.sum_comp φ.symm (e s x)⟩
            dec := fun s i y => if y = out s (φ.symm i) then 1 else 0
            dec_law := fun s m => ⟨fun y => by dsimp only; split_ifs <;> norm_num, by simp⟩ },
    rfl, rfl, fun _ => rfl, ⟨fun s i => out s (φ.symm i), fun s m y => rfl⟩, ?_⟩
  funext x y
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  exact Equiv.sum_comp φ.symm (fun m => e s x m * (if y = out s m then 1 else 0))

/-- an ordinary code is a shared code with one seed -/
lemma toShared {A B : Type} [Fintype B] {n : ℕ} (c : DistributionCompressionCode A B n) :
    ∃ c' : SharedCode A B n, c'.size = c.size ∧ c'.seeds = 1 ∧ c'.output = c.output := by
  refine ⟨{ size := c.size, size_pos := c.size_pos, seeds := 1, seeds_pos := one_pos
            seed := fun _ => 1, seed_law := ⟨fun _ => zero_le_one, by simp⟩
            enc := fun _ => c.enc, enc_law := fun _ => c.enc_law
            dec := fun _ => c.dec, dec_law := fun _ => c.dec_law }, rfl, rfl, ?_⟩
  funext x y
  simp [SharedCode.output, DistributionCompressionCode.output]

lemma dcode_output_law {A B : Type} [Fintype B] {n : ℕ} (c : DistributionCompressionCode A B n) :
    IsStochastic c.output := by
  obtain ⟨c', _, _, h⟩ := toShared c
  rw [← h]; exact output_law c'

/-- the identity code -/
lemma idCode {A B : Type} [Fintype A] [Nonempty A] [Fintype B] {w : A → B → ℝ}
    (hw : IsStochastic w) (n : ℕ) :
    ∃ c : DistributionCompressionCode A B n, c.size = Fintype.card (SourceWord A n) ∧
      c.output = wordChannel w := by
  obtain ⟨c, h1, h2⟩ := mkCode (M := SourceWord A n) (fun x m => if m = x then 1 else 0)
    (fun x => ⟨fun m => by dsimp only; split_ifs <;> norm_num, by simp⟩) (wordChannel w) (wordChannel_law hw)
  refine ⟨c, h1, ?_⟩
  rw [h2]; funext x y; simp

lemma tv_self {A : Type} [Fintype A] (p : A → ℝ) : tv p p = 0 := by simp [tv]

/-- the minimum size is attained -/
lemma minSize_attained {A B : Type} [Fintype A] [Nonempty A] [Fintype B] (p : A → ℝ)
    {w : A → B → ℝ} (hw : IsStochastic w) (n : ℕ) {error : ℝ} (he : 0 ≤ error) :
    ∃ c : DistributionCompressionCode A B n, c.size = minimumSize p w n error ∧
      sourceAverageBlockError p w c.output ≤ error := by
  have hne : {m | ∃ c : DistributionCompressionCode A B n, c.size = m ∧
      sourceAverageBlockError p w c.output ≤ error}.Nonempty := by
    obtain ⟨c, h1, h2⟩ := idCode hw n
    refine ⟨c.size, c, rfl, ?_⟩
    rw [h2]; unfold sourceAverageBlockError; simp [tv_self, he]
  exact Nat.sInf_mem hne

lemma minSize_le {A B : Type} [Fintype A] [Fintype B] (p : A → ℝ)
    (w : A → B → ℝ) (n : ℕ) {error : ℝ} (c : DistributionCompressionCode A B n)
    (hc : sourceAverageBlockError p w c.output ≤ error) : minimumSize p w n error ≤ c.size :=
  Nat.sInf_le ⟨c, rfl, hc⟩

lemma minSize_pos {A B : Type} [Fintype A] [Nonempty A] [Fintype B] (p : A → ℝ)
    {w : A → B → ℝ} (hw : IsStochastic w) (n : ℕ) {error : ℝ} (he : 0 ≤ error) :
    0 < minimumSize p w n error := by
  obtain ⟨c, h1, _⟩ := minSize_attained p hw n he
  rw [← h1]; exact c.size_pos

lemma sizeRate_nonneg {A B : Type} [Fintype A] [Fintype B] (p : A → ℝ)
    (w : A → B → ℝ) (error : ℝ) (n : ℕ) : 0 ≤ sizeRate p w error n := by
  unfold sizeRate
  refine div_nonneg (div_nonneg (Real.log_natCast_nonneg _) log2_pos.le) (by positivity)

lemma sizeRate_le {A B : Type} [Fintype A] [Nonempty A] [Fintype B] (p : A → ℝ)
    {w : A → B → ℝ} (hw : IsStochastic w) {error : ℝ} (he : 0 ≤ error) (n : ℕ)
    (c : DistributionCompressionCode A B (n + 1))
    (hc : sourceAverageBlockError p w c.output ≤ error) :
    sizeRate p w error n ≤ Real.logb 2 c.size / (n + 1) := by
  unfold sizeRate
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [logb_eq, logb_eq]
  refine div_le_div_of_nonneg_right (Real.log_le_log ?_ ?_) log2_pos.le
  · exact_mod_cast minSize_pos p hw _ he
  · exact_mod_cast minSize_le p w _ c hc

lemma sizeRate_bdd {A B : Type} [Fintype A] [Nonempty A] [Fintype B] (p : A → ℝ)
    {w : A → B → ℝ} (hw : IsStochastic w) {error : ℝ} (he : 0 ≤ error) (n : ℕ) :
    sizeRate p w error n ≤ Real.logb 2 (Fintype.card A) := by
  obtain ⟨c, h1, h2⟩ := idCode hw (n + 1)
  refine (sizeRate_le p hw he n c ?_).trans ?_
  · rw [h2]; unfold sourceAverageBlockError; simp [tv_self, he]
  · rw [h1, Fintype.card_fun, Fintype.card_fin]
    push_cast
    rw [Real.logb_pow]; push_cast
    rw [mul_comm, mul_div_assoc, div_self (by positivity), mul_one]

lemma liminf_lower {A B : Type} [Fintype A] [Fintype B] [Nonempty A]
    {p : A → ℝ} {w : A → B → ℝ} (hp : IsLaw p) (hw : IsStochastic w)
    {error : ℝ} (he : 0 < error) (he1 : error < 1) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, sourceInformationBits p w - η ≤ sizeRate p w error n := by
  obtain ⟨k, hk, h⟩ := sqrt_conv hp hw error he1
  obtain ⟨N, hN⟩ := exists_nat_gt ((k / η) ^ 2)
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨c, h1, h2⟩ := minSize_attained p hw (n + 1) he.le
  obtain ⟨c', h3, _, h4⟩ := toShared c
  have h5 := (h (n + 1) n.succ_pos c' (by rw [h4]; exact h2)).1
  rw [h3, h1] at h5
  unfold sizeRate
  have hn1 : (0:ℝ) < n + 1 := by positivity
  rw [le_div_iff₀ hn1]
  push_cast at h5
  refine le_trans ?_ h5
  have h6 : k / η ≤ Real.sqrt (n + 1) := by
    apply Real.le_sqrt_of_sq_le
    have : (N:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [div_le_iff₀ hη] at h6
  have h7 := mul_le_mul_of_nonneg_left h6 (Real.sqrt_nonneg ((n:ℝ) + 1))
  have h8 := Real.mul_self_sqrt hn1.le
  nlinarith

lemma th3 {A B : Type} [Fintype A] [Fintype B] [Nonempty A]
    (p : A → ℝ) (w : A → B → ℝ) (hp : IsLaw p) (hw : IsStochastic w)
    (error : ℝ) (he : 0 < error) (he1 : error < 1) :
    sourceInformationBits p w ≤ Filter.liminf (sizeRate p w error) atTop := by
  refine le_of_forall_pos_sub_le fun η hη => ?_
  refine le_liminf_of_le ?_ (liminf_lower hp hw he he1 hη)
  exact (isBoundedUnder_of ⟨_, fun n => sizeRate_bdd p hw he.le n⟩ :
    IsBoundedUnder (· ≤ ·) atTop (sizeRate p w error)).isCoboundedUnder_ge

/-! ### minimum encoder entropy -/

def IsC {X Y : Type} [Fintype X] [Fintype Y] (W : X → Y → ℝ) (k : ℕ) (e : X → Fin k → ℝ)
    (d : Fin k → Y → ℝ) : Prop :=
  (∀ x, IsLaw (e x)) ∧ (∀ m, IsLaw (d m)) ∧ ∀ x y, ∑ m, e x m * d m y = W x y

def mu {X M : Type} [Fintype X] (P : X → ℝ) (e : X → M → ℝ) (m : M) : ℝ := ∑ x, P x * e x m

def Hn {M : Type} [Fintype M] (v : M → ℝ) : ℝ := ∑ m, Real.negMulLog (v m)

lemma shannon_Hn {M : Type} [Fintype M] (v : M → ℝ) : shannon v * Real.log 2 = Hn v := by
  rw [shannon_log]; unfold Hn Real.negMulLog
  exact Finset.sum_congr rfl fun i _ => by ring

lemma transfer {a b h : ℝ} (hab : b ≤ a) (hh : 0 < h) (hb : h ≤ b) :
    Real.negMulLog (a + h) + Real.negMulLog (b - h) < Real.negMulLog a + Real.negMulLog b := by
  have hc := Real.strictConcaveOn_negMulLog
  have hD : 0 < a - b + 2 * h := by linarith
  set u := h / (a - b + 2 * h) with hu
  have hu0 : 0 < u := div_pos hh hD
  have hu1 : u < 1 := by rw [hu, div_lt_one hD]; linarith
  have huD : u * (a - b + 2 * h) = h := div_mul_cancel₀ _ hD.ne'
  have m1 : a + h ∈ Set.Ici (0:ℝ) := by simp only [Set.mem_Ici]; linarith
  have m2 : b - h ∈ Set.Ici (0:ℝ) := by simp only [Set.mem_Ici]; linarith
  have hne : a + h ≠ b - h := by intro h'; linarith
  have h1 := hc.2 m1 m2 hne (show 0 < 1 - u by linarith) hu0 (by ring)
  have h2 := hc.2 m1 m2 hne hu0 (show 0 < 1 - u by linarith) (by ring)
  simp only [smul_eq_mul] at h1 h2
  have e1 : (1 - u) * (a + h) + u * (b - h) = a := by linear_combination -huD
  have e2 : u * (a + h) + (1 - u) * (b - h) = b := by linear_combination huD
  rw [e1] at h1; rw [e2] at h2
  linarith

lemma two_change {M : Type} [Fintype M] (v v' : M → ℝ) (a b : M) (hab : a ≠ b)
    (h : ∀ m, m ≠ a ∧ m ≠ b → v' m = v m) :
    Hn v' - Hn v = (Real.negMulLog (v' a) - Real.negMulLog (v a)) +
      (Real.negMulLog (v' b) - Real.negMulLog (v b)) := by
  unfold Hn
  rw [← Finset.sum_sub_distrib]
  exact Fintype.sum_eq_add a b hab fun m hm => by rw [h m hm, sub_self]

lemma exists_t {M : Type} [Fintype M] (v c : M → ℝ) (hv : ∀ m, 0 ≤ v m)
    (hc : ∀ m, c m ≠ 0 → 0 < v m) : ∃ t : ℝ, 0 < t ∧ ∀ m, 0 ≤ v m + t * c m ∧ 0 ≤ v m - t * c m := by
  have key : ∀ m, ∃ t : ℝ, 0 < t ∧ ∀ t', 0 ≤ t' → t' ≤ t → t' * |c m| ≤ v m := by
    intro m
    by_cases h : c m = 0
    · exact ⟨1, one_pos, fun t' _ _ => by simp [h, hv m]⟩
    · refine ⟨v m / |c m|, div_pos (hc m h) (abs_pos.2 h), fun t' _ ht' => ?_⟩
      rwa [le_div_iff₀ (abs_pos.2 h)] at ht'
  choose T hT0 hT using key
  obtain ⟨t, ht0, ht⟩ : ∃ t : ℝ, 0 < t ∧ ∀ m, t ≤ T m := by
    rcases isEmpty_or_nonempty M with h | h
    · exact ⟨1, one_pos, fun m => isEmptyElim m⟩
    · obtain ⟨m0, hm0⟩ := Finite.exists_min T
      exact ⟨T m0, hT0 m0, hm0⟩
  refine ⟨t, ht0, fun m => ?_⟩
  have h1 := hT m t ht0.le (ht m)
  have h2 := mul_le_mul_of_nonneg_left (le_abs_self (c m)) ht0.le
  have h3 := mul_le_mul_of_nonneg_left (neg_abs_le (c m)) ht0.le
  constructor <;> linarith

section
variable {X Y : Type} [Fintype X] [Fintype Y] {W : X → Y → ℝ} {P : X → ℝ} {k : ℕ}
  {e : X → Fin k → ℝ} {d : Fin k → Y → ℝ}

lemma move (hP : ∀ x, 0 < P x) (hC : IsC W k e d) (x : X) (a b : Fin k) (hab : a ≠ b)
    (hpriv : ∀ x', x' ≠ x → e x' a = 0) (t : ℝ) (h1 : 0 < e x a + t) (h2 : 0 ≤ e x b - t)
    (h3 : ∀ y, 0 ≤ e x a * d a y + t * d b y) :
    ∃ e' d', IsC W k e' d' ∧ mu P e' a = mu P e a + P x * t ∧ mu P e' b = mu P e b - P x * t ∧
      ∀ m, m ≠ a ∧ m ≠ b → mu P e' m = mu P e m := by
  obtain ⟨he, hd, hW⟩ := hC
  set δ : Fin k → ℝ := fun m => (if m = a then t else 0) - (if m = b then t else 0) with hδ
  have hδs : ∀ f : Fin k → ℝ, ∑ m, δ m * f m = t * f a - t * f b := by
    intro f; simp [hδ, sub_mul, Finset.sum_sub_distrib]
  set e' : X → Fin k → ℝ := fun x' m => e x' m + if x' = x then δ m else 0 with he'
  set d' : Fin k → Y → ℝ := fun m y => if m = a then (e x a * d a y + t * d b y) / (e x a + t)
    else d m y with hd'
  have hmu : ∀ m, mu P e' m = mu P e m + P x * δ m := by
    intro m; unfold mu; simp only [he', mul_add, Finset.sum_add_distrib]; simp
  refine ⟨e', d', ⟨fun x' => ⟨fun m => ?_, ?_⟩, fun m => ⟨fun y => ?_, ?_⟩, fun x' y => ?_⟩, ?_, ?_, ?_⟩
  · simp only [he', hδ]
    by_cases hx : x' = x
    · subst hx
      by_cases ha : m = a
      · subst ha; simp [hab]; exact h1.le
      · by_cases hb : m = b
        · subst hb; simp [ha]; linarith
        · simp [ha, hb, (he x').1 m]
    · simp [hx, (he x').1 m]
  · simp only [he', Finset.sum_add_distrib, (he x').2]
    split_ifs
    · have := hδs (fun _ => 1); simp only [mul_one, sub_self] at this; rw [this]; ring
    · simp
  · simp only [hd']; split_ifs
    · exact div_nonneg (h3 y) h1.le
    · exact (hd m).1 y
  · simp only [hd']; split_ifs
    · rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        (hd a).2, (hd b).2]; field_simp
    · exact (hd m).2
  · rw [← hW x' y]
    by_cases hx : x' = x
    · subst hx
      have : ∀ m, e' x' m * d' m y = e x' m * d m y + δ m * d m y +
          if m = a then (e x' a + t) * (d' a y - d a y) else 0 := by
        intro m
        simp only [he', if_true]
        split_ifs with hm
        · subst hm; simp [hδ, hab]; ring
        · simp [hd', hm]; ring
      simp_rw [this]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hδs]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, hd']
      field_simp; ring
    · refine Finset.sum_congr rfl fun m _ => ?_
      simp only [he', hx, if_false, add_zero, hd']
      split_ifs with hm
      · rw [hm, hpriv x' hx]; ring
      · rfl
  · rw [hmu]; simp [hδ, hab]
  · rw [hmu]; simp [hδ, hab.symm]; ring
  · intro m hm; rw [hmu]; simp [hδ, hm.1, hm.2]

variable (hP : ∀ x, 0 < P x) (hC : IsC W k e d)
  (hmin : ∀ e' d', IsC W k e' d' → Hn (mu P e) ≤ Hn (mu P e'))

include hP hC in
lemma mu_ge (x : X) (m : Fin k) : P x * e x m ≤ mu P e m :=
  Finset.single_le_sum (f := fun x => P x * e x m)
    (fun x _ => mul_nonneg (hP x).le ((hC.1 x).1 m)) (Finset.mem_univ x)

include hP hC hmin in
/-- a private message has strictly smaller mass than any other message of its letter -/
lemma priv_lt (x : X) (a b : Fin k) (hab : a ≠ b) (hpriv : ∀ x', x' ≠ x → e x' a = 0)
    (ha : 0 < e x a) (hb : 0 < e x b) : mu P e a < mu P e b := by
  by_contra hc; push Not at hc
  obtain ⟨e', d', h1, h2, h3, h4⟩ := move hP hC x a b hab hpriv (e x b) (by linarith) (by simp)
    (fun y => add_nonneg (mul_nonneg ha.le ((hC.2.1 a).1 y)) (mul_nonneg hb.le ((hC.2.1 b).1 y)))
  have h5 := two_change _ _ a b hab h4
  have h6 := transfer hc (mul_pos (hP x) hb) (mu_ge hP hC x b)
  have := hmin e' d' h1
  rw [h2, h3] at h5; linarith

include hP hC hmin in
/-- a private message of a letter with another message has a zero of its decoder -/
lemma priv_zero (x : X) (a b : Fin k) (hab : a ≠ b) (hpriv : ∀ x', x' ≠ x → e x' a = 0)
    (ha : 0 < e x a) (hb : 0 < e x b) : ∃ y, d a y = 0 := by
  by_contra hc; push Not at hc
  have hlt := priv_lt hP hC hmin x a b hab hpriv ha hb
  obtain ⟨t, ht0, ht⟩ := exists_t (M := Option Y) (fun o => o.elim (e x a) fun y => e x a * d a y)
    (fun o => o.elim 2 fun y => d b y)
    (fun o => by cases o with
      | none => exact ha.le
      | some y => exact mul_nonneg ha.le ((hC.2.1 a).1 y))
    (fun o _ => by cases o with
      | none => exact ha
      | some y => exact mul_pos ha (((hC.2.1 a).1 y).lt_of_ne' (hc y)))
  have hta : t < e x a := by have := (ht none).2; simp only [Option.elim] at this; linarith
  obtain ⟨e', d', h1, h2, h3, h4⟩ := move hP hC x a b hab hpriv (-t) (by linarith) (by linarith)
    (fun y => by have := (ht (some y)).2; simp only [Option.elim] at this; linarith)
  have h5 := two_change _ _ a b hab h4
  have h6 := transfer hlt.le (mul_pos (hP x) ht0)
    ((mul_le_mul_of_nonneg_left hta.le (hP x).le).trans (mu_ge hP hC x a))
  have := hmin e' d' h1
  rw [h2, h3, show mu P e a + P x * -t = mu P e a - P x * t by ring,
    show mu P e b - P x * -t = mu P e b + P x * t by ring] at h5
  linarith

include hP hC hmin in
/-- distinct used messages have distinct decoders -/
lemma dec_inj_aux (a b : Fin k) (hab : a ≠ b) (hd : d a = d b)
    (hb : 0 < mu P e b) (hle : mu P e b ≤ mu P e a) : False := by
  obtain ⟨he, hdl, hW⟩ := hC
  set δ : X → Fin k → ℝ := fun x m => (if m = a then e x b else 0) - (if m = b then e x b else 0)
    with hδ
  have hδs : ∀ x, ∀ f : Fin k → ℝ, ∑ m, δ x m * f m = e x b * f a - e x b * f b := by
    intro x f; simp [hδ, sub_mul, Finset.sum_sub_distrib]
  have h1 : IsC W k (fun x m => e x m + δ x m) d := by
    refine ⟨fun x => ⟨fun m => ?_, ?_⟩, hdl, fun x y => ?_⟩
    · have h0 := (he x).1 b; have h1 := (he x).1 m
      simp only [hδ]
      by_cases hma : m = a
      · subst hma; simp [hab]; linarith
      · by_cases hmb : m = b
        · subst hmb; simp [hma]
        · simp [hma, hmb, h1]
    · rw [Finset.sum_add_distrib, (he x).2]
      have := hδs x (fun _ => 1); simp only [mul_one, sub_self] at this; rw [this]; ring
    · simp_rw [add_mul]
      rw [Finset.sum_add_distrib, hW, hδs, hd]; ring
  have hmu : ∀ m, mu P (fun x m => e x m + δ x m) m = mu P e m +
      ((if m = a then mu P e b else 0) - (if m = b then mu P e b else 0)) := by
    intro m; unfold mu
    simp only [hδ, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    split_ifs <;> simp
  have h5 := two_change (mu P e) (mu P fun x m => e x m + δ x m) a b hab
    (fun m hm => by rw [hmu m]; simp [hm.1, hm.2])
  have ha' : mu P (fun x m => e x m + δ x m) a = mu P e a + mu P e b := by
    rw [hmu a]; simp [hab]
  have hb' : mu P (fun x m => e x m + δ x m) b = mu P e b - mu P e b := by
    rw [hmu b]; simp [hab.symm]
  have h6 := transfer hle hb le_rfl
  have := hmin _ d h1
  rw [ha', hb'] at h5
  linarith

include hP hC hmin in
lemma dec_inj (a b : Fin k) (hd : d a = d b) (ha : 0 < mu P e a) (hb : 0 < mu P e b) : a = b := by
  by_contra hab
  rcases le_total (mu P e b) (mu P e a) with h | h
  · exact dec_inj_aux hP hC hmin a b hab hd hb h
  · exact dec_inj_aux hP hC hmin b a (Ne.symm hab) hd.symm ha h

include hP hC hmin in
/-- each letter uses at most `card Y` messages -/
lemma row_card (x : X) : (Finset.univ.filter fun m => 0 < e x m).card ≤ Fintype.card Y := by
  by_contra hc; push Not at hc
  have hnl : ¬ LinearIndependent ℝ (fun m : {m // 0 < e x m} => d m.1) := by
    intro h
    have := h.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_subtype] at this
    omega
  rw [Fintype.not_linearIndependent_iff] at hnl
  obtain ⟨g, hg, i, hi⟩ := hnl
  set c : Fin k → ℝ := fun m => if h : 0 < e x m then g ⟨m, h⟩ else 0 with hcdef
  have hcsum : ∀ f : Fin k → ℝ, ∑ m, c m * f m = ∑ i : {m // 0 < e x m}, g i * f i.1 := by
    intro f
    calc ∑ m, c m * f m = ∑ m ∈ Finset.univ.filter (fun m => 0 < e x m), c m * f m := by
          refine (Finset.sum_filter_of_ne fun m _ hm => ?_).symm
          by_contra h; exact hm (by simp only [hcdef, h, dif_neg, not_false_iff, zero_mul])
      _ = ∑ i : {m // 0 < e x m}, c i.1 * f i.1 := Finset.sum_subtype _ (by simp) _
      _ = _ := Finset.sum_congr rfl fun i _ => by simp only [hcdef, i.2, dif_pos]
  have hcy : ∀ y, ∑ m, c m * d m y = 0 := by
    intro y; rw [hcsum (fun m => d m y)]
    have := congrFun hg y
    simpa using this
  have hc0 : ∑ m, c m = 0 := by
    have : ∑ y, ∑ m, c m * d m y = 0 := Finset.sum_eq_zero fun y _ => hcy y
    rw [Finset.sum_comm] at this
    simp_rw [← Finset.mul_sum, (hC.2.1 _).2, mul_one] at this
    exact this
  obtain ⟨t, ht0, ht⟩ := exists_t (e x) c (hC.1 x).1 (fun m hm => by
    by_contra h; exact hm (by simp only [hcdef, h, dif_neg, not_false_iff]))
  have mk : ∀ u : ℝ, (∀ m, 0 ≤ e x m + u * c m) →
      IsC W k (fun x' m => e x' m + if x' = x then u * c m else 0) d ∧
      ∀ m, mu P (fun x' m => e x' m + if x' = x then u * c m else 0) m = mu P e m + P x * (u * c m) := by
    intro u hu
    refine ⟨⟨fun x' => ⟨fun m => ?_, ?_⟩, hC.2.1, fun x' y => ?_⟩, fun m => ?_⟩
    · by_cases hx : x' = x
      · subst hx; simpa using hu m
      · simpa [hx] using (hC.1 x').1 m
    · rw [Finset.sum_add_distrib, (hC.1 x').2]
      split_ifs
      · rw [← Finset.mul_sum, hc0]; ring
      · simp
    · simp_rw [add_mul]
      rw [Finset.sum_add_distrib, hC.2.2]
      by_cases hx : x' = x
      · simp only [hx, if_true, mul_assoc]; rw [← Finset.mul_sum, hcy]; ring
      · simp [hx]
    · unfold mu; simp only [mul_add, Finset.sum_add_distrib]; simp
  obtain ⟨a1, a2⟩ := mk t (fun m => (ht m).1)
  obtain ⟨b1, b2⟩ := mk (-t) (fun m => by have := (ht m).2; linarith)
  have h1 := hmin _ d a1
  have h2 := hmin _ d b1
  have h3 : Hn (mu P (fun x' m => e x' m + if x' = x then t * c m else 0)) +
      Hn (mu P (fun x' m => e x' m + if x' = x then -t * c m else 0)) < 2 * Hn (mu P e) := by
    unfold Hn
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    have hnn1 : ∀ m, 0 ≤ mu P e m + P x * (t * c m) := fun m => by
      rw [← a2 m]; exact Finset.sum_nonneg fun x' _ => mul_nonneg (hP x').le ((a1.1 x').1 m)
    have hnn2 : ∀ m, 0 ≤ mu P e m + P x * (-t * c m) := fun m => by
      rw [← b2 m]; exact Finset.sum_nonneg fun x' _ => mul_nonneg (hP x').le ((b1.1 x').1 m)
    have hconc := Real.strictConcaveOn_negMulLog
    refine Finset.sum_lt_sum (fun m _ => ?_) ⟨i.1, Finset.mem_univ _, ?_⟩
    · rw [a2 m, b2 m]
      have := hconc.concaveOn.2 (Set.mem_Ici.2 (hnn1 m)) (Set.mem_Ici.2 (hnn2 m))
        (show (0:ℝ) ≤ 1 / 2 by norm_num) (show (0:ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
      simp only [smul_eq_mul] at this
      rw [show 1 / 2 * (mu P e m + P x * (t * c m)) + 1 / 2 * (mu P e m + P x * (-t * c m)) =
        mu P e m by ring] at this
      linarith
    · rw [a2 i.1, b2 i.1]
      have hci : c i.1 ≠ 0 := by simp only [hcdef, i.2, dif_pos]; exact hi
      have hne : P x * (t * c i.1) ≠ 0 := mul_ne_zero (hP x).ne' (mul_ne_zero ht0.ne' hci)
      have := hconc.2 (Set.mem_Ici.2 (hnn1 i.1)) (Set.mem_Ici.2 (hnn2 i.1))
        (by intro h; apply hne; linarith)
        (show (0:ℝ) < 1 / 2 by norm_num) (show (0:ℝ) < 1 / 2 by norm_num) (by norm_num)
      simp only [smul_eq_mul] at this
      rw [show 1 / 2 * (mu P e i.1 + P x * (t * c i.1)) + 1 / 2 * (mu P e i.1 + P x * (-t * c i.1)) =
        mu P e i.1 by ring] at this
      linarith
  linarith

include hP hC hmin in
/-- the cardinality bound on the messages in use -/
lemma count_used [Nonempty X] (hD : 2 ≤ Fintype.card Y) :
    (Finset.univ.filter fun m => 0 < mu P e m).card ≤ Fintype.card X * (Fintype.card Y - 1) + 1 := by
  set dg : Fin k → ℕ := fun m => (Finset.univ.filter fun x => 0 < e x m).card with hdg
  set dx : X → ℕ := fun x => (Finset.univ.filter fun m => 0 < e x m).card with hdx
  have hsum : ∑ m, dg m = ∑ x, dx x := by
    simp only [hdg, hdx, Finset.card_filter]; exact Finset.sum_comm
  have hrow : ∀ x, dx x ≤ Fintype.card Y := fun x => row_card hP hC hmin x
  have hmupos : ∀ x m, 0 < e x m → 0 < mu P e m := fun x m h =>
    (mul_pos (hP x) h).trans_le (mu_ge hP hC x m)
  have hdg1 : ∀ m, 0 < mu P e m → 1 ≤ dg m := by
    intro m hm
    obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm.ne'
    have : 0 < e x m := ((hC.1 x).1 m).lt_of_ne' fun h => hx (by rw [h, mul_zero])
    exact Finset.card_pos.2 ⟨x, by simp [this]⟩
  have h2U : 2 * (Finset.univ.filter fun m => 0 < mu P e m).card ≤
      ∑ m, dg m + (Finset.univ.filter fun m => dg m = 1).card := by
    rw [Finset.card_filter, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m _ => ?_
    by_cases h : 0 < mu P e m
    · have := hdg1 m h
      split_ifs <;> omega
    · simp [h]
  have hown : ∀ m, ∃ x, dg m = 1 → 0 < e x m ∧ ∀ x', x' ≠ x → e x' m = 0 := by
    intro m
    by_cases h : dg m = 1
    · obtain ⟨x, hx⟩ := Finset.card_eq_one.1 h
      refine ⟨x, fun _ => ⟨?_, fun x' hx' => ?_⟩⟩
      · have : x ∈ Finset.univ.filter fun x => 0 < e x m := by rw [hx]; simp
        simpa using this
      · by_contra hne
        have : x' ∈ Finset.univ.filter fun x => 0 < e x m := by
          simp [((hC.1 x').1 m).lt_of_ne' hne]
        rw [hx] at this; exact hx' (by simpa using this)
    · exact ⟨Classical.arbitrary X, fun h' => absurd h' h⟩
  choose o ho using hown
  have hinj : ∀ m m', dg m = 1 → dg m' = 1 → o m = o m' → m = m' := by
    intro m m' h h' hoo
    by_contra hne
    obtain ⟨a1, a2⟩ := ho m h
    obtain ⟨b1, b2⟩ := ho m' h'
    rw [← hoo] at b1 b2
    exact lt_asymm (priv_lt hP hC hmin (o m) m m' hne a2 a1 b1)
      (priv_lt hP hC hmin (o m) m' m (Ne.symm hne) b2 b1 a1)
  have hcardP : (Finset.univ.filter fun m => dg m = 1).card ≤ Fintype.card X := by
    rw [← Finset.card_univ]
    refine Finset.card_le_card_of_injOn o (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
    intro m hm m' hm' h
    exact hinj m m' (by simpa using hm) (by simpa using hm') h
  rcases Nat.lt_or_ge (Fintype.card Y) 3 with hY | hY
  · have hY2 : Fintype.card Y = 2 := by omega
    rw [hY2] at hrow ⊢
    set A1 := Finset.univ.filter fun m => dg m = 1 ∧ dx (o m) = 1 with hA1
    set A2 := Finset.univ.filter fun m => dg m = 1 ∧ dx (o m) ≠ 1 with hA2
    have hsplit : (Finset.univ.filter fun m => dg m = 1).card ≤ A1.card + A2.card := by
      refine (Finset.card_le_card ?_).trans (Finset.card_union_le A1 A2)
      intro m hm
      simp only [hA1, hA2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
      tauto
    have hA1c : A1.card ≤ (Finset.univ.filter fun x => dx x = 1).card := by
      refine Finset.card_le_card_of_injOn o ?_ ?_
      · intro m hm; simp only [hA1, Finset.coe_filter, Finset.mem_univ, true_and,
          Set.mem_setOf_eq] at hm ⊢; exact hm.2
      · intro m hm m' hm' h
        simp only [hA1, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hm hm'
        exact hinj m m' hm.1 hm'.1 h
    have hz : ∀ m, ∃ y, m ∈ A2 → d m y = 0 := by
      intro m
      by_cases hm : m ∈ A2
      · simp only [hA2, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        obtain ⟨a1, a2⟩ := ho m hm.1
        have h1 : 1 < dx (o m) := by
          have : 0 < dx (o m) := Finset.card_pos.2 ⟨m, by simp [a1]⟩
          have := hm.2; omega
        obtain ⟨b, hb, hbm⟩ := Finset.exists_mem_ne h1 m
        obtain ⟨y, hy⟩ := priv_zero hP hC hmin (o m) m b hbm.symm a2 a1 (by simpa using hb)
        exact ⟨y, fun _ => hy⟩
      · haveI : Nonempty Y := Fintype.card_pos_iff.1 (by omega)
        exact ⟨Classical.arbitrary Y, fun h => absurd h hm⟩
    choose z hz using hz
    have hA2c : A2.card ≤ 2 := by
      rw [← hY2, ← Finset.card_univ]
      refine Finset.card_le_card_of_injOn z (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
      intro m hm m' hm' h
      have q1 := hz m hm
      have q2 := hz m' hm'
      rw [← h] at q2
      have hdd : d m = d m' := by
        obtain ⟨y1, y2, h12, huniv⟩ := Finset.card_eq_two.1 (Finset.card_univ.trans hY2)
        have s1 := (hC.2.1 m).2
        have s2 := (hC.2.1 m').2
        rw [huniv, Finset.sum_pair h12] at s1 s2
        have hmem : ∀ y : Y, y = y1 ∨ y = y2 := fun y => by
          have := Finset.mem_univ y; rw [huniv] at this; simpa using this
        funext y
        rcases hmem (z m) with g | g <;> rw [g] at q1 q2 <;> rcases hmem y with g' | g' <;>
          rw [g'] <;> linarith
      simp only [hA2, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hm hm'
      exact dec_inj hP hC hmin m m' hdd (hmupos _ _ (ho m hm.1).1) (hmupos _ _ (ho m' hm'.1).1)
    have hfin : ∑ x, dx x + (Finset.univ.filter fun x => dx x = 1).card ≤ 2 * Fintype.card X := by
      rw [Finset.card_filter, ← Finset.sum_add_distrib]
      calc _ ≤ ∑ _x : X, 2 := Finset.sum_le_sum fun x _ => by
            have := hrow x; split_ifs <;> omega
        _ = _ := by simp [mul_comm]
    omega
  · have hs2 : ∑ x, dx x ≤ Fintype.card X * Fintype.card Y := by
      calc _ ≤ ∑ _x : X, Fintype.card Y := Finset.sum_le_sum fun x _ => hrow x
        _ = _ := by simp
    obtain ⟨D, hD'⟩ : ∃ D, Fintype.card Y = D + 1 := ⟨Fintype.card Y - 1, by omega⟩
    rw [hD'] at hs2 hY ⊢
    have h3 : 2 ≤ D := by omega
    have h4 := Nat.mul_le_mul_left (Fintype.card X) h3
    have h5 : Fintype.card X * (D + 1) = Fintype.card X * D + Fintype.card X := by ring
    simp only [Nat.add_sub_cancel]
    omega

include hP hC in
lemma restrict_used : ∃ e' d',
    IsC W (Finset.univ.filter fun m => 0 < mu P e m).card e' d' ∧ Hn (mu P e') = Hn (mu P e) := by
  let φ : {m // 0 < mu P e m} ≃ Fin (Finset.univ.filter fun m => 0 < mu P e m).card :=
    Fintype.equivFinOfCardEq (Fintype.card_subtype _)
  have hz : ∀ x m, ¬ 0 < mu P e m → e x m = 0 := by
    intro x m h
    by_contra hne
    exact h ((mul_pos (hP x) (((hC.1 x).1 m).lt_of_ne' hne)).trans_le (mu_ge hP hC x m))
  have key : ∀ f : Fin k → ℝ, (∀ m, ¬ 0 < mu P e m → f m = 0) →
      ∑ j, f (φ.symm j).1 = ∑ m, f m := by
    intro f hf
    rw [Equiv.sum_comp φ.symm (fun u => f u.1)]
    rw [← Finset.sum_subtype (Finset.univ.filter fun m => 0 < mu P e m) (by simp) f]
    refine Finset.sum_filter_of_ne fun m _ hm => ?_
    by_contra h; exact hm (hf m h)
  refine ⟨fun x j => e x (φ.symm j).1, fun j => d (φ.symm j).1, ⟨fun x => ⟨fun j => (hC.1 x).1 _, ?_⟩,
    fun j => hC.2.1 _, fun x y => ?_⟩, ?_⟩
  · rw [key (e x) (hz x)]; exact (hC.1 x).2
  · rw [key (fun m => e x m * d m y) (fun m hm => by rw [hz x m hm, zero_mul])]; exact hC.2.2 x y
  · unfold Hn
    refine key (fun m => Real.negMulLog (mu P e m)) (fun m hm => ?_)
    have : mu P e m = 0 := Finset.sum_eq_zero fun x _ => by rw [hz x m hm, mul_zero]
    rw [this, Real.negMulLog_zero]

end

lemma exists_min {X Y : Type} [Fintype X] [Fintype Y] (W : X → Y → ℝ) (P : X → ℝ) (k : ℕ)
    (h : ∃ e d, IsC W k e d) :
    ∃ e d, IsC W k e d ∧ ∀ e' d', IsC W k e' d' → Hn (mu P e) ≤ Hn (mu P e') := by
  set S : Set ((X → Fin k → ℝ) × (Fin k → Y → ℝ)) := {c | IsC W k c.1 c.2} with hS
  have hle : ∀ {Z : Type} [Fintype Z] {v : Z → ℝ}, IsLaw v → ∀ z, v z ≤ 1 := by
    intro Z _ v hv z; rw [← hv.2]; exact Finset.single_le_sum (fun z _ => hv.1 z) (Finset.mem_univ z)
  have hcl : IsClosed S := by
    have : S = (⋂ x, ({c | ∀ m, 0 ≤ c.1 x m} ∩ {c | ∑ m, c.1 x m = 1})) ∩
        ((⋂ m, ({c | ∀ y, 0 ≤ c.2 m y} ∩ {c | ∑ y, c.2 m y = 1})) ∩
          ⋂ x, ⋂ y, {c | ∑ m, c.1 x m * c.2 m y = W x y}) := by
      ext c; simp [hS, IsC, IsLaw]
    rw [this]
    refine (isClosed_iInter fun x => IsClosed.inter ?_ ?_).inter
      ((isClosed_iInter fun m => IsClosed.inter ?_ ?_).inter
        (isClosed_iInter fun x => isClosed_iInter fun y => ?_))
    · simp only [Set.setOf_forall]
      exact isClosed_iInter fun m => isClosed_le continuous_const (by fun_prop)
    · exact isClosed_eq (by fun_prop) continuous_const
    · simp only [Set.setOf_forall]
      exact isClosed_iInter fun m => isClosed_le continuous_const (by fun_prop)
    · exact isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_eq (by fun_prop) continuous_const
  have hcomp : IsCompact S := by
    refine IsCompact.of_isClosed_subset (isCompact_Icc
      (a := ((0 : X → Fin k → ℝ), (0 : Fin k → Y → ℝ))) (b := (1, 1))) hcl ?_
    intro c hc
    exact ⟨⟨fun x m => (hc.1 x).1 m, fun m y => (hc.2.1 m).1 y⟩,
      ⟨fun x m => hle (hc.1 x) m, fun m y => hle (hc.2.1 m) y⟩⟩
  obtain ⟨e0, d0, h0⟩ := h
  have hcont : Continuous fun c : (X → Fin k → ℝ) × (Fin k → Y → ℝ) => Hn (mu P c.1) := by
    unfold Hn mu
    refine continuous_finset_sum _ fun m _ => Real.continuous_negMulLog.comp ?_
    fun_prop
  obtain ⟨c, hc, hmin⟩ := hcomp.exists_isMinOn ⟨(e0, d0), h0⟩ hcont.continuousOn
  exact ⟨c.1, c.2, hc, fun e' d' h' => hmin (show (e', d') ∈ S from h')⟩

/-- existence of optimal codes, positive source -/
lemma best_pos {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] (hD : 2 ≤ Fintype.card Y)
    {W : X → Y → ℝ} (hW : ∀ x, IsLaw (W x)) {P : X → ℝ} (hP : ∀ x, 0 < P x) :
    ∃ k e d, k ≤ Fintype.card X * (Fintype.card Y - 1) + 1 ∧ IsC W k e d ∧
      ∀ k' e' d', IsC W k' e' d' → Hn (mu P e) ≤ Hn (mu P e') := by
  set N := Fintype.card X * (Fintype.card Y - 1) + 1 with hN
  have hred : ∀ k' e' d', IsC W k' e' d' → ∃ j ≤ N, ∃ e d, IsC W j e d ∧
      Hn (mu P e) ≤ Hn (mu P e') := by
    intro k' e' d' h'
    obtain ⟨e1, d1, h1, h2⟩ := exists_min W P k' ⟨e', d', h'⟩
    obtain ⟨e2, d2, h3, h4⟩ := restrict_used hP h1
    exact ⟨_, count_used hP h1 h2 hD, e2, d2, h3, h4.le.trans (h2 e' d' h')⟩
  have hex : ∃ e d, IsC W (Fintype.card X) e d := by
    let φ := Fintype.equivFin X
    refine ⟨fun x j => if φ.symm j = x then 1 else 0, fun j => W (φ.symm j),
      fun x => ⟨fun j => by dsimp only; split_ifs <;> norm_num, ?_⟩, fun j => hW _, fun x y => ?_⟩
    · rw [Equiv.sum_comp φ.symm (fun u => if u = x then (1:ℝ) else 0)]; simp
    · rw [Equiv.sum_comp φ.symm (fun u => (if u = x then (1:ℝ) else 0) * W u y)]; simp
  set T := (Finset.range (N + 1)).filter fun j => ∃ e d, IsC W j e d with hT
  have hTne : T.Nonempty := by
    obtain ⟨e, d, h⟩ := hex
    obtain ⟨j, hj, e1, d1, h1, _⟩ := hred _ e d h
    exact ⟨j, by simp only [hT, Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, e1, d1, h1⟩⟩
  have hm : ∀ j, ∃ r : ℝ, (∃ e d, IsC W j e d) → (∃ e d, IsC W j e d ∧ Hn (mu P e) = r) ∧
      ∀ e' d', IsC W j e' d' → r ≤ Hn (mu P e') := by
    intro j
    by_cases h : ∃ e d, IsC W j e d
    · obtain ⟨e, d, h1, h2⟩ := exists_min W P j h
      exact ⟨Hn (mu P e), fun _ => ⟨⟨e, d, h1, rfl⟩, h2⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose r hr using hm
  obtain ⟨j0, hj0, hjmin⟩ := T.exists_min_image r hTne
  simp only [hT, Finset.mem_filter, Finset.mem_range] at hj0 hjmin
  obtain ⟨⟨e, d, h1, h2⟩, _⟩ := hr j0 hj0.2
  refine ⟨j0, e, d, by omega, h1, fun k' e' d' h' => ?_⟩
  obtain ⟨j, hj, e1, d1, h3, h4⟩ := hred _ e' d' h'
  rw [h2]
  exact (hjmin j ⟨by omega, e1, d1, h3⟩).trans (((hr j ⟨e1, d1, h3⟩).2 e1 d1 h3).trans h4)

/-- existence of optimal codes, arbitrary source -/
lemma best {X Y : Type} [Fintype X] [Fintype Y] (hD : 2 ≤ Fintype.card Y)
    {W : X → Y → ℝ} (hW : ∀ x, IsLaw (W x)) {P : X → ℝ} (hP : IsLaw P) :
    ∃ k e d, k ≤ Fintype.card X * (Fintype.card Y - 1) + 1 ∧ IsC W k e d ∧
      ∀ k' e' d', IsC W k' e' d' → Hn (mu P e) ≤ Hn (mu P e') := by
  haveI : Nonempty {x // 0 < P x} := by
    by_contra h
    have : ∑ x, P x ≤ 0 := Finset.sum_nonpos fun x _ => by
      by_contra hx; push Not at hx; exact h ⟨⟨x, hx⟩⟩
    rw [hP.2] at this; linarith
  obtain ⟨V, e, d, hV, hC, hmin⟩ := best_pos (X := {x // 0 < P x}) hD (W := fun x => W x.1)
    (fun x => hW x.1) (P := fun x => P x.1) (fun x => x.2)
  have hsub : ∀ f : X → ℝ, ∑ x, P x * f x = ∑ x : {x // 0 < P x}, P x.1 * f x.1 := by
    intro f
    rw [← Finset.sum_subtype (Finset.univ.filter fun x => 0 < P x) (by simp) (fun x => P x * f x)]
    refine (Finset.sum_filter_of_ne fun x _ hx => ?_).symm
    exact (hP.1 x).lt_of_ne' fun h => hx (by rw [h, zero_mul])
  let M := Fin V ⊕ {x // ¬ 0 < P x}
  let eM : X → M → ℝ := fun x m => if h : 0 < P x then Sum.elim (e ⟨x, h⟩) (fun _ => 0) m
    else if m = Sum.inr ⟨x, h⟩ then 1 else 0
  let dM : M → Y → ℝ := Sum.elim d (fun x => W x.1)
  have hcard : Fintype.card M ≤ Fintype.card X * (Fintype.card Y - 1) + 1 := by
    have h1 : Fintype.card M = V + Fintype.card {x // ¬ 0 < P x} := by
      simp only [M, Fintype.card_sum, Fintype.card_fin]
    have h2 : Fintype.card {x // 0 < P x} + Fintype.card {x // ¬ 0 < P x} = Fintype.card X :=
      by rw [← Fintype.card_sum]; exact Fintype.card_congr (Equiv.sumCompl _)
    rw [h1, ← h2, add_mul]
    have h3 : Fintype.card {x // ¬ 0 < P x} * 1 ≤
      Fintype.card {x // ¬ 0 < P x} * (Fintype.card Y - 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hlawM : ∀ x, IsLaw (eM x) := by
    intro x
    by_cases h : 0 < P x
    · constructor
      · intro m; simp only [eM, h, dif_pos]
        rcases m with m | m
        · exact (hC.1 ⟨x, h⟩).1 m
        · exact le_rfl
      · simp only [eM, h, dif_pos, M, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
        simp [(hC.1 ⟨x, h⟩).2]
    · constructor
      · intro m; simp only [eM, h, dif_neg, not_false_iff]; split_ifs <;> norm_num
      · simp only [eM, h, dif_neg, not_false_iff]
        rw [Finset.sum_eq_single (Sum.inr ⟨x, h⟩)]
        · rw [if_pos rfl]
        · intro b _ hb; rw [if_neg hb]
        · intro h'; exact absurd (Finset.mem_univ _) h'
  have hdM : ∀ m, IsLaw (dM m) := by
    rintro (m | m)
    · exact hC.2.1 m
    · exact hW _
  have hWM : ∀ x y, ∑ m, eM x m * dM m y = W x y := by
    intro x y
    by_cases h : 0 < P x
    · simp only [eM, dM, h, dif_pos, M, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul,
        Finset.sum_const_zero, add_zero]
      exact hC.2.2 ⟨x, h⟩ y
    · simp only [eM, h, dif_neg, not_false_iff]
      rw [Finset.sum_eq_single (Sum.inr ⟨x, h⟩)]
      · rw [if_pos rfl, one_mul]; rfl
      · intro b _ hb; rw [if_neg hb, zero_mul]
      · intro h'; exact absurd (Finset.mem_univ _) h'
  have hmuM : ∑ m, Real.negMulLog (mu P eM m) = Hn (mu (fun x : {x // 0 < P x} => P x.1) e) := by
    have a1 : ∀ m : Fin V, mu P eM (Sum.inl m) = mu (fun x : {x // 0 < P x} => P x.1) e m := by
      intro m; unfold mu
      rw [hsub (fun x => eM x (Sum.inl m))]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [eM, x.2, dif_pos, Sum.elim_inl]
    have a2 : ∀ m : {x // ¬ 0 < P x}, mu P eM (Sum.inr m) = 0 := by
      intro m; unfold mu
      rw [hsub (fun x => eM x (Sum.inr m))]
      refine Finset.sum_eq_zero fun x _ => ?_
      simp only [eM, x.2, dif_pos, Sum.elim_inr, mul_zero]
    unfold Hn
    simp only [M, Fintype.sum_sum_type, a1, a2, Real.negMulLog_zero, Finset.sum_const_zero, add_zero]
  let ψ := Fintype.equivFin M
  refine ⟨Fintype.card M, fun x j => eM x (ψ.symm j), fun j => dM (ψ.symm j), hcard,
    ⟨fun x => ⟨fun j => (hlawM x).1 _, ?_⟩, fun j => hdM _, fun x y => ?_⟩, fun k' e' d' h' => ?_⟩
  · rw [Equiv.sum_comp ψ.symm (eM x)]; exact (hlawM x).2
  · rw [Equiv.sum_comp ψ.symm (fun m => eM x m * dM m y)]; exact hWM x y
  · have b1 : Hn (mu P (fun x j => eM x (ψ.symm j))) =
        Hn (mu (fun x : {x // 0 < P x} => P x.1) e) := by
      rw [← hmuM]; exact Equiv.sum_comp ψ.symm (fun m => Real.negMulLog (mu P eM m))
    have b2 : mu P e' = mu (fun x : {x // 0 < P x} => P x.1) (fun x => e' x.1) := by
      funext m; exact hsub (fun x => e' x m)
    rw [b1, b2]
    exact hmin k' _ d' ⟨fun x => h'.1 x.1, h'.2.1, fun x y => h'.2.2 x.1 y⟩

lemma of_isC {A B : Type} [Fintype A] [Fintype B] {n : ℕ} {p : A → ℝ} {w : A → B → ℝ} (hp : IsLaw p)
    {k : ℕ} {e : SourceWord A n → Fin k → ℝ} {d : Fin k → SourceWord B n → ℝ}
    (hC : IsC (wordChannel w) k e d)
    (hmin : ∀ k' e' d', IsC (wordChannel (n := n) w) k' e' d' →
      Hn (mu (wordMass p) e) ≤ Hn (mu (wordMass p) e')) :
    ∃ c : DistributionCompressionCode A B n, c.Exact w ∧
      shannon (c.messageLaw p) = exactEntropy p w n ∧ c.size = k := by
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h
      obtain ⟨x, _, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (show ∑ x : SourceWord A n, wordMass p x ≠ 0 by rw [wordMass_sum hp]; exact one_ne_zero)
      have := (hC.1 x).2; simp at this
    · exact h
  have hl := log2_pos
  let c : DistributionCompressionCode A B n :=
    { size := k, size_pos := hk, enc := e, enc_law := hC.1, dec := d, dec_law := hC.2.1 }
  have hex : c.Exact w := fun x y => hC.2.2 x y
  refine ⟨c, hex, ?_, rfl⟩
  symm
  refine IsLeast.csInf_eq ⟨⟨c, hex, rfl⟩, ?_⟩
  rintro r ⟨c', hc', rfl⟩
  have := hmin c'.size c'.enc c'.dec ⟨c'.enc_law, c'.dec_law, fun x y => hc' x y⟩
  rw [← shannon_Hn, ← shannon_Hn] at this
  exact le_of_mul_le_mul_right this hl

lemma th16 {A B : Type} [Fintype A] [Fintype B] [Nonempty A]
    (hb : 2 ≤ Fintype.card B)
    (p : A → ℝ) (w : A → B → ℝ) (hp : IsLaw p) (hw : IsStochastic w) :
    ∃ c : DistributionCompressionCode A B 1, c.Exact w ∧
      shannon (c.messageLaw p) = exactEntropy p w 1 ∧
      c.size ≤ Fintype.card A * Fintype.card B - Fintype.card A + 1 := by
  have hcA : Fintype.card (SourceWord A 1) = Fintype.card A := by simp [SourceWord]
  have hcB : Fintype.card (SourceWord B 1) = Fintype.card B := by simp [SourceWord]
  obtain ⟨k, e, d, hk, hC, hmin⟩ := best (X := SourceWord A 1) (Y := SourceWord B 1)
    (by rw [hcB]; exact hb) (W := wordChannel w) (wordChannel_law hw) (P := wordMass p)
    ⟨wordMass_nonneg hp, wordMass_sum hp⟩
  obtain ⟨c, h1, h2, h3⟩ := of_isC hp hC hmin
  refine ⟨c, h1, h2, ?_⟩
  rw [h3, ← Nat.mul_sub_one]
  rwa [hcA, hcB] at hk

lemma Hn_nonneg {M : Type} [Fintype M] {v : M → ℝ} (hv : IsLaw v) : 0 ≤ Hn v :=
  Finset.sum_nonneg fun m _ => Real.negMulLog_nonneg (hv.1 m) (by
    rw [← hv.2]; exact Finset.single_le_sum (fun j _ => hv.1 j) (Finset.mem_univ m))

lemma th15_one {A B : Type} [Fintype A] [Fintype B] [Nonempty A]
    (p : A → ℝ) (w : A → B → ℝ) (hp : IsLaw p) (hw : IsStochastic w)
    (h : ∃ d : SourceWord B 1 → ℝ, IsLaw d ∧ ∀ x, wordChannel (n := 1) w x = d) :
    ∃ c : DistributionCompressionCode A B 1, c.Exact w ∧
      shannon (c.messageLaw p) = exactEntropy p w 1 ∧ c.size = 1 := by
  obtain ⟨d, hd, hd2⟩ := h
  refine of_isC hp (k := 1) (e := fun _ _ => 1) (d := fun _ => d)
    ⟨fun x => ⟨fun _ => zero_le_one, by simp⟩, fun _ => hd, fun x y => by simp [hd2 x]⟩ ?_
  intro k' e' d' h'
  have h1 : Hn (mu (wordMass p) (fun (_ : SourceWord A 1) (_ : Fin 1) => (1:ℝ))) = 0 := by
    unfold Hn mu; simp [wordMass_sum hp]
  rw [h1]
  refine Hn_nonneg ⟨fun m => Finset.sum_nonneg fun x _ =>
    mul_nonneg (wordMass_nonneg hp x) ((h'.1 x).1 m), ?_⟩
  unfold mu
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, (h'.1 _).2, mul_one]
  exact wordMass_sum hp

lemma th15 {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (p : A → ℝ) (w : A → B → ℝ) (hp : IsLaw p) (hw : IsStochastic w) :
    ∃ c : DistributionCompressionCode A B 1, c.Exact w ∧
      shannon (c.messageLaw p) = exactEntropy p w 1 ∧
      c.size ≤ max 1 (Fintype.card A * Fintype.card B - 1) := by
  have hA : 0 < Fintype.card A := Fintype.card_pos
  have hB : 0 < Fintype.card B := Fintype.card_pos
  rcases Nat.lt_or_ge (Fintype.card B) 2 with hb | hb
  · haveI : Subsingleton B := Fintype.card_le_one_iff_subsingleton.1 (by omega)
    haveI : Unique (SourceWord B 1) := ⟨⟨fun _ => Classical.arbitrary B⟩, fun _ => Subsingleton.elim _ _⟩
    obtain ⟨c, h1, h2, h3⟩ := th15_one p w hp hw ⟨fun _ => 1, ⟨fun _ => zero_le_one, by simp⟩,
      fun x => by
        funext y
        have := wordChannel_sum hw x
        rw [Fintype.sum_unique] at this
        rw [Subsingleton.elim y default]; exact this⟩
    exact ⟨c, h1, h2, by rw [h3]; exact le_max_left _ _⟩
  rcases Nat.lt_or_ge (Fintype.card A) 2 with ha | ha
  · haveI : Subsingleton A := Fintype.card_le_one_iff_subsingleton.1 (by omega)
    obtain ⟨c, h1, h2, h3⟩ := th15_one p w hp hw
      ⟨wordChannel w (fun _ => Classical.arbitrary A), wordChannel_law hw _,
        fun x => by rw [Subsingleton.elim x]⟩
    exact ⟨c, h1, h2, by rw [h3]; exact le_max_left _ _⟩
  obtain ⟨c, h1, h2, h3⟩ := th16 hb p w hp hw
  refine ⟨c, h1, h2, h3.trans ((le_max_right _ _).trans' ?_)⟩
  have : Fintype.card A ≤ Fintype.card A * Fintype.card B := Nat.le_mul_of_pos_right _ hB
  omega

/-! ### weak converse with uniform error function -/

lemma eta_diff {u v c : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hc : 0 < c) :
    Real.negMulLog u - Real.negMulLog v ≤
      max (u - v) 0 * (-Real.log c) + c - max (u - v) 0 + max (v - u) 0 := by
  unfold Real.negMulLog
  rcases le_total v u with h | h
  · rw [max_eq_left (sub_nonneg.2 h), max_eq_right (sub_nonpos.2 h)]
    rcases h.eq_or_lt with h0 | h0
    · subst h0; simp; exact hc.le
    set r := u - v with hr
    have hr0 : 0 < r := sub_pos.2 h0
    have hu : u = v + r := by rw [hr]; ring
    have hup : 0 < u := lt_of_le_of_lt hv0 h0
    have h1 : v * Real.log v ≤ v * Real.log u := by
      rcases hv0.eq_or_lt with h2 | h2
      · rw [← h2]; simp
      · exact mul_le_mul_of_nonneg_left (Real.log_le_log h2 h) hv0
    have h2 : r * Real.log r ≤ r * Real.log u :=
      mul_le_mul_of_nonneg_left (Real.log_le_log hr0 (by rw [hr]; linarith)) hr0.le
    have h3 := Real.log_le_sub_one_of_pos (div_pos hc hr0)
    rw [Real.log_div hc.ne' hr0.ne'] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 hr0.le
    have h5 : r * (c / r - 1) = c - r := by field_simp
    have h6 : u * Real.log u = v * Real.log u + r * Real.log u := by
      nth_rewrite 1 [hu]; ring
    rw [h5] at h4
    linarith
  · rw [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)]
    have h1 : v * Real.log v ≤ u * Real.log v :=
      mul_le_mul_of_nonpos_right h (Real.log_nonpos hv0 hv1)
    have h2 : u * (Real.log v - Real.log u) ≤ v - u := by
      rcases hu0.eq_or_lt with h3 | h3
      · rw [← h3]; simpa using hv0
      · have hvp : 0 < v := lt_of_lt_of_le h3 h
        have h4 := Real.log_le_sub_one_of_pos (div_pos hvp h3)
        rw [Real.log_div hvp.ne' h3.ne'] at h4
        have h5 := mul_le_mul_of_nonneg_left h4 h3.le
        have h6 : u * (v / u - 1) = v - u := by field_simp
        linarith
    linarith

lemma law_le_one {Y : Type} [Fintype Y] {u : Y → ℝ} (hu : IsLaw u) (y : Y) : u y ≤ 1 := by
  rw [← hu.2]; exact Finset.single_le_sum (fun j _ => hu.1 j) (Finset.mem_univ y)

lemma fannes {Y : Type} [Fintype Y] [Nonempty Y] {u v : Y → ℝ} (hu : IsLaw u) (hv : IsLaw v)
    {a : ℝ} (ha : 0 < a) :
    Hn u - Hn v ≤ tv u v * (Real.log (Fintype.card Y) - Real.log a) + a := by
  have hd : (0:ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have h := fun y => eta_diff (hu.1 y) (law_le_one hu y) (hv.1 y) (law_le_one hv y) (div_pos ha hd)
  have h1 := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => h y
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.sum_mul, ← tv_eq_max (hu.2.trans hv.2.symm),
    ← tv_eq_max (hv.2.trans hu.2.symm)] at h1
  have h2 : tv v u = tv u v := by unfold tv; simp_rw [abs_sub_comm]
  rw [h2, Real.log_div ha.ne' hd.ne'] at h1
  have h3 : ∑ _y : Y, a / (Fintype.card Y : ℝ) = a := by simp; field_simp
  rw [h3] at h1
  unfold Hn; linarith

lemma mean_words {B : Type} [Fintype B] {n : ℕ} {q : Fin n → B → ℝ} (hq : ∀ i, IsLaw (q i))
    (j : Fin n) (g : B → ℝ) :
    ∑ y : Fin n → B, (∏ i, q i (y i)) * g (y j) = ∑ b, q j b * g b := by
  have : ∀ y : Fin n → B, (∏ i, q i (y i)) * g (y j) =
      ∏ i, (q i (y i) * if i = j then g (y i) else 1) := by
    intro y; rw [Finset.prod_mul_distrib]; simp
  simp_rw [this]
  rw [sum_words (fun i b => q i b * if i = j then g b else 1),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Finset.prod_eq_one]
  · simp
  · intro i hi; simp [Finset.ne_of_mem_erase hi, (hq _).2]

lemma Hn_prod {B : Type} [Fintype B] {n : ℕ} {q : Fin n → B → ℝ} (hq : ∀ i, IsLaw (q i)) :
    Hn (fun y : Fin n → B => ∏ i, q i (y i)) = ∑ i, Hn (q i) := by
  have h1 : ∀ y : Fin n → B, Real.negMulLog (∏ i, q i (y i)) =
      ∑ j, (∏ i, q i (y i)) * -Real.log (q j (y j)) := by
    intro y
    rw [← Finset.mul_sum, Finset.sum_neg_distrib]
    by_cases h : ∏ i, q i (y i) = 0
    · rw [h]; simp
    · rw [Real.negMulLog, Real.log_prod (fun i hi hz => h (Finset.prod_eq_zero hi hz))]; ring
  unfold Hn
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mean_words hq j (fun b => -Real.log (q j b))]
  exact Finset.sum_congr rfl fun b _ => by unfold Real.negMulLog; ring

lemma gibbs {Y : Type} [Fintype Y] {v τ : Y → ℝ} (hv : IsLaw v) (hτ : IsLaw τ)
    (hz : ∀ y, 0 < v y → 0 < τ y) : ∑ y, v y * Real.log (τ y) ≤ ∑ y, v y * Real.log (v y) := by
  have : ∀ y, v y * Real.log (τ y) - v y * Real.log (v y) ≤ τ y - v y := by
    intro y
    rcases (hv.1 y).eq_or_lt with h | h
    · rw [← h]; simpa using hτ.1 y
    · have h4 := Real.log_le_sub_one_of_pos (div_pos (hz y h) h)
      rw [Real.log_div (hz y h).ne' h.ne'] at h4
      have h5 := mul_le_mul_of_nonneg_left h4 h.le
      have h6 : v y * (τ y / v y - 1) = τ y - v y := by field_simp
      linarith
  have h1 := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => this y
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hv.2, hτ.2] at h1
  linarith

/-- the information through a shared code is at most the log size -/
lemma info_le {A B : Type} [Fintype A] [Fintype B] {p : A → ℝ} (hp : IsLaw p) {n : ℕ}
    (c : SharedCode A B n) :
    Hn (fun y => ∑ x, wordMass p x * c.output x y) - ∑ x, wordMass p x * Hn (c.output x) ≤
      Real.log c.size := by
  have hM : (0:ℝ) < c.size := by exact_mod_cast c.size_pos
  have hV := output_law c
  set τ : SourceWord B n → ℝ := fun y => ∑ s, c.seed s * ((∑ m, c.dec s m y) / c.size) with hτ
  have hdom : ∀ x y, c.output x y ≤ c.size * τ y := by
    intro x y
    simp only [hτ, SharedCode.output, Finset.mul_sum (s := Finset.univ (α := Fin c.seeds))]
    refine Finset.sum_le_sum fun s _ => ?_
    have h1 : ∑ m, c.enc s x m * c.dec s m y ≤ ∑ m, c.dec s m y := Finset.sum_le_sum fun m _ =>
      mul_le_of_le_one_left ((c.dec_law s m).1 y) (law_le_one (c.enc_law s x) m)
    calc _ ≤ c.seed s * ∑ m, c.dec s m y := mul_le_mul_of_nonneg_left h1 (c.seed_law.1 s)
      _ = _ := by field_simp
  have hτl : IsLaw τ := by
    constructor
    · intro y; exact Finset.sum_nonneg fun s _ => mul_nonneg (c.seed_law.1 s)
        (div_nonneg (Finset.sum_nonneg fun m _ => (c.dec_law s m).1 y) hM.le)
    · simp only [hτ]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, ← Finset.sum_div]
      have : ∀ s, ∑ y, ∑ m, c.dec s m y = c.size := by
        intro s; rw [Finset.sum_comm]; simp [(c.dec_law s _).2]
      simp_rw [this, div_self hM.ne', mul_one]; exact c.seed_law.2
  set V : SourceWord B n → ℝ := fun y => ∑ x, wordMass p x * c.output x y with hVd
  have hVl : IsLaw V := by
    constructor
    · intro y; exact Finset.sum_nonneg fun x _ => mul_nonneg (wordMass_nonneg hp x) ((hV x).1 y)
    · simp only [hVd]; rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, (hV _).2, mul_one]; exact wordMass_sum hp
  have hVdom : ∀ y, V y ≤ c.size * τ y := by
    intro y
    calc V y ≤ ∑ x, wordMass p x * (c.size * τ y) := Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (hdom x y) (wordMass_nonneg hp x)
      _ = _ := by rw [← Finset.sum_mul, wordMass_sum hp, one_mul]
  have h1 : ∀ x, -Hn (c.output x) ≤ Real.log c.size + ∑ y, c.output x y * Real.log (τ y) := by
    intro x
    have : Real.log c.size = ∑ y, c.output x y * Real.log c.size := by
      rw [← Finset.sum_mul, (hV x).2, one_mul]
    unfold Hn
    rw [this, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ => ?_
    unfold Real.negMulLog
    rcases ((hV x).1 y).eq_or_lt with h | h
    · rw [← h]; simp
    · have h2 : 0 < τ y := by
        have := hdom x y
        by_contra hc; push Not at hc
        have := mul_nonpos_of_nonneg_of_nonpos hM.le hc; linarith
      rw [← mul_add, ← Real.log_mul hM.ne' h2.ne']
      have := mul_le_mul_of_nonneg_left (Real.log_le_log h (hdom x y)) h.le
      linarith
  have h2 : -∑ x, wordMass p x * Hn (c.output x) ≤
      Real.log c.size + ∑ y, V y * Real.log (τ y) := by
    calc _ = ∑ x, wordMass p x * -Hn (c.output x) := by simp [Finset.sum_neg_distrib]
      _ ≤ ∑ x, wordMass p x * (Real.log c.size + ∑ y, c.output x y * Real.log (τ y)) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h1 x) (wordMass_nonneg hp x)
      _ = _ := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          rw [← Finset.sum_mul, wordMass_sum hp, one_mul]
          congr 1
          simp only [hVd, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
  have h3 := gibbs hVl hτl (fun y hy => by
    by_contra hc; push Not at hc
    have := mul_nonpos_of_nonneg_of_nonpos hM.le hc
    have := hVdom y; linarith)
  have h4 : Hn V = -∑ y, V y * Real.log (V y) := by
    unfold Hn Real.negMulLog; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [h4]; linarith

lemma info_block {A B : Type} [Fintype A] [Fintype B] {p : A → ℝ} {w : A → B → ℝ}
    (hp : IsLaw p) (hw : IsStochastic w) (n : ℕ) :
    Hn (wordMass (n := n) (sourceOutputMarginal p w)) -
      ∑ x : SourceWord A n, wordMass p x * Hn (wordChannel w x) =
      n * (sourceInformationBits p w * Real.log 2) := by
  have h1 : Hn (wordMass (n := n) (sourceOutputMarginal p w)) =
      n * Hn (sourceOutputMarginal p w) := by
    have := Hn_prod (n := n) (q := fun _ => sourceOutputMarginal p w) (fun _ => marginal_law hp hw)
    change Hn (fun y : SourceWord B n => ∏ i, sourceOutputMarginal p w (y i)) = _
    simpa using this
  have h2 : ∀ x : SourceWord A n, Hn (wordChannel w x) = ∑ i, Hn (w (x i)) := fun x =>
    Hn_prod (q := fun i => w (x i)) (fun i => hw (x i))
  have h3 : ∑ x : SourceWord A n, wordMass p x * ∑ i, Hn (w (x i)) = n * ∑ a, p a * Hn (w a) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have := fun j => mean_words (n := n) (q := fun _ => p) (fun _ => hp) j (fun a => Hn (w a))
    unfold wordMass
    simp_rw [this]; simp [Finset.mul_sum]
  simp_rw [h2]
  rw [h1, h3]
  unfold sourceInformationBits sourceConditionalEntropyBits
  rw [sub_mul, shannon_Hn, Finset.sum_mul]
  simp_rw [mul_assoc, shannon_Hn]
  ring

lemma tv_mix {X Y : Type} [Fintype X] [Fintype Y] {P : X → ℝ} (hP : ∀ x, 0 ≤ P x)
    (u v : X → Y → ℝ) : tv (fun y => ∑ x, P x * u x y) (fun y => ∑ x, P x * v x y) ≤
      ∑ x, P x * tv (u x) (v x) := by
  unfold tv
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (hP x)]

lemma lower_bd {A B : Type} [Fintype A] [Fintype B] [Nonempty B] {p : A → ℝ} {w : A → B → ℝ}
    (hp : IsLaw p) (hw : IsStochastic w) {error : ℝ} (he : 0 < error) (he1 : error < 1) {n : ℕ}
    (hn : 0 < n) (c : SharedCode A B n) (hc : sourceAverageBlockError p w c.output ≤ error) :
    n * (sourceInformationBits p w * Real.log 2) ≤ Real.log c.size +
      n * (2 * (error * Real.log (Fintype.card B) + Real.negMulLog error + error)) := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hB : (0:ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  have hcard : Real.log (Fintype.card (SourceWord B n)) = n * Real.log (Fintype.card B) := by
    rw [Fintype.card_fun, Fintype.card_fin]; push_cast; rw [Real.log_pow]
  have hlb : 0 ≤ Real.log (Fintype.card B) := Real.log_natCast_nonneg _
  have hle : Real.log error ≤ 0 := Real.log_nonpos he.le he1.le
  set D := n * Real.log (Fintype.card B) - Real.log error with hD
  have hD0 : 0 ≤ D := by have : 0 ≤ n * Real.log (Fintype.card B) := by positivity
                         linarith
  have hV := output_law c
  have h1 := info_le hp c
  have h2 := info_block hp hw n
  have hVl : IsLaw (fun y => ∑ x, wordMass p x * c.output x y) := by
    constructor
    · intro y; exact Finset.sum_nonneg fun x _ => mul_nonneg (wordMass_nonneg hp x) ((hV x).1 y)
    · rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, (hV _).2, mul_one]; exact wordMass_sum hp
  have hQl := marginal_law hp hw
  have h3 := fannes (u := wordMass (n := n) (sourceOutputMarginal p w))
    ⟨wordMass_nonneg hQl, wordMass_sum hQl⟩ hVl he
  have h4 : tv (wordMass (n := n) (sourceOutputMarginal p w))
      (fun y => ∑ x, wordMass p x * c.output x y) ≤ error := by
    have : wordMass (n := n) (sourceOutputMarginal p w) =
      fun y => ∑ x, wordMass p x * wordChannel w x y := funext fun y => (marginal_word p w y).symm
    rw [this]
    exact (tv_mix (wordMass_nonneg hp) _ _).trans hc
  rw [hcard, ← hD] at h3
  have h5 := mul_le_mul_of_nonneg_right h4 hD0
  have h6 : ∀ x, Hn (c.output x) - Hn (wordChannel w x) ≤
      tv (wordChannel w x) (c.output x) * D + error := by
    intro x
    have := fannes (hV x) (wordChannel_law hw x) he
    have h2 : tv (c.output x) (wordChannel w x) = tv (wordChannel w x) (c.output x) := by
      unfold tv; simp_rw [abs_sub_comm]
    rwa [hcard, ← hD, h2] at this
  have h7 : ∑ x : SourceWord A n, wordMass p x * Hn (c.output x) -
      ∑ x : SourceWord A n, wordMass p x * Hn (wordChannel w x) ≤
      error * D + error := by
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ x, (wordMass p x * tv (wordChannel w x) (c.output x) * D + wordMass p x * error) := by
          refine Finset.sum_le_sum fun x _ => ?_
          have := mul_le_mul_of_nonneg_left (h6 x) (wordMass_nonneg hp x)
          linarith
      _ = sourceAverageBlockError p w c.output * D + error := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, wordMass_sum hp, one_mul]
          rfl
      _ ≤ _ := by have := mul_le_mul_of_nonneg_right hc hD0; linarith
  have h8 : 2 * (error * D + error) ≤
      n * (2 * (error * Real.log (Fintype.card B) + Real.negMulLog error + error)) := by
    have h9 : 0 ≤ Real.negMulLog error + error := by
      have := Real.negMulLog_nonneg he.le he1.le; linarith
    have h10 : Real.negMulLog error = -(error * Real.log error) := by unfold Real.negMulLog; ring
    have h11 : error * D = n * (error * Real.log (Fintype.card B)) + Real.negMulLog error := by
      rw [hD, h10]; ring
    rw [h11]; nlinarith
  linarith

lemma th_lb {A B : Type} [Fintype A] [Fintype B] [Nonempty B] :
    ∃ f : ℝ → ℝ, Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      ∀ (p : A → ℝ) (w : A → B → ℝ), IsLaw p → IsStochastic w →
        ∀ error : ℝ, 0 < error → error < 1 → ∀ n : ℕ, 0 < n →
          ∀ c : SharedCode A B n, sourceAverageBlockError p w c.output ≤ error →
            n * (sourceInformationBits p w - f error) ≤ Real.logb 2 (c.size : ℝ) := by
  refine ⟨fun e => 2 * (e * Real.log (Fintype.card B) + Real.negMulLog e + e) / Real.log 2, ?_, ?_⟩
  · have hcont : Continuous fun e : ℝ =>
        2 * (e * Real.log (Fintype.card B) + Real.negMulLog e + e) / Real.log 2 := by
      have := Real.continuous_negMulLog
      fun_prop
    have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  · intro p w hp hw error he he1 n hn c hc
    have h := lower_bd hp hw he he1 hn c hc
    have hl := log2_pos
    rw [logb_eq, le_div_iff₀ hl]
    have : n * (sourceInformationBits p w - 2 * (error * Real.log (Fintype.card B) +
        Real.negMulLog error + error) / Real.log 2) * Real.log 2 =
      n * (sourceInformationBits p w * Real.log 2) - n * (2 * (error * Real.log (Fintype.card B) +
        Real.negMulLog error + error)) := by field_simp
    rw [this]; linarith

end P38

open QAlgorithms.Papers.Independent.Support50.P38
open scoped BigOperators Matrix ComplexConjugate
open Filter
open QAlgorithms.Papers.Independent.Information100.P56 (IsLaw)
open QAlgorithms.Papers.Independent.Frontier30.P12 (IsStochastic)
open QAlgorithms.Papers.Independent.Information100.P27 (shannon labelInformation)
attribute [local instance] Classical.propDecidable

theorem solution {A B : Type} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] :
    ∃ f : ℝ → ℝ, Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      ∀ (p : A → ℝ) (w : A → B → ℝ), IsLaw p → IsStochastic w →
        ∀ error : ℝ, 0 < error → error < 1 → ∀ n : ℕ, 0 < n →
          ∀ c : SharedCode A B n, sourceAverageBlockError p w c.output ≤ error →
            n * (sourceInformationBits p w - f error) ≤ Real.logb 2 (c.size : ℝ) := by
  exact P38.th_lb

end
