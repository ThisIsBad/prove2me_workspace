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

/-- the empirical law of a word -/
def emp {A : Type} [Fintype A] {n : ℕ} (x : SourceWord A n) (a : A) : ℝ :=
  (occurrences x a : ℝ) / n

lemma occ_total {A : Type} [Fintype A] {n : ℕ} (x : SourceWord A n) (g : A → ℝ) :
    ∑ i, g (x i) = ∑ a, (occurrences x a : ℝ) * g a := by
  unfold occurrences
  simp_rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

lemma emp_law {A : Type} [Fintype A] {n : ℕ} (hn : 0 < n) (x : SourceWord A n) : IsLaw (emp x) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  refine ⟨fun a => by unfold emp; positivity, ?_⟩
  unfold emp
  rw [← Finset.sum_div]
  have := occ_total x (fun _ => 1)
  simp only [mul_one] at this
  rw [← this]; simp [hn'.ne']

lemma emp_sum {A : Type} [Fintype A] {n : ℕ} (hn : 0 < n) (x : SourceWord A n) (g : A → ℝ) :
    ∑ i, g (x i) = n * ∑ a, emp x a * g a := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [occ_total, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold emp; field_simp

lemma emp_pos {A : Type} [Fintype A] {n : ℕ} (hn : 0 < n) (x : SourceWord A n) (i : Fin n) :
    0 < emp x (x i) := by
  have : 0 < occurrences x (x i) := Finset.card_pos.2 ⟨i, by simp⟩
  unfold emp; positivity

lemma emp_congr {A : Type} [Fintype A] {n : ℕ} {x x' : SourceWord A n}
    (h : ∀ a, occurrences x a = occurrences x' a) : emp x = emp x' := by
  funext a; unfold emp; rw [h]

lemma emp_logBd {A B : Type} [Fintype A] [Fintype B] {w : A → B → ℝ} (hw : IsStochastic w)
    {n : ℕ} (hn : 0 < n) (x : SourceWord A n) :
    LogBd (emp x) w (Real.log n + ∑ a, ∑ b, |Real.log (w a b)| + 1) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hln : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  intro a b ha hb
  have hQl := marginal_law (emp_law hn x) hw
  have hQ := marg_pos (emp_law hn x) hw ha hb
  set Q := sourceOutputMarginal (emp x) w b with hQd
  have h1 : |Real.log (w a b)| ≤ ∑ a, ∑ b, |Real.log (w a b)| := by
    have h3 := Finset.single_le_sum (f := fun b => |Real.log (w a b)|)
      (fun b _ => abs_nonneg _) (Finset.mem_univ b)
    have h4 := Finset.single_le_sum (f := fun a => ∑ b, |Real.log (w a b)|)
      (fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _) (Finset.mem_univ a)
    (try simp only at h3 h4); linarith
  have h2 : w a b / n ≤ Q := by
    have h3 : 1 / (n:ℝ) ≤ emp x a := by
      unfold emp at ha ⊢
      have h5 : 0 < occurrences x a := by
        rcases Nat.eq_zero_or_pos (occurrences x a) with h | h
        · rw [h] at ha; simp at ha
        · exact h
      have : (1:ℝ) ≤ occurrences x a := by exact_mod_cast h5
      exact div_le_div_of_nonneg_right this hn'.le
    calc w a b / n = 1 / n * w a b := by ring
      _ ≤ emp x a * w a b := mul_le_mul_of_nonneg_right h3 hb.le
      _ ≤ _ := Finset.single_le_sum (f := fun a => emp x a * w a b)
          (fun a _ => mul_nonneg ((emp_law hn x).1 a) ((hw a).1 b)) (Finset.mem_univ a)
  have h3 : Real.log (w a b) - Real.log n ≤ Real.log Q := by
    rw [← Real.log_div hb.ne' hn'.ne']; exact Real.log_le_log (by positivity) h2
  have h4 : Real.log Q ≤ 0 := Real.log_nonpos hQ.le (by
    rw [← hQl.2]; exact Finset.single_le_sum (fun b _ => hQl.1 b) (Finset.mem_univ b))
  have h5 := abs_le.1 h1
  rw [Real.log_div hb.ne' hQ.ne', abs_le, abs_le]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [h5.1, h5.2]

lemma cond_ev (β : ℝ) (hβ : 0 < β) (α c : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, 2 * Real.exp (n * α) * Real.exp (-(c * Real.exp (n * β))) ≤ 1 / 3 := by
  have h1 : Tendsto (fun x : ℝ => Real.exp (x * β) / x) atTop atTop := by
    have := (Real.tendsto_exp_div_pow_atTop 1).comp (tendsto_id.atTop_mul_const hβ)
    have h2 := this.const_mul_atTop hβ
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    simp; field_simp
  have h2 := (h1.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop ((|α| + 2) / c)
  filter_upwards [h2, eventually_ge_atTop 1] with n hn hn1
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn1
  simp only [Function.comp] at hn
  rw [div_le_div_iff₀ hc (by linarith)] at hn
  have h3 : n * α ≤ n * |α| := mul_le_mul_of_nonneg_left (le_abs_self α) (by linarith)
  have h4 : n * α - c * Real.exp (n * β) ≤ -2 := by nlinarith
  rw [mul_assoc, ← Real.exp_add]
  have h5 : Real.exp (n * α + -(c * Real.exp (n * β))) ≤ Real.exp (-2) :=
    Real.exp_le_exp.2 (by linarith)
  have q6 : Real.exp (-2) < 1 / 6 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    have h7 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have := Real.exp_one_gt_d9
    rw [h7]; norm_num; nlinarith
  linarith

lemma exists_ceil' {r : ℝ} (hr : 1 ≤ r) : ∃ N : ℕ, 0 < N ∧ r ≤ N ∧ (N:ℝ) ≤ 2 * r := by
  refine ⟨⌈r⌉₊, Nat.ceil_pos.2 (by linarith), Nat.le_ceil r, ?_⟩
  have h1 := Nat.ceil_lt_add_one (show 0 ≤ r by linarith)
  linarith

lemma log_small (C D : ℝ) {β : ℝ} (hβ : 0 < β) :
    ∀ᶠ n : ℕ in atTop, (Real.log n + C) * Real.sqrt n * D ≤ n * β := by
  have h1 : Tendsto (fun x : ℝ => (Real.log x + C) * D / x) atTop (nhds 0) := by
    have h2 : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have h3 : Tendsto (fun x : ℝ => C / x) atTop (nhds 0) := tendsto_const_nhds.div_atTop tendsto_id
    have := (h2.add h3).mul_const D
    simp only [add_zero, zero_mul] at this
    refine this.congr fun x => by ring
  have h1' : Tendsto (fun x : ℝ => (2 * Real.log x + C) * D / x) atTop (nhds 0) := by
    have h2 : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have h3 : Tendsto (fun x : ℝ => C / x) atTop (nhds 0) := tendsto_const_nhds.div_atTop tendsto_id
    have := ((h2.const_mul 2).add h3).mul_const D
    simp only [mul_zero, add_zero, zero_mul] at this
    refine this.congr fun x => by ring
  have h4 : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h5 := (h1'.comp h4).eventually_le_const hβ
  filter_upwards [h5, eventually_ge_atTop 1] with n hn hn1
  have hn' : (0:ℝ) < n := by exact_mod_cast hn1
  have hs := Real.sqrt_pos.2 hn'
  simp only [Function.comp] at hn
  rw [div_le_iff₀ hs] at hn
  have h6 := Real.mul_self_sqrt hn'.le
  have h7 : Real.log n = 2 * Real.log (Real.sqrt n) := by
    rw [Real.log_sqrt hn'.le]; ring
  rw [h7]
  have := mul_le_mul_of_nonneg_right hn hs.le
  calc _ = (2 * Real.log (Real.sqrt n) + C) * D * Real.sqrt n := by ring
    _ ≤ _ := this
    _ = _ := by rw [mul_assoc, h6]; ring

lemma feedback_achieve {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    [Nonempty A] [Nonempty B] (w : A → B → ℝ) (hw : IsStochastic w)
    (error R C : ℝ) (he : 0 ≤ error) (hr : 0 ≤ R) (hc : 0 ≤ C)
    (h1 : ∀ p : A → ℝ, IsLaw p → sourceInformationBits p w ≤ R)
    (h2 : ∀ p : A → ℝ, IsLaw p → shannon (sourceOutputMarginal p w) ≤ R + C) :
    FeedbackRates w error R C := by
  intro tol htol slack hslack
  have hl2 := log2_pos
  set η := slack * Real.log 2 / 4 with hη
  have hη0 : 0 < η := by positivity
  set ε := min (tol / 6) (1 / 2) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε1 : ε ≤ 1 / 2 := min_le_right _ _
  have hε2 : ε ≤ tol / 6 := min_le_left _ _
  set s := 1 + |Real.log (tol / 4)| with hs
  have hs0 : 0 < s := by positivity
  have hexp : 2 * Real.exp (1 - s) ≤ tol / 2 := by
    have : Real.exp (1 - s) ≤ tol / 4 := by
      rw [← Real.exp_log (show 0 < tol / 4 by positivity)]
      apply Real.exp_le_exp.2; rw [hs]
      have := neg_abs_le (Real.log (tol / 4)); linarith
    linarith
  set cw := ∑ a, ∑ b, |Real.log (w a b)| with hcw
  have hcw0 : 0 ≤ cw := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _
  set la := Real.log (Fintype.card A) with hla
  set lb := Real.log (Fintype.card B) with hlb
  have hla0 : 0 ≤ la := Real.log_natCast_nonneg _
  have hlb0 : 0 ≤ lb := Real.log_natCast_nonneg _
  have hAcard : (0:ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hBcard : (0:ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  set R' := R * Real.log 2 with hR'
  set C' := C * Real.log 2 with hC'
  have hR0 : 0 ≤ R' := by positivity
  have hC0 : 0 ≤ C' := by positivity
  have ev1 := cond_ev (η / 2) (by positivity) (C' + η + la) (ε ^ 2) (by positivity)
  have ev2 := cond_ev (η / 2) (by positivity) lb (ε ^ 2 / 4) (by positivity)
  have ev3 := log_small (cw + 1) (2 * s) (β := η / 2) (by positivity)
  have ev4 := log_small 1 (Fintype.card A) (β := η) hη0
  have ev5 : ∀ᶠ n : ℕ in atTop, Real.log 2 / η ≤ n :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ev1.and (ev2.and (ev3.and (ev4.and ev5))))
  refine ⟨N, fun n hnN hn => ?_⟩
  obtain ⟨g1, g2, g3, g4, g5⟩ := hN n hnN
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hsq1 : 1 ≤ Real.sqrt n := by rw [Real.one_le_sqrt]; exact hn1
  have hln : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  set Λ := Real.log n + cw + 1 with hΛ
  have hΛ0 : 0 < Λ := by positivity
  set T := 2 * Λ * Real.sqrt n * s with hT
  have hT1 : T ≤ n * (η / 2) := by
    refine le_trans (le_of_eq ?_) g3
    rw [hT, hΛ]; ring
  obtain ⟨S, hS, hS1, hS2⟩ := exists_ceil' (r := Real.exp (n * (C' + η)))
    (Real.one_le_exp (by positivity))
  obtain ⟨M, hM, hM1, hM2⟩ := exists_ceil' (r := Real.exp (n * (R' + η)))
    (Real.one_le_exp (by positivity))
  have hSr : (0:ℝ) < S := by exact_mod_cast hS
  have hMr : (0:ℝ) < M := by exact_mod_cast hM
  have hpow : ∀ c : ℝ, 0 < c → c ^ n = Real.exp (n * Real.log c) := by
    intro c hc; rw [Real.exp_nat_mul, Real.exp_log hc]
  have hcond : S * (Fintype.card A : ℝ) ^ n *
        Real.exp (-(ε ^ 2 * (M / Real.exp (n * R' + 2 * Λ * Real.sqrt n * s)))) +
      (Fintype.card B : ℝ) ^ n *
        Real.exp (-(ε ^ 2 / 4 * (S * M *
          Real.exp (-(n * (R' + C') + 2 * Λ * Real.sqrt n * s))))) < 1 := by
    rw [hpow _ hAcard, hpow _ hBcard, ← hla, ← hlb, ← hT]
    have q1 : Real.exp (n * (η / 2)) ≤ M / Real.exp (n * R' + T) := by
      rw [le_div_iff₀ (Real.exp_pos _), ← Real.exp_add]
      exact (Real.exp_le_exp.2 (by linarith)).trans hM1
    have q2 : Real.exp (n * (η / 2)) ≤ S * M * Real.exp (-(n * (R' + C') + T)) := by
      calc _ ≤ Real.exp (n * (C' + η)) * Real.exp (n * (R' + η)) *
            Real.exp (-(n * (R' + C') + T)) := by
            rw [← Real.exp_add, ← Real.exp_add]
            have : 0 ≤ n * η := by positivity
            exact Real.exp_le_exp.2 (by linarith)
        _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul hS1 hM1 (Real.exp_pos _).le hSr.le) (Real.exp_pos _).le
    have q3 : S * Real.exp (n * la) * Real.exp (-(ε ^ 2 * (M / Real.exp (n * R' + T)))) ≤ 1 / 3 := by
      refine le_trans ?_ g1
      refine mul_le_mul ?_ (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
      · calc _ ≤ 2 * Real.exp (n * (C' + η)) * Real.exp (n * la) :=
              mul_le_mul_of_nonneg_right hS2 (Real.exp_pos _).le
          _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      · have := mul_le_mul_of_nonneg_left q1 (sq_nonneg ε); linarith
    have q4 : Real.exp (n * lb) * Real.exp (-(ε ^ 2 / 4 *
        (S * M * Real.exp (-(n * (R' + C') + T))))) ≤ 1 / 3 := by
      refine le_trans ?_ g2
      refine mul_le_mul ?_ (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
      · linarith [Real.exp_pos (n * lb)]
      · have := mul_le_mul_of_nonneg_left q2 (show 0 ≤ ε ^ 2 / 4 by positivity); linarith
    linarith
  -- a code for every type
  have hsim := fun x0 : SourceWord A n => sim0 (emp_law hn x0) hw hn hΛ0 (emp_logBd hw hn x0)
    (n * R') (n * (R' + C')) s ε hε0 hε1 S M hS hM hcond
  choose out enc hlaw htv using hsim
  let ty : SourceWord A n → (A → Fin (n + 1)) := fun x a =>
    ⟨occurrences x a, Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (by simp))⟩
  let rep : (A → Fin (n + 1)) → SourceWord A n := fun t =>
    if h : ∃ x, ty x = t then h.choose else fun _ => Classical.arbitrary A
  have hrep : ∀ x, ∀ a, occurrences x a = occurrences (rep (ty x)) a := by
    intro x a
    have h : ∃ x', ty x' = ty x := ⟨x, rfl⟩
    have h3 : ty (rep (ty x)) = ty x := by simp only [rep, h, dif_pos]; exact h.choose_spec
    have := congrFun h3 a
    exact (congrArg Fin.val this).symm
  haveI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  obtain ⟨c, c1, c2, _, c4, c5⟩ := mkFeedback (A := A) (B := B) (n := n) hS
    (M := (A → Fin (n + 1)) × Fin M)
    (fun s tm => out (rep tm.1) s tm.2)
    (fun s x tm => if tm.1 = ty x then enc (rep tm.1) s x tm.2 else 0)
    (fun s x => ⟨fun tm => by dsimp only; split_ifs; exacts [(hlaw _ s x).1 _, le_rfl], by
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (ty x)]
      · simp [(hlaw _ s x).2]
      · intro t _ ht; simp [ht]
      · simp⟩)
  refine ⟨c, c4, ?_, ?_, fun x => ?_⟩
  · rw [c1, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, logb_eq,
      div_div, div_le_iff₀ (by positivity)]
    push_cast
    rw [Real.log_mul (by positivity) hMr.ne', Real.log_pow]
    have b1 : Real.log M ≤ Real.log 2 + n * (R' + η) := by
      have := Real.log_le_log hMr hM2
      rwa [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at this
    have b2 : Real.log ((n:ℝ) + 1) ≤ Real.log n + 1 := by
      have h3 : Real.log ((n:ℝ) + 1) ≤ Real.log (n * Real.exp 1) := by
        refine Real.log_le_log (by positivity) ?_
        have := Real.add_one_le_exp (1:ℝ); nlinarith
      rwa [Real.log_mul hn'.ne' (Real.exp_pos _).ne', Real.log_exp] at h3
    have b3 : (Fintype.card A : ℝ) * Real.log ((n:ℝ) + 1) ≤ n * η := by
      refine le_trans ?_ g4
      have h5 : 0 ≤ (Real.log n + 1) * Fintype.card A := by positivity
      calc _ ≤ (Real.log n + 1) * Fintype.card A := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_right b2 hAcard.le
        _ ≤ (Real.log n + 1) * Fintype.card A * Real.sqrt n := le_mul_of_one_le_right h5 hsq1
        _ = _ := by ring
    have b4 : Real.log 2 ≤ n * η := by rwa [div_le_iff₀ hη0] at g5
    have : (R + slack) * (Real.log 2 * n) = n * R' + 4 * (n * η) := by rw [hR', hη]; ring
    rw [this]; linarith
  · rw [c2, logb_eq, div_div, div_le_iff₀ (by positivity)]
    have b1 : Real.log S ≤ Real.log 2 + n * (C' + η) := by
      have := Real.log_le_log hSr hS2
      rwa [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at this
    have b4 : Real.log 2 ≤ n * η := by rwa [div_le_iff₀ hη0] at g5
    have : (C + slack) * (Real.log 2 * n) = n * C' + 4 * (n * η) := by rw [hC', hη]; ring
    have : 0 ≤ n * η := by positivity
    linarith
  · set x0 := rep (ty x) with hx0
    have hemp : emp x0 = emp x := emp_congr fun a => (hrep x a).symm
    have e1 : c.output x = fun y => ∑ s, (1 / (S:ℝ)) * ∑ m, enc x0 s x m *
        (if y = out x0 s m then 1 else 0) := by
      rw [c5]; funext y
      refine Finset.sum_congr rfl fun s _ => ?_
      congr 1
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (ty x)]
      · simp [hx0]
      · intro t _ ht; simp [ht]
      · simp
    rw [e1]
    refine (htv x0 x (fun i => by rw [hemp]; exact emp_pos hn x i) ?_ ?_).trans (by linarith)
    · rw [hemp, emp_sum hn, sum_p_Dl (emp_law hn x) hw, hR']
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h1 _ (emp_law hn x)) hl2.le) hn'.le
    · rw [hemp, emp_sum hn, sum_p_hl, hR', hC', ← add_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h2 _ (emp_law hn x)) hl2.le) hn'.le

lemma feedback_conv {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    [Nonempty A] [Nonempty B] (w : A → B → ℝ) (hw : IsStochastic w)
    (error R C : ℝ) (he1 : error < 1) (h : FeedbackRates w error R C)
    (p : A → ℝ) (hp : IsLaw p) : sourceInformationBits p w ≤ R ∧
      shannon (sourceOutputMarginal p w) ≤ R + C := by
  set tol := (1 - error) / 2 with htol
  have ht0 : 0 < tol := by rw [htol]; linarith
  obtain ⟨k, hk, hk2⟩ := sqrt_conv hp hw (error + tol) (by rw [htol]; linarith)
  have key : ∀ η : ℝ, 0 < η → sourceInformationBits p w ≤ R + 3 * η ∧
      shannon (sourceOutputMarginal p w) ≤ R + C + 3 * η := by
    intro η hη
    obtain ⟨N, hN⟩ := h tol ht0 η hη
    obtain ⟨N1, hN1⟩ := exists_nat_gt ((k / η) ^ 2)
    set n := max N (N1 + 1) with hn
    have hnpos : 0 < n := lt_of_lt_of_le (Nat.succ_pos _) (le_max_right _ _)
    obtain ⟨c, hf, hs1, hs2, htv⟩ := hN n (le_max_left _ _) hnpos
    have hav : sourceAverageBlockError p w c.output ≤ error + tol := by
      unfold sourceAverageBlockError
      calc _ ≤ ∑ x, wordMass p x * (error + tol) := Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left (htv x) (wordMass_nonneg hp x)
        _ = _ := by rw [← Finset.sum_mul, wordMass_sum hp, one_mul]
    obtain ⟨u1, u2⟩ := hk2 n hnpos c hav
    have u3 := u2 hf
    have hn' : (0:ℝ) < n := by exact_mod_cast hnpos
    have h6 : k / η ≤ Real.sqrt n := by
      apply Real.le_sqrt_of_sq_le
      have : (N1:ℝ) + 1 ≤ n := by exact_mod_cast le_max_right N (N1 + 1)
      linarith
    rw [div_le_iff₀ hη] at h6
    have h7 := mul_le_mul_of_nonneg_left h6 (Real.sqrt_nonneg (n:ℝ))
    have h8 := Real.mul_self_sqrt hn'.le
    rw [div_le_iff₀ hn'] at hs1 hs2
    have hsz : (0:ℝ) < c.size := by exact_mod_cast c.size_pos
    have hsd : (0:ℝ) < c.seeds := by exact_mod_cast c.seeds_pos
    rw [Real.logb_mul hsd.ne' hsz.ne'] at u3
    constructor
    · refine le_of_mul_le_mul_left ?_ hn'; nlinarith
    · refine le_of_mul_le_mul_left ?_ hn'; nlinarith
  constructor
  · refine le_of_forall_pos_le_add fun η hη => ?_
    have := (key (η / 3) (by positivity)).1; linarith
  · refine le_of_forall_pos_le_add fun η hη => ?_
    have := (key (η / 3) (by positivity)).2; linarith

/-! ### from average error to uniform error on typical words -/

lemma tv_mix' {X Y : Type} [Fintype X] [Fintype Y] {P : X → ℝ} (hP : ∀ x, 0 ≤ P x)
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

lemma tv_push {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] (φ : Z → Y) (u v : Z → ℝ) :
    tv (fun y => ∑ z, u z * if y = φ z then 1 else 0)
      (fun y => ∑ z, v z * if y = φ z then 1 else 0) ≤ tv u v := by
  unfold tv
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  calc _ ≤ ∑ y, ∑ z, |u z - v z| * (if y = φ z then 1 else 0) := by
        refine Finset.sum_le_sum fun y _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
        split_ifs <;> simp
    _ = _ := by rw [Finset.sum_comm]; simp

lemma derand {Ω Z : Type} [Fintype Ω] [Fintype Z] {q : Ω → ℝ} (hq : IsLaw q) (G : Z → Ω → ℝ)
    (h0 : ∀ z o, 0 ≤ G z o) (h1 : ∀ z o, G z o ≤ 1) {β : ℝ}
    (hE : ∀ z, ∑ o, q o * G z o ≤ β) (N : ℕ)
    (hN : Fintype.card Z * Real.exp (-(β * N)) < 1) :
    ∃ σ : Fin N → Ω, ∀ z, ∑ j, G z (σ j) ≤ 3 * β * N := by
  have hP0 : ∀ σ : Fin N → Ω, 0 ≤ ∏ j, q (σ j) := fun σ => Finset.prod_nonneg fun j _ => hq.1 _
  have hP1 : ∑ σ : Fin N → Ω, ∏ j, q (σ j) = 1 := by
    rw [sum_fun (fun _ s => q s)]; simp [hq.2]
  have e1 : ∀ z, ∑ σ : Fin N → Ω, (∏ j, q (σ j)) * Real.exp (∑ j, G z (σ j) - 3 * β * N) ≤
      Real.exp (-(β * N)) := by
    intro z
    have h2 : ∀ σ : Fin N → Ω, (∏ j, q (σ j)) * Real.exp (∑ j, G z (σ j) - 3 * β * N) =
        Real.exp (-(3 * β * N)) * ∏ j, (q (σ j) * Real.exp (G z (σ j))) := by
      intro σ
      rw [Finset.prod_mul_distrib, ← Real.exp_sum, sub_eq_add_neg, Real.exp_add]; ring
    simp_rw [h2]
    rw [← Finset.mul_sum, sum_fun (fun _ o => q o * Real.exp (G z o))]
    have h3 : ∑ o, q o * Real.exp (G z o) ≤ Real.exp (2 * β) := by
      calc _ ≤ ∑ o, (q o + 2 * (q o * G z o)) := by
            refine Finset.sum_le_sum fun o _ => ?_
            have h4 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := G z o)
              (by rw [abs_of_nonneg (h0 z o)]; exact h1 z o))).2
            have h5 : G z o ^ 2 ≤ G z o := by have := h0 z o; have := h1 z o; nlinarith
            have := mul_le_mul_of_nonneg_left (show Real.exp (G z o) ≤ 1 + 2 * G z o by linarith)
              (hq.1 o)
            linarith
        _ ≤ 1 + 2 * β := by
            rw [Finset.sum_add_distrib, hq.2, ← Finset.mul_sum]; linarith [hE z]
        _ ≤ _ := by have := Real.add_one_le_exp (2 * β); linarith
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc _ ≤ Real.exp (-(3 * β * N)) * (Real.exp (2 * β)) ^ N :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun o _ =>
            mul_nonneg (hq.1 o) (Real.exp_pos _).le) h3 N) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  obtain ⟨σ, hσ⟩ := exists_lt_one (fun σ : Fin N → Ω => ∏ j, q (σ j))
    (fun σ => ∑ z, Real.exp (∑ j, G z (σ j) - 3 * β * N)) hP0 hP1 (by
      refine lt_of_le_of_lt ?_ hN
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      calc _ ≤ ∑ _z : Z, Real.exp (-(β * N)) := Finset.sum_le_sum fun z _ => e1 z
        _ = _ := by simp)
  refine ⟨σ, fun z => ?_⟩
  have h2 := Finset.single_le_sum (f := fun z => Real.exp (∑ j, G z (σ j) - 3 * β * N))
    (fun z _ => (Real.exp_pos _).le) (Finset.mem_univ z)
  have h3 : Real.exp (∑ j, G z (σ j) - 3 * β * N) < 1 := lt_of_le_of_lt h2 hσ
  rw [Real.exp_lt_one_iff] at h3; linarith

/-- two words with close letter counts agree, after a permutation, off few positions -/
lemma align {A : Type} [Fintype A] {n : ℕ} (x x' : SourceWord A n) :
    ∃ τ : Equiv.Perm (Fin n), ((Finset.univ.filter fun i => x i ≠ x' (τ i)).card : ℝ) ≤
      ∑ a, |(occurrences x a : ℝ) - occurrences x' a| := by
  obtain ⟨τ, hτ⟩ := Finite.exists_min fun τ : Equiv.Perm (Fin n) =>
    (Finset.univ.filter fun i => x i ≠ x' (τ i)).card
  refine ⟨τ, ?_⟩
  have hsplit : (Finset.univ.filter fun i => x i ≠ x' (τ i)).card =
      ∑ a, (Finset.univ.filter fun i => x i = a ∧ x' (τ i) ≠ a).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := x) (t := Finset.univ)
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, fun h => h1 (h2.trans h.symm)⟩
    · rintro ⟨h1, h2⟩; exact ⟨fun h => h2 (h.symm.trans h1), h1⟩
  rw [hsplit]; push_cast
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases h1 : ∃ i, x i = a ∧ x' (τ i) ≠ a
  swap
  · have : (Finset.univ.filter fun i => x i = a ∧ x' (τ i) ≠ a) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact fun h => h1 ⟨i, h⟩
    rw [this]; simp
  obtain ⟨i, hi1, hi2⟩ := h1
  have h2 : ∀ j, x' (τ j) = a → x j = a := by
    intro j hj
    by_contra hne
    have := hτ (Equiv.swap i j |>.trans τ)
    refine absurd this (not_le.2 (Finset.card_lt_card ?_))
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨i, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun h => hi2 (h.symm.trans hi1)
      · intro h
        exact (Finset.mem_filter.1 h).2
          (show x i = x' (τ (Equiv.swap i j i)) by rw [Equiv.swap_apply_left, hj, hi1])
    · intro l hl
      have hl' : x l ≠ x' (τ (Equiv.swap i j l)) := (Finset.mem_filter.1 hl).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      by_cases hli : l = i
      · exact absurd (by rw [hli, Equiv.swap_apply_left, hj, hi1]) hl'
      by_cases hlj : l = j
      · intro h; rw [hlj] at h; exact hne (h.trans hj)
      · rwa [Equiv.swap_apply_of_ne_of_ne hli hlj] at hl'
  have h3 : occurrences x a = occurrences x' a +
      (Finset.univ.filter fun i => x i = a ∧ x' (τ i) ≠ a).card := by
    have h4 : occurrences x' a = (Finset.univ.filter fun i => x i = a ∧ x' (τ i) = a).card := by
      unfold occurrences
      rw [← Finset.card_map τ.toEmbedding
        (s := Finset.univ.filter fun i => x i = a ∧ x' (τ i) = a)]
      congr 1; ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.coe_toEmbedding]
      constructor
      · intro h; exact ⟨τ.symm l, ⟨h2 _ (by simpa using h), by simpa using h⟩, by simp⟩
      · rintro ⟨i, ⟨_, h⟩, rfl⟩; exact h
    rw [h4]; unfold occurrences
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      tauto
    · rw [Finset.disjoint_filter]; tauto
  have h5 : (occurrences x a : ℝ) = occurrences x' a +
      ((Finset.univ.filter fun i => x i = a ∧ x' (τ i) ≠ a).card : ℝ) := by exact_mod_cast h3
  rw [h5]; rw [add_sub_cancel_left]; exact le_abs_self _

/-- wide typical sets carry almost all mass -/
lemma typ_mass {A : Type} [Fintype A] {p : A → ℝ} (hp : IsLaw p) (width : ℝ) {δ : ℝ}
    (hδ : 0 < δ) : ∃ K, width ≤ K ∧ 0 < K ∧ ∀ n : ℕ, 0 < n →
      ∑ x : SourceWord A n, (if VarianceTypicalWord p K x then 0 else wordMass p x) ≤ δ := by
  set c : ℝ := 2 * Fintype.card A + 1 with hc
  have hc0 : 0 < c := by positivity
  set s := 1 + |Real.log (δ / c)| with hs
  have hs0 : 0 < s := by positivity
  have hexp : Real.exp (1 - s) ≤ δ / c := by
    rw [← Real.exp_log (show 0 < δ / c by positivity)]
    apply Real.exp_le_exp.2; rw [hs]
    have := neg_abs_le (Real.log (δ / c)); linarith
  have hsum0 : 0 ≤ ∑ a, 2 * s / Real.sqrt (p a * (1 - p a)) :=
    Finset.sum_nonneg fun a _ => by positivity
  refine ⟨|width| + 1 + ∑ a, 2 * s / Real.sqrt (p a * (1 - p a)), ?_, by positivity, fun n hn => ?_⟩
  · have := le_abs_self width; linarith
  set K := |width| + 1 + ∑ a, 2 * s / Real.sqrt (p a * (1 - p a)) with hK
  have hb : ∀ a b : A, |(if b = a then (1:ℝ) else 0)| ≤ 1 := by
    intro a b; split_ifs <;> simp
  have t1 := fun a => tail_p hn hp (g := fun b => if b = a then (1:ℝ) else 0) one_pos
    (fun b _ => hb a b) s
  have t2 := fun a => tail_p hn hp (g := fun b => -(if b = a then (1:ℝ) else 0)) one_pos
    (fun b _ => by rw [abs_neg]; exact hb a b) s
  have hocc : ∀ (x : SourceWord A n) a, ∑ i, (if x i = a then (1:ℝ) else 0) = occurrences x a := by
    intro x a; unfold occurrences; rw [Finset.card_filter]; push_cast; rfl
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, hocc,
    mul_neg, Finset.sum_neg_distrib] at t1 t2
  have hterm : ∀ x : SourceWord A n, (if VarianceTypicalWord p K x then 0 else wordMass p x) ≤
      ∑ a, ((if n * p a + 2 * Real.sqrt n * s ≤ (occurrences x a : ℝ) then wordMass p x else 0) +
        (if -(n * p a) + 2 * Real.sqrt n * s ≤ -(occurrences x a : ℝ) then wordMass p x else 0)) := by
    intro x
    have h0 := wordMass_nonneg hp x
    have hnn : ∀ a, 0 ≤ ((if n * p a + 2 * Real.sqrt n * s ≤ (occurrences x a : ℝ) then
        wordMass p x else 0) + (if -(n * p a) + 2 * Real.sqrt n * s ≤ -(occurrences x a : ℝ) then
        wordMass p x else 0)) := by
      intro a; refine add_nonneg ?_ ?_ <;> split_ifs <;> first | exact h0 | exact le_rfl
    split_ifs with ht
    · exact Finset.sum_nonneg fun a _ => hnn a
    rcases h0.eq_or_lt with h1 | h1
    · rw [← h1]; simp
    have hx : ∀ i, 0 < p (x i) := fun i =>
      (hp.1 _).lt_of_ne' fun h => h1.ne' (Finset.prod_eq_zero (Finset.mem_univ i) h)
    unfold VarianceTypicalWord at ht; push Not at ht
    obtain ⟨a, ha⟩ := ht
    refine le_trans ?_ (Finset.single_le_sum (fun a _ => hnn a) (Finset.mem_univ a))
    have hσ : 0 < Real.sqrt (p a * (1 - p a)) := by
      refine (Real.sqrt_nonneg _).lt_of_ne' fun hz => ?_
      rw [hz, mul_zero] at ha
      have hpa1 : p a ≤ 1 := by
        rw [← hp.2]; exact Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ a)
      rw [Real.sqrt_eq_zero (mul_nonneg (hp.1 a) (by linarith))] at hz
      have : (occurrences x a : ℝ) - n * p a = 0 := by
        rcases mul_eq_zero.1 hz with h | h
        · have : occurrences x a = 0 := by
            unfold occurrences; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro i _ hi; have := hx i; rw [hi, h] at this; exact lt_irrefl _ this
          rw [this, h]; simp
        · have hpa : p a = 1 := by linarith
          have : occurrences x a = n := by
            unfold occurrences
            rw [Finset.filter_true_of_mem]; · simp
            intro i _
            by_contra hne
            have h2 := Finset.sum_le_univ_sum_of_nonneg (s := {x i, a}) hp.1
            rw [Finset.sum_pair hne, hp.2, hpa] at h2
            have := hx i; linarith
          rw [this, hpa]; ring
      rw [this] at ha; simp at ha
    have hKa : 2 * s ≤ K * Real.sqrt (p a * (1 - p a)) := by
      rw [← div_le_iff₀ hσ]
      have := Finset.single_le_sum (f := fun a => 2 * s / Real.sqrt (p a * (1 - p a)))
        (fun a _ => by positivity) (Finset.mem_univ a)
      try simp only at this
      have := abs_nonneg width; linarith
    have h2 : 2 * Real.sqrt n * s < |(occurrences x a : ℝ) - n * p a| := by
      refine lt_of_le_of_lt ?_ ha
      have := mul_le_mul_of_nonneg_right hKa (Real.sqrt_nonneg n); linarith
    rcases lt_abs.1 h2 with h3 | h3
    · rw [if_pos (by linarith)]
      refine le_add_of_nonneg_right ?_
      split_ifs; exacts [h0, le_rfl]
    · rw [add_comm, if_pos (by linarith)]
      refine le_add_of_nonneg_right ?_
      split_ifs; exacts [h0, le_rfl]
  refine (Finset.sum_le_sum fun x _ => hterm x).trans ?_
  rw [Finset.sum_comm]
  calc _ ≤ ∑ _a : A, 2 * (δ / c) := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [Finset.sum_add_distrib]; linarith [t1 a, t2 a]
    _ = 2 * Fintype.card A * (δ / c) := by simp; ring
    _ ≤ c * (δ / c) := mul_le_mul_of_nonneg_right (by rw [hc]; linarith) (by positivity)
    _ = δ := by field_simp

/-- overwriting a word by a list of corrections -/
def ovr {B : Type} {n R : ℕ} (f : Fin R → Option (Fin n × B)) (z : Fin n → B) (i : Fin n) : B :=
  if h : ∃ b, ∃ k, f k = some (i, b) then h.choose else z i

lemma ovr_list {B : Type} {n R : ℕ} (E : Finset (Fin n)) (hE : E.card ≤ R) (v z : Fin n → B) :
    ovr (fun k : Fin R => (E.toList[(k:ℕ)]?).map fun i => (i, v i)) z =
      fun i => if i ∈ E then v i else z i := by
  funext i
  unfold ovr
  by_cases hi : i ∈ E
  · have h : ∃ b, ∃ k : Fin R, (E.toList[(k:ℕ)]?).map (fun i => (i, v i)) = some (i, b) := by
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 (Finset.mem_toList.2 hi)
      have hk' : k < E.toList.length := by
        by_contra hc; rw [List.getElem?_eq_none (not_lt.1 hc)] at hk; exact absurd hk (by simp)
      rw [Finset.length_toList] at hk'
      exact ⟨v i, ⟨k, by omega⟩, by simp [hk]⟩
    rw [dif_pos h, if_pos hi]
    obtain ⟨k, hk⟩ := h.choose_spec
    rw [Option.map_eq_some_iff] at hk
    obtain ⟨a, _, ha⟩ := hk
    simp only [Prod.mk.injEq] at ha
    rw [← ha.2, ha.1]
  · rw [if_neg hi, dif_neg]
    rintro ⟨b, k, hk⟩
    rw [Option.map_eq_some_iff] at hk
    obtain ⟨a, ha1, ha⟩ := hk
    simp only [Prod.mk.injEq] at ha
    exact hi (Finset.mem_toList.1 (List.mem_iff_getElem?.2 ⟨k, by rw [ha1, ha.1]⟩))

lemma mix_law {A B : Type} [Fintype B] {n : ℕ} {w : A → B → ℝ} (hw : IsStochastic w)
    (x x' : SourceWord A n) (E : Finset (Fin n)) (hE : ∀ i, i ∉ E → x i = x' i)
    (y : SourceWord B n) :
    ∑ v, wordChannel w x v * ∑ z, wordChannel w x' z *
      (if y = (fun i => if i ∈ E then v i else z i) then 1 else 0) = wordChannel w x y := by
  have h1 : ∀ v z : SourceWord B n, wordChannel w x' z *
      (if y = (fun i => if i ∈ E then v i else z i) then 1 else 0) =
      ∏ i, (w (x' i) (z i) * if y i = (if i ∈ E then v i else z i) then 1 else 0) := by
    intro v z
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Fintype.prod_boole]
    by_cases h : y = fun i => if i ∈ E then v i else z i
    · rw [if_pos h, if_pos fun i => congrFun h i]
    · rw [if_neg h, if_neg fun h' => h (funext fun i => h' i)]
  simp_rw [h1]
  have h2 : ∀ v : SourceWord B n, ∑ z : SourceWord B n, ∏ i, (w (x' i) (z i) *
      if y i = (if i ∈ E then v i else z i) then 1 else 0) =
      ∏ i, ∑ b, (w (x' i) b * if y i = (if i ∈ E then v i else b) then 1 else 0) := fun v =>
    sum_words (fun i b => w (x' i) b * if y i = (if i ∈ E then v i else b) then 1 else 0)
  simp_rw [h2]
  have h3 : ∀ v : SourceWord B n, wordChannel w x v *
      ∏ i, ∑ b, (w (x' i) b * if y i = (if i ∈ E then v i else b) then 1 else 0) =
      ∏ i, (w (x i) (v i) * ∑ b, (w (x' i) b * if y i = (if i ∈ E then v i else b) then 1 else 0)) := by
    intro v; rw [Finset.prod_mul_distrib]; rfl
  simp_rw [h3]
  rw [sum_words (fun i c => w (x i) c *
    ∑ b, (w (x' i) b * if y i = (if i ∈ E then c else b) then 1 else 0))]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ E
  · simp only [hi, if_true, ← Finset.sum_mul, (hw _).2, one_mul]; simp
  · simp only [hi, if_false]
    rw [← Finset.sum_mul, (hw _).2, one_mul, hE i hi]; simp

lemma mass_perm {A : Type} {n : ℕ} (p : A → ℝ) (x : SourceWord A n)
    (σ : Equiv.Perm (Fin n)) : wordMass p (fun i => x (σ i)) = wordMass p x :=
  Equiv.prod_comp σ (fun i => p (x i))

lemma chan_perm {A B : Type} {n : ℕ} (w : A → B → ℝ) (x : SourceWord A n) (y : SourceWord B n)
    (σ : Equiv.Perm (Fin n)) :
    wordChannel w (fun i => x (σ i)) (fun i => y (σ i)) = wordChannel w x y :=
  Equiv.prod_comp σ (fun i => w (x i) (y i))

lemma sum_perm {A : Type} [Fintype A] {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : SourceWord A n → ℝ) :
    ∑ x : SourceWord A n, f (fun i => x (σ i)) = ∑ x, f x :=
  Equiv.sum_comp (Equiv.arrowCongr σ.symm (Equiv.refl A)) f

/-- a typical word whose permutation-averaged error is small -/
lemma good_orbit {A : Type} [Fintype A] {p : A → ℝ} (hp : IsLaw p) {K : ℝ} {lam : ℝ} (hl : 0 < lam)
    {n : ℕ} (F : SourceWord A n → ℝ) (hF0 : ∀ x, 0 ≤ F x) (hFl : ∑ x, wordMass p x * F x ≤ lam)
    (htyp : ∑ x : SourceWord A n, (if VarianceTypicalWord p K x then 0 else wordMass p x) ≤ 1 / 2) :
    ∃ xs : SourceWord A n, VarianceTypicalWord p K xs ∧
      ∑ σ : Equiv.Perm (Fin n), 1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * F (fun i => xs (σ i)) ≤
        4 * lam := by
  set q : Equiv.Perm (Fin n) → ℝ := fun _ => 1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ) with hq
  have hcP : (0:ℝ) < Fintype.card (Equiv.Perm (Fin n)) := by exact_mod_cast Fintype.card_pos
  have hql : IsLaw q := ⟨fun _ => by positivity, by simp [hq]⟩
  set Fb : SourceWord A n → ℝ := fun x => ∑ σ : Equiv.Perm (Fin n), q σ * F (fun i => x (σ i)) with hFb
  have hFb0 : ∀ x, 0 ≤ Fb x := fun x =>
    Finset.sum_nonneg fun σ _ => mul_nonneg (hql.1 σ) (hF0 _)
  have hFbavg : ∑ x, wordMass p x * Fb x ≤ lam := by
    refine le_trans (le_of_eq ?_) hFl
    simp only [hFb, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ σ : Equiv.Perm (Fin n), ∑ x : SourceWord A n, wordMass p x * (q σ * F fun i => x (σ i)) =
        q σ * ∑ x, wordMass p x * F x := by
      intro σ
      have h := sum_perm σ (fun x : SourceWord A n =>
        q σ * (wordMass p x * F x))
      rw [Finset.mul_sum, ← h]
      refine Finset.sum_congr rfl fun x _ => ?_
      (try dsimp only)
      rw [mass_perm]; ring
    simp_rw [this]
    rw [← Finset.sum_mul, hql.2, one_mul]
  have hres : ∃ xs : SourceWord A n, VarianceTypicalWord p K xs ∧ Fb xs ≤ 4 * lam := by
    by_contra hc; push Not at hc
    have h1 : ∑ x : SourceWord A n, (wordMass p x * (4 * lam) -
        (if VarianceTypicalWord p K x then 0 else wordMass p x) * (4 * lam)) ≤
        ∑ x, wordMass p x * Fb x := by
      refine Finset.sum_le_sum fun x _ => ?_
      split_ifs with h
      · have := mul_le_mul_of_nonneg_left (hc x h).le (wordMass_nonneg hp x); linarith
      · have := mul_nonneg (wordMass_nonneg hp x) (hFb0 x); linarith
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, wordMass_sum hp] at h1
    have h2 := mul_le_mul_of_nonneg_right htyp (show 0 ≤ 4 * lam by positivity)
    linarith
  exact hres

/-- the code that permutes, runs the given code and corrects -/
lemma corr_code {A B : Type} [Fintype A] [Fintype B] {w : A → B → ℝ}
    (hw : IsStochastic w) {n : ℕ} (c0 : DistributionCompressionCode A B n)
    (N R : ℕ) (hNpos : 0 < N) (σ : Fin N → Equiv.Perm (Fin n)) (x' : SourceWord A n → SourceWord A n)
    (E : SourceWord A n → Finset (Fin n)) (hEcard : ∀ x, (E x).card ≤ R) :
    ∃ c : DistributionCompressionCode A B n,
      c.size = N * c0.size * (n * Fintype.card B + 1) ^ R ∧
      ∀ x, c.output x = fun y => ∑ jv : Fin N × SourceWord B n, 1 / (N:ℝ) * wordChannel w x jv.2 *
        ∑ z, c0.output (fun i => x' x (σ jv.1 i)) z *
          if y = (fun i => if i ∈ E x then jv.2 i else z ((σ jv.1).symm i)) then 1 else 0 := by
  have hNr : (0:ℝ) < N := by exact_mod_cast hNpos
  let lst : SourceWord A n → SourceWord B n → (Fin R → Option (Fin n × B)) := fun x v k =>
    ((E x).toList[(k:ℕ)]?).map fun i => (i, v i)
  let κ : SourceWord A n → (Fin R → Option (Fin n × B)) → ℝ := fun x f =>
    ∑ v, wordChannel w x v * if f = lst x v then 1 else 0
  have hκ : ∀ x, IsLaw (κ x) := by
    intro x
    refine ⟨fun f => Finset.sum_nonneg fun v _ => mul_nonneg (wordChannel_nonneg hw x v)
      (by split_ifs <;> norm_num), ?_⟩
    simp only [κ]; rw [Finset.sum_comm]; simp [wordChannel_sum hw]
  haveI : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩
  haveI : Nonempty (Fin c0.size) := ⟨⟨0, c0.size_pos⟩⟩
  let e : SourceWord A n → (Fin N × Fin c0.size) × (Fin R → Option (Fin n × B)) → ℝ := fun x m =>
    1 / (N:ℝ) * c0.enc (fun i => x' x (σ m.1.1 i)) m.1.2 * κ x m.2
  let d : (Fin N × Fin c0.size) × (Fin R → Option (Fin n × B)) → SourceWord B n → ℝ := fun m y =>
    ∑ z, c0.dec m.1.2 z * if y = ovr m.2 (fun i => z ((σ m.1.1).symm i)) then 1 else 0
  have he : IsStochastic e := by
    intro x
    refine ⟨fun m => mul_nonneg (mul_nonneg (by positivity) ((c0.enc_law _).1 _)) ((hκ x).1 _), ?_⟩
    simp only [e]
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, (hκ x).2, mul_one]
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, (c0.enc_law _).2, mul_one]
    simp [hNr.ne']
  have hd : IsStochastic d := by
    intro m
    refine ⟨fun y => Finset.sum_nonneg fun z _ => mul_nonneg ((c0.dec_law _).1 z)
      (by split_ifs <;> norm_num), ?_⟩
    simp only [d]; rw [Finset.sum_comm]; simp [(c0.dec_law _).2]
  obtain ⟨c, h1, h2⟩ := mkCode e he d hd
  refine ⟨c, ?_, fun x => ?_⟩
  · rw [h1]; simp [Fintype.card_prod, Fintype.card_option]
  let φ : Fin N × SourceWord B n → SourceWord B n → SourceWord B n := fun jv z i =>
    if i ∈ E x then jv.2 i else z ((σ jv.1).symm i)
  have hφ : ∀ jv z, ovr (lst x jv.2) (fun i => z ((σ jv.1).symm i)) = φ jv z := fun jv z =>
    ovr_list (E x) (hEcard x) jv.2 _
  rw [h2]; funext y
  simp only [e, d, κ]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  have step : ∀ (m : Fin c0.size) (f : Fin R → Option (Fin n × B)),
      1 / (N:ℝ) * c0.enc (fun i => x' x (σ j i)) m *
        (∑ v, wordChannel w x v * if f = lst x v then 1 else 0) *
        (∑ z, c0.dec m z * if y = ovr f (fun i => z ((σ j).symm i)) then 1 else 0) =
      ∑ v, (if f = lst x v then 1 / (N:ℝ) * c0.enc (fun i => x' x (σ j i)) m * wordChannel w x v *
        (∑ z, c0.dec m z * if y = ovr f (fun i => z ((σ j).symm i)) then 1 else 0) else 0) := by
    intro m f
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h : f = lst x v
    · rw [if_pos h, if_pos h]; ring
    · rw [if_neg h, if_neg h]; ring
  simp_rw [step]
  have step2 : ∀ m : Fin c0.size, ∑ f : Fin R → Option (Fin n × B),
      ∑ v, (if f = lst x v then 1 / (N:ℝ) * c0.enc (fun i => x' x (σ j i)) m * wordChannel w x v *
        (∑ z, c0.dec m z * if y = ovr f (fun i => z ((σ j).symm i)) then 1 else 0) else 0) =
      ∑ v, 1 / (N:ℝ) * c0.enc (fun i => x' x (σ j i)) m * wordChannel w x v *
        (∑ z, c0.dec m z * if y = φ (j, v) z then 1 else 0) := by
    intro m; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_ite_eq' Finset.univ (lst x v)]
    simp only [Finset.mem_univ, if_true]
    have := fun z => hφ (j, v) z
    try simp only at this
    simp_rw [this]
  simp_rw [step2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [DistributionCompressionCode.output, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun m _ => ?_
  ring

lemma corr_tv {A B : Type} [Fintype A] [Fintype B] {w : A → B → ℝ}
    (hw : IsStochastic w) {n : ℕ} (o : SourceWord A n → SourceWord B n → ℝ)
    (N : ℕ) (hNpos : 0 < N) (σ : Fin N → Equiv.Perm (Fin n)) (x x' : SourceWord A n)
    (E : Finset (Fin n)) (hE : ∀ i, i ∉ E → x i = x' i) :
    tv (wordChannel w x) (fun y => ∑ jv : Fin N × SourceWord B n, 1 / (N:ℝ) * wordChannel w x jv.2 *
        ∑ z, o (fun i => x' (σ jv.1 i)) z *
          if y = (fun i => if i ∈ E then jv.2 i else z ((σ jv.1).symm i)) then 1 else 0) ≤
      1 / (N:ℝ) * ∑ j, tv (wordChannel w (fun i => x' (σ j i))) (o (fun i => x' (σ j i))) := by
  have hNr : (0:ℝ) < N := by exact_mod_cast hNpos
  have hP0 : ∀ jv : Fin N × SourceWord B n, 0 ≤ 1 / (N:ℝ) * wordChannel w x jv.2 := fun jv =>
    mul_nonneg (by positivity) (wordChannel_nonneg hw _ _)
  have hWx : wordChannel w x = fun y => ∑ jv : Fin N × SourceWord B n,
      1 / (N:ℝ) * wordChannel w x jv.2 * ∑ z, wordChannel w (fun i => x' (σ jv.1 i)) z *
          if y = (fun i => if i ∈ E then jv.2 i else z ((σ jv.1).symm i)) then 1 else 0 := by
    funext y
    rw [Fintype.sum_prod_type]
    have : ∀ j : Fin N, ∑ v, 1 / (N:ℝ) * wordChannel w x v *
        ∑ z, wordChannel w (fun i => x' (σ j i)) z *
          (if y = (fun i => if i ∈ E then v i else z ((σ j).symm i)) then 1 else 0) =
        1 / (N:ℝ) * wordChannel w x y := by
      intro j
      rw [← mix_law hw x x' E hE y, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [mul_assoc]; congr 2
      rw [← sum_perm (σ j)]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [chan_perm]
      simp
    simp_rw [this]; simp; field_simp
  nth_rewrite 1 [hWx]
  refine (tv_mix' hP0 _ _).trans ?_
  refine (Finset.sum_le_sum fun jv _ => mul_le_mul_of_nonneg_left (tv_push (fun z i =>
    if i ∈ E then jv.2 i else z ((σ jv.1).symm i)) (wordChannel w (fun i => x' (σ jv.1 i)))
    (o (fun i => x' (σ jv.1 i)))) (hP0 jv)).trans (le_of_eq ?_)
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  rw [← Finset.sum_mul, ← Finset.mul_sum, wordChannel_sum hw, mul_one]

/-- one-shot conversion -/
lemma uniformize {A B : Type} [Fintype A] [Fintype B] [Nonempty A] {p : A → ℝ} {w : A → B → ℝ}
    (hp : IsLaw p) (hw : IsStochastic w) {K : ℝ} (hK : 0 < K) {lam : ℝ} (hl : 0 < lam) {n : ℕ}
    (c0 : DistributionCompressionCode A B n)
    (hc0 : sourceAverageBlockError p w c0.output ≤ lam)
    (htyp : ∑ x : SourceWord A n, (if VarianceTypicalWord p K x then 0 else wordMass p x) ≤ 1 / 2)
    (N R : ℕ) (hNpos : 0 < N)
    (hN : (Fintype.card A : ℝ) ^ n * Real.exp (-(4 * lam * N)) < 1)
    (hR : 2 * K * Real.sqrt n * Fintype.card A < R + 1) :
    ∃ c : DistributionCompressionCode A B n,
      c.size = N * c0.size * (n * Fintype.card B + 1) ^ R ∧
      ∀ x, VarianceTypicalWord p K x → tv (wordChannel w x) (c.output x) ≤ 12 * lam := by
  have hNr : (0:ℝ) < N := by exact_mod_cast hNpos
  set F : SourceWord A n → ℝ := fun x => tv (wordChannel w x) (c0.output x) with hF
  have hF0 : ∀ x, 0 ≤ F x := fun x => tv_nonneg _ _
  have hF1 : ∀ x, F x ≤ 1 := fun x => tv_le_one (wordChannel_law hw x) (dcode_output_law c0 x)
  have hcP : (0:ℝ) < Fintype.card (Equiv.Perm (Fin n)) := by exact_mod_cast Fintype.card_pos
  obtain ⟨xs, hxs1, hxs2⟩ := good_orbit hp hl F hF0 hc0 htyp
  -- polynomially many permutations
  obtain ⟨σ, hσ⟩ := derand (Ω := Equiv.Perm (Fin n))
    (Z := {z : SourceWord A n // ∃ τ : Equiv.Perm (Fin n), z = fun i => xs (τ i)})
    (q := fun _ : Equiv.Perm (Fin n) => 1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ))
    ⟨fun _ => by positivity, by simp⟩ (fun z π => F (fun i => z.1 (π i)))
    (fun z o => hF0 _) (fun z o => hF1 _) (β := 4 * lam)
    (by
      rintro ⟨z, τ, rfl⟩
      refine le_trans (le_of_eq ?_) hxs2
      exact Equiv.sum_comp (Equiv.mulLeft τ) (fun π => 1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ) *
        F (fun i => xs (π i)))) N (by
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) hN
      have h1 := Fintype.card_subtype_le
        (fun z : SourceWord A n => ∃ τ : Equiv.Perm (Fin n), z = fun i => xs (τ i))
      have h2 : Fintype.card (SourceWord A n) = Fintype.card A ^ n := by simp [SourceWord]
      rw [h2] at h1; exact_mod_cast h1)
  choose τ hτ using fun x : SourceWord A n => align x xs
  let E0 : SourceWord A n → Finset (Fin n) := fun x =>
    Finset.univ.filter fun i => x i ≠ xs (τ x i)
  let E : SourceWord A n → Finset (Fin n) := fun x => if (E0 x).card ≤ R then E0 x else ∅
  have hEcard : ∀ x, (E x).card ≤ R := by
    intro x; simp only [E]; split_ifs with h; exacts [h, by simp]
  have hEtyp : ∀ x, VarianceTypicalWord p K x → E x = E0 x := by
    intro x hx
    simp only [E]; rw [if_pos]
    have h1 : ((E0 x).card : ℝ) < R + 1 := by
      refine lt_of_le_of_lt ((hτ x).trans ?_) hR
      calc _ ≤ ∑ _a : A, 2 * K * Real.sqrt n := by
            refine Finset.sum_le_sum fun a _ => ?_
            have h3 := hx a; have h4 := hxs1 a
            have h5 : Real.sqrt (p a * (1 - p a)) ≤ 1 := by
              rw [Real.sqrt_le_one]; nlinarith [sq_nonneg (p a - 1/2)]
            have h6 : K * Real.sqrt n * Real.sqrt (p a * (1 - p a)) ≤ K * Real.sqrt n :=
              mul_le_of_le_one_right (by positivity) h5
            have h7 := abs_sub_le (occurrences x a : ℝ) (n * p a) (occurrences xs a)
            rw [abs_sub_comm ((n:ℝ) * p a)] at h7
            linarith
        _ = _ := by simp; ring
    have : (E0 x).card < R + 1 := by exact_mod_cast h1
    omega
  obtain ⟨c, h1, h2⟩ := corr_code hw c0 N R hNpos σ (fun x i => xs (τ x i)) E hEcard
  refine ⟨c, h1, fun x hx => ?_⟩
  rw [h2]
  refine (corr_tv hw c0.output N hNpos σ x (fun i => xs (τ x i)) (E x) (fun i hi => by
    rw [hEtyp x hx] at hi
    simpa only [E0, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, not_not] using hi)).trans ?_
  have h3 := hσ ⟨fun i => xs (τ x i), τ x, rfl⟩
  calc _ ≤ 1 / (N:ℝ) * (3 * (4 * lam) * N) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = 12 * lam := by
        rw [one_div, mul_comm, mul_assoc, mul_inv_cancel₀ hNr.ne']; ring

lemma q4_fwd {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] {p : A → ℝ}
    {w : A → B → ℝ} (hp : IsLaw p) (hw : IsStochastic w)
    (hQ : ∀ error : ℝ, 0 < error → error < 1 →
      Tendsto (sizeRate p w error) atTop (nhds (sourceInformationBits p w)))
    {error : ℝ} (he : 0 < error) (he1 : error < 1) {slack : ℝ} (hs : 0 < slack) (width : ℝ) :
    ∃ threshold : ℕ, ∀ n ≥ threshold, 0 < n → ∃ c : DistributionCompressionCode A B n,
      Real.logb 2 (c.size : ℝ) / n ≤ sourceInformationBits p w + slack ∧
      sourceAverageBlockError p w c.output ≤ error ∧
      ∀ x, VarianceTypicalWord p width x → tv (wordChannel w x) (c.output x) ≤ error := by
  set lam := error / 24 with hlam
  have hl0 : 0 < lam := by positivity
  obtain ⟨K, hK1, hK0, hKm⟩ := typ_mass hp width (show 0 < error / 2 by positivity)
  have hl2 := log2_pos
  set la := Real.log (Fintype.card A) with hla
  have hla0 : 0 ≤ la := Real.log_natCast_nonneg _
  have hAc : (0:ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hBc : (1:ℝ) ≤ Fintype.card B := by exact_mod_cast Fintype.card_pos
  set lb := Real.log (Fintype.card B + 1) with hlb
  have hlb0 : 0 ≤ lb := Real.log_nonneg (by linarith)
  set C3 := la / (4 * lam) + 1 with hC3
  have hC30 : 0 < C3 := by positivity
  set η := slack * Real.log 2 / 4 with hη
  have hη0 : 0 < η := by positivity
  have ev1 := (tendsto_order.1 (hQ lam hl0 (by rw [hlam]; linarith))).2
    (sourceInformationBits p w + slack / 4) (by linarith)
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 ev1
  obtain ⟨N2, hN2⟩ := eventually_atTop.1 (log_small lb (2 * K * Fintype.card A) hη0)
  obtain ⟨N3, hN3⟩ := eventually_atTop.1 (log_small C3 1 hη0)
  refine ⟨max (N1 + 1) (max N2 N3), fun n hn hnpos => ?_⟩
  have hn1 : N1 + 1 ≤ n := (le_max_left _ _).trans hn
  have hn2 : N2 ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn3 : N3 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hn' : (0:ℝ) < n := by exact_mod_cast hnpos
  have hn1' : (1:ℝ) ≤ n := by exact_mod_cast hnpos
  have hsq1 : 1 ≤ Real.sqrt n := by rw [Real.one_le_sqrt]; exact hn1'
  have hln : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  obtain ⟨c0, hc1, hc2⟩ := minSize_attained p hw n hl0.le
  have hrate : Real.logb 2 (c0.size : ℝ) ≤ n * (sourceInformationBits p w + slack / 4) := by
    have h1 := hN1 (n - 1) (by omega)
    unfold sizeRate at h1
    have h2 : n - 1 + 1 = n := by omega
    have h3 : ((n - 1 : ℕ) : ℝ) + 1 = n := by exact_mod_cast h2
    rw [h2, h3, div_lt_iff₀ hn', ← hc1] at h1
    linarith
  set N := ⌊n * la / (4 * lam)⌋₊ + 1 with hN
  set R := ⌊2 * K * Real.sqrt n * Fintype.card A⌋₊ with hR
  have hNle : (N:ℝ) ≤ n * C3 := by
    rw [hN]; push_cast
    have h1 := Nat.floor_le (show 0 ≤ n * la / (4 * lam) by positivity)
    have h2 : n * C3 = n * la / (4 * lam) + n := by rw [hC3]; ring
    rw [h2]; linarith
  obtain ⟨c, hc3, hc4⟩ := uniformize hp hw hK0 hl0 c0 hc2 ((hKm n hnpos).trans (by linarith)) N R
    (Nat.succ_pos _) (by
      have h1 := Nat.lt_floor_add_one (n * la / (4 * lam))
      rw [div_lt_iff₀ (by positivity)] at h1
      rw [show (Fintype.card A : ℝ) ^ n = Real.exp (n * la) by
        rw [Real.exp_nat_mul, hla, Real.exp_log hAc], ← Real.exp_add, Real.exp_lt_one_iff]
      rw [hN]; push_cast; linarith)
    (Nat.lt_floor_add_one _)
  have herr : ∀ x, VarianceTypicalWord p K x → tv (wordChannel w x) (c.output x) ≤ error / 2 :=
    fun x hx => (hc4 x hx).trans (by rw [hlam]; linarith)
  refine ⟨c, ?_, ?_, ?_⟩
  · have hNr : (0:ℝ) < N := by positivity
    have hc0r : (0:ℝ) < c0.size := by exact_mod_cast c0.size_pos
    rw [div_le_iff₀ hn', hc3]; push_cast
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul hNr.ne' hc0r.ne', Real.logb_pow]
    have b1 : Real.logb 2 N ≤ n * (slack / 4) := by
      rw [logb_eq, div_le_iff₀ hl2]
      have h1 := Real.log_le_log hNr hNle
      rw [Real.log_mul hn'.ne' hC30.ne'] at h1
      have h2 := Real.log_le_sub_one_of_pos hC30
      have h3 := hN3 n hn3
      have h4 : (Real.log n + C3) * 1 ≤ (Real.log n + C3) * Real.sqrt n :=
        mul_le_mul_of_nonneg_left hsq1 (by positivity)
      have h5 : n * (slack / 4) * Real.log 2 = n * η := by rw [hη]; ring
      rw [h5]; linarith
    have b2 : (R:ℝ) * Real.logb 2 (n * Fintype.card B + 1) ≤ n * (slack / 4) := by
      rw [logb_eq, ← mul_div_assoc, div_le_iff₀ hl2]
      have h1 : Real.log (n * Fintype.card B + 1) ≤ Real.log n + lb := by
        rw [hlb, ← Real.log_mul hn'.ne' (by positivity)]
        exact Real.log_le_log (by positivity) (by linarith)
      have h2 := Nat.floor_le (show 0 ≤ 2 * K * Real.sqrt n * Fintype.card A by positivity)
      have h3 := hN2 n hn2
      have h5 : n * (slack / 4) * Real.log 2 = n * η := by rw [hη]; ring
      rw [h5]
      calc _ ≤ (2 * K * Real.sqrt n * Fintype.card A) * (Real.log n + lb) :=
            mul_le_mul h2 h1 (Real.log_nonneg (by nlinarith)) (by positivity)
        _ = _ := by ring
        _ ≤ _ := h3
    have b3 := mul_pos hs hn'
    linarith
  · unfold sourceAverageBlockError
    have : ∀ x : SourceWord A n, wordMass p x * tv (wordChannel w x) (c.output x) ≤
        wordMass p x * (error / 2) + (if VarianceTypicalWord p K x then 0 else wordMass p x) := by
      intro x
      have h0 := wordMass_nonneg hp x
      split_ifs with h
      · have := mul_le_mul_of_nonneg_left (herr x h) h0; linarith
      · have := mul_le_of_le_one_right h0 (tv_le_one (wordChannel_law hw x) (dcode_output_law c x))
        have : 0 ≤ wordMass p x * (error / 2) := by positivity
        linarith
    refine (Finset.sum_le_sum fun x _ => this x).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, wordMass_sum hp]
    have := hKm n hnpos; linarith
  · intro x hx
    refine (herr x fun a => (hx a).trans ?_).trans (by linarith)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK1 (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)

lemma q4_bwd {A B : Type} [Fintype A] [Fintype B] [Nonempty A] {p : A → ℝ}
    {w : A → B → ℝ} (hp : IsLaw p) (hw : IsStochastic w) {error : ℝ} (he : 0 < error)
    (he1 : error < 1)
    (hQ : ∀ slack : ℝ, 0 < slack → ∃ threshold : ℕ, ∀ n ≥ threshold, 0 < n →
      ∃ c : DistributionCompressionCode A B n,
        Real.logb 2 (c.size : ℝ) / n ≤ sourceInformationBits p w + slack ∧
        sourceAverageBlockError p w c.output ≤ error) :
    Tendsto (sizeRate p w error) atTop (nhds (sourceInformationBits p w)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [liminf_lower hp hw he he1
      (show 0 < (sourceInformationBits p w - a) / 2 by linarith)] with n hn
    linarith
  · intro a ha
    obtain ⟨N, hN⟩ := hQ ((a - sourceInformationBits p w) / 2) (by linarith)
    filter_upwards [eventually_ge_atTop N] with n hn
    obtain ⟨c, h1, h2⟩ := hN (n + 1) (by omega) n.succ_pos
    have h3 := sizeRate_le p hw he.le n c h2
    push_cast at h1
    linarith

end P38

open QAlgorithms.Papers.Independent.Support50.P38
open scoped BigOperators Matrix ComplexConjugate
open Filter
open QAlgorithms.Papers.Independent.Information100.P56 (IsLaw)
open QAlgorithms.Papers.Independent.Frontier30.P12 (IsStochastic)
open QAlgorithms.Papers.Independent.Information100.P27 (shannon labelInformation)
attribute [local instance] Classical.propDecidable

theorem solution : QuestionFour ↔ QuestionFourPrime := by
  constructor
  · intro h a b ha hb p w hp hw error he he1 slack hs width _
    haveI : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
    haveI : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
    obtain ⟨t, ht⟩ := P38.q4_fwd hp hw (h a b ha hb p w hp hw) he he1 hs width
    refine ⟨t, fun n hn hn0 => ?_⟩
    obtain ⟨c, c1, c2, c3⟩ := ht n hn hn0
    refine ⟨c, c1, c2, fun x hx => c3 x ?_⟩
    convert hx
  · intro h a b ha hb p w hp hw error he he1
    haveI : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
    refine P38.q4_bwd hp hw he he1 fun slack hs => ?_
    obtain ⟨t, ht⟩ := h a b ha hb p w hp hw error he he1 slack hs 1 one_pos
    refine ⟨t, fun n hn hn0 => ?_⟩
    obtain ⟨c, c1, c2, _⟩ := ht n hn hn0
    exact ⟨c, c1, c2⟩

end
