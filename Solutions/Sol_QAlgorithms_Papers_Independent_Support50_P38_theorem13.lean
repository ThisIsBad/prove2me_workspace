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

lemma shannon_nonneg {Y : Type} [Fintype Y] {q : Y → ℝ} (hq : IsLaw q) : 0 ≤ shannon q := by
  have h : 0 ≤ shannon q * Real.log 2 := by
    rw [shannon_log]
    refine Finset.sum_nonneg fun i _ => mul_nonneg (hq.1 i) ?_
    have : q i ≤ 1 := by rw [← hq.2]; exact Finset.single_le_sum (fun j _ => hq.1 j) (Finset.mem_univ i)
    have := Real.log_nonpos (hq.1 i) this; linarith
  exact nonneg_of_mul_nonneg_left h log2_pos

lemma condEnt_nonneg {A B : Type} [Fintype A] [Fintype B] {p : A → ℝ} {w : A → B → ℝ}
    (hp : IsLaw p) (hw : IsStochastic w) : 0 ≤ sourceConditionalEntropyBits p w :=
  Finset.sum_nonneg fun a _ => mul_nonneg (hp.1 a) (shannon_nonneg (hw a))

lemma occ_sum {A : Type} [Fintype A] [DecidableEq A] {n : ℕ} (x : SourceWord A n) (g : A → ℝ) :
    ∑ i, g (x i) = ∑ a, (occurrences x a : ℝ) * g a := by
  unfold occurrences
  simp_rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

lemma typ_pos {A : Type} [Fintype A] [DecidableEq A] {n : ℕ} {p : A → ℝ} (hp : IsLaw p)
    {width : ℝ} {x : SourceWord A n} (hx : VarianceTypicalWord p width x) (i : Fin n) :
    0 < p (x i) := by
  refine (hp.1 _).lt_of_ne' fun h => ?_
  have h1 := hx (x i)
  rw [h] at h1
  simp only [mul_zero, sub_zero, zero_mul, Real.sqrt_zero, Nat.abs_cast] at h1
  have : 0 < occurrences x (x i) := Finset.card_pos.2 ⟨i, by simp⟩
  have : (0:ℝ) < occurrences x (x i) := by exact_mod_cast this
  linarith

lemma typ_sum {A : Type} [Fintype A] [DecidableEq A] {n : ℕ} {p : A → ℝ} (hp : IsLaw p)
    {width : ℝ} (hd : 0 < width) {x : SourceWord A n} (hx : VarianceTypicalWord p width x)
    {g : A → ℝ} {Λ : ℝ} (hΛ : 0 < Λ) (hg : ∀ a, 0 < p a → |g a| ≤ Λ) :
    ∑ i, g (x i) ≤ n * ∑ a, p a * g a + width * Λ * Fintype.card A * Real.sqrt n := by
  rw [occ_sum]
  have : ∀ a, (occurrences x a : ℝ) * g a ≤ n * (p a * g a) + width * Λ * Real.sqrt n := by
    intro a
    have h1 := hx a
    have h3 : 0 ≤ width * Real.sqrt n := by positivity
    rcases (hp.1 a).eq_or_lt with h0 | h0
    · rw [← h0] at h1 ⊢
      simp only [mul_zero, sub_zero, zero_mul, Real.sqrt_zero, abs_nonpos_iff] at h1
      rw [h1]; simp; positivity
    · have h2 : Real.sqrt (p a * (1 - p a)) ≤ 1 := by
        rw [Real.sqrt_le_one]
        nlinarith [sq_nonneg (p a - 1/2)]
      have h4 : |((occurrences x a : ℝ) - n * p a) * g a| ≤ width * Real.sqrt n * Λ := by
        rw [abs_mul]
        exact mul_le_mul (h1.trans (mul_le_of_le_one_right h3 h2)) (hg a h0) (abs_nonneg _) h3
      have := le_abs_self (((occurrences x a : ℝ) - n * p a) * g a)
      nlinarith
  calc _ ≤ ∑ a, (n * (p a * g a) + width * Λ * Real.sqrt n) := Finset.sum_le_sum fun a _ => this a
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp; ring

lemma exists_ceil {r : ℝ} (hr : 1 ≤ r) : ∃ N : ℕ, 0 < N ∧ r ≤ N ∧ Real.log N ≤ Real.log 2 + Real.log r := by
  refine ⟨⌈r⌉₊, Nat.ceil_pos.2 (by linarith), Nat.le_ceil r, ?_⟩
  rw [← Real.log_mul (by norm_num) (by linarith)]
  have h1 := Nat.ceil_lt_add_one (show 0 ≤ r by linarith)
  have h2 := Nat.le_ceil r
  exact Real.log_le_log (by linarith) (by linarith)

lemma card_pow_exp (A : Type) [Fintype A] [Nonempty A] (n : ℕ) :
    (Fintype.card A : ℝ) ^ n = Real.exp (n * Real.log (Fintype.card A)) := by
  have : (0:ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  rw [Real.exp_nat_mul, Real.exp_log this]

lemma info_nonneg {A B : Type} [Fintype A] [Fintype B] {p : A → ℝ} {w : A → B → ℝ}
    (hp : IsLaw p) (hw : IsStochastic w) : 0 ≤ sourceInformationBits p w * Real.log 2 := by
  have h1 : -(sourceInformationBits p w * Real.log 2) ≤ 0 := by
    rw [← sum_p_Dl hp hw, ← Finset.sum_neg_distrib]
    have h2 : ∀ a, -(p a * Dl p w a) ≤ ∑ b, (p a * sourceOutputMarginal p w b - p a * w a b) := by
      intro a
      unfold Dl
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun b _ => ?_
      have hQ0 := (marginal_law hp hw).1 b
      rcases (hp.1 a).eq_or_lt with h0 | h0
      · simp [← h0]
      rcases ((hw a).1 b).eq_or_lt with h1 | h1
      · simp [← h1]; exact mul_nonneg h0.le hQ0
      have hQ := marg_pos hp hw h0 h1
      have h3 := Real.log_le_sub_one_of_pos (div_pos hQ h1)
      rw [← inv_div, Real.log_inv]
      have h4 := mul_le_mul_of_nonneg_left h3 (mul_pos h0 h1).le
      have h5 : p a * w a b * (sourceOutputMarginal p w b / w a b - 1) =
        p a * sourceOutputMarginal p w b - p a * w a b := by field_simp
      linarith
    refine (Finset.sum_le_sum fun a _ => h2 a).trans (le_of_eq ?_)
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, (marginal_law hp hw).2, (hw _).2]
    simp
  linarith

lemma cond_num {n S M la lb Hc I H E1 T U V m0 ε : ℝ} (hla : 0 ≤ n * la) (hlb : 0 ≤ n * lb)
    (hHc : 0 ≤ n * Hc) (hU0 : 0 ≤ U) (hU : U = E1 + T) (hIH : H = I + Hc)
    (hV : V = 2 + n * Hc + U + n * la + n * lb) (hε0 : 0 < ε) (hm0 : m0 = 4 / ε ^ 2 * V)
    (hm00 : 0 < m0) (hS0 : 0 < S) (hS1 : Real.exp (n * Hc + U) ≤ S)
    (hS2 : Real.log S ≤ Real.log 2 + Real.log (Real.exp (n * Hc + U)))
    (hM1 : Real.exp (n * I + U) * m0 ≤ M) :
    S * Real.exp (n * la) * Real.exp (-(ε ^ 2 * (M / Real.exp ((n * I + E1) + T)))) +
      Real.exp (n * lb) * Real.exp (-(ε ^ 2 / 4 * (S * M * Real.exp (-((n * H + E1) + T))))) < 1 := by
  have q1 : m0 ≤ M / Real.exp ((n * I + E1) + T) := by
    rw [le_div_iff₀ (Real.exp_pos _), mul_comm, add_assoc, ← hU]; exact hM1
  have q2 : m0 ≤ S * M * Real.exp (-((n * H + E1) + T)) := by
    calc m0 ≤ Real.exp U * m0 := by
          exact le_mul_of_one_le_left hm00.le (Real.one_le_exp hU0)
      _ = Real.exp (n * Hc + U) * (Real.exp (n * I + U) * m0) * Real.exp (-((n * H + E1) + T)) := by
          rw [show Real.exp (n * Hc + U) * (Real.exp (n * I + U) * m0) *
            Real.exp (-((n * H + E1) + T)) = (Real.exp (n * Hc + U) * Real.exp (n * I + U) *
            Real.exp (-((n * H + E1) + T))) * m0 by ring, ← Real.exp_add, ← Real.exp_add]
          congr 2; rw [hIH, hU]; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact mul_le_mul hS1 hM1 (by positivity) hS0.le
  have q3 : ε ^ 2 * m0 = 4 * V := by rw [hm0]; field_simp
  have hS3 : S ≤ 2 * Real.exp (n * Hc + U) := by
    rw [← Real.log_mul (by norm_num) (Real.exp_pos _).ne'] at hS2
    exact (Real.log_le_log_iff hS0 (by positivity)).1 hS2
  have q4 : S * Real.exp (n * la) * Real.exp (-(ε ^ 2 * (M / Real.exp ((n * I + E1) + T)))) ≤
      2 * Real.exp (-2) := by
    calc _ ≤ 2 * Real.exp (n * Hc + U) * Real.exp (n * la) * Real.exp (-(4 * V)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hS3 (Real.exp_pos _).le)
            (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
          rw [← q3]
          have := mul_le_mul_of_nonneg_left q1 (sq_nonneg ε); linarith
      _ = 2 * Real.exp ((n * Hc + U) + n * la - 4 * V) := by
          rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
          have := hHc
          have := hla
          have := hlb
          rw [hV]; linarith
  have q5 : Real.exp (n * lb) * Real.exp (-(ε ^ 2 / 4 * (S * M * Real.exp (-((n * H + E1) + T))))) ≤
      Real.exp (-2) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.2
    have h1 := mul_le_mul_of_nonneg_left q2 (show 0 ≤ ε ^ 2 / 4 by positivity)
    have h2 : ε ^ 2 / 4 * m0 = V := by linarith
    have := hHc
    have := hla
    rw [h2] at h1
    linarith
  have q6 : Real.exp (-2) < 1 / 3 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    have := Real.add_one_lt_exp (show (2:ℝ) ≠ 0 by norm_num); norm_num; linarith
  linarith

/-- main simulation theorem -/
lemma main_sim {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Nonempty A] [Nonempty B] {p : A → ℝ} {w : A → B → ℝ}
    (hp : IsLaw p) (hw : IsStochastic w) {width : ℝ} (hd : 0 < width) :
    ∃ K : ℝ, 0 < K ∧ ∀ lam : ℝ, 0 < lam → lam ≤ 1 / 2 → ∀ n : ℕ, 0 < n →
      ∃ c : SharedCode A B n, c.Uniform ∧ c.PassiveFeedback ∧
        Real.logb 2 (c.size : ℝ) ≤
          n * sourceInformationBits p w + K * (-Real.logb 2 lam) * Real.sqrt n ∧
        Real.logb 2 (c.seeds : ℝ) ≤
          n * sourceConditionalEntropyBits p w + K * (-Real.logb 2 lam) * Real.sqrt n ∧
        sourceAverageBlockError p w c.output ≤ lam ∧
        ∀ x, VarianceTypicalWord p width x → tv (wordChannel w x) (c.output x) ≤ lam := by
  obtain ⟨Λ, hΛ, hb⟩ := exists_logBd p w
  have hl2 := log2_pos
  have hl2' : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9; linarith
  set Hc := sourceConditionalEntropyBits p w * Real.log 2 with hHc
  have hHc0 : 0 ≤ Hc := mul_nonneg (condEnt_nonneg hp hw) hl2.le
  set I := sourceInformationBits p w * Real.log 2 with hI
  set H := shannon (sourceOutputMarginal p w) * Real.log 2 with hH
  have hIH : H = I + Hc := by rw [hH, hI, hHc]; unfold sourceInformationBits; ring
  set la := Real.log (Fintype.card A) with hla
  set lb := Real.log (Fintype.card B) with hlb
  have hla0 : 0 ≤ la := Real.log_natCast_nonneg _
  have hlb0 : 0 ≤ lb := Real.log_natCast_nonneg _
  set W := width * Λ * Fintype.card A with hW
  have hW0 : 0 ≤ W := by positivity
  set C1 := 2 + Hc + la + lb + 4 * Λ + W with hC1
  have hC1pos : 0 < C1 := by positivity
  set K' := 24 * Λ + W + 25 + C1 with hK'
  have hDb : ∀ a, 0 < p a → |Dl p w a| ≤ Λ := fun a ha =>
    abs_mean (hw a) fun b hb' => (hb a b ha hb').1
  have hhb : ∀ a, 0 < p a → |P38.hl p w a| ≤ Λ := fun a ha =>
    abs_mean (hw a) (g := fun b => -Real.log (sourceOutputMarginal p w b))
      fun b hb' => by rw [abs_neg]; exact (hb a b ha hb').2
  refine ⟨K' / Real.log 2, by positivity, fun lam hl hl1 n hn => ?_⟩
  set l := -Real.logb 2 lam with hldef
  have hlog : Real.log lam = -(l * Real.log 2) := by rw [hldef, logb_eq]; field_simp
  have hl1' : 1 ≤ l := by
    have h1 := Real.log_le_log hl hl1
    rw [one_div, Real.log_inv, hlog] at h1
    have h2 : 1 * Real.log 2 ≤ l * Real.log 2 := by linarith
    exact le_of_mul_le_mul_right h2 hl2
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  set r := Real.sqrt n with hr
  have hr1 : 1 ≤ r := by rw [hr, Real.one_le_sqrt]; exact hn1
  have hrn : r * r = n := Real.mul_self_sqrt hn'.le
  have hrn' : r ≤ n := by rw [← hrn]; exact le_mul_of_one_le_left (by linarith) hr1
  have hll0 : 0 ≤ l * Real.log 2 := by positivity
  have hll1 : l * Real.log 2 ≤ l := mul_le_of_le_one_right (by linarith) hl2'
  set s := 1 + Real.log (16 / lam) with hs
  have hs' : s = 1 + 4 * Real.log 2 + l * Real.log 2 := by
    rw [hs, Real.log_div (by norm_num) hl.ne', hlog, show (16:ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    push_cast; ring
  have hs1 : 1 ≤ s := by rw [hs']; linarith
  have hs5 : s ≤ 6 * l := by rw [hs']; linarith
  have hexp : Real.exp (1 - s) = lam / 16 := by
    rw [hs, show 1 - (1 + Real.log (16 / lam)) = -Real.log (16 / lam) by ring, Real.exp_neg,
      Real.exp_log (by positivity)]; field_simp
  set ε := lam / 12 with hε
  have hε0 : 0 < ε := by positivity
  set T := 2 * Λ * r * s with hT
  set E1 := T + W * r with hE1
  set U := E1 + T with hU
  have hT0 : 0 ≤ T := by positivity
  have hU0 : 0 ≤ U := by positivity
  set V := 2 + n * Hc + U + n * la + n * lb with hV
  have hV0 : 0 < V := by positivity
  set m0 := 4 / ε ^ 2 * V with hm0
  have hm0pos : 0 < m0 := by positivity
  have hε1 : ε ^ 2 ≤ 1 := by
    have : ε ≤ 1 := by rw [hε]; linarith
    nlinarith
  have hI0 : 0 ≤ I + Hc := by
    rw [← hIH]; exact mul_nonneg (shannon_nonneg (marginal_law hp hw)) hl2.le
  -- information is nonnegative after all: avoided by using max
  obtain ⟨S, hSpos, hS1, hS2⟩ := exists_ceil (r := Real.exp (n * Hc + U))
    (Real.one_le_exp (by positivity))
  have hm1 : 1 ≤ m0 := by
    rw [hm0]
    have h1 : 1 ≤ 4 / ε ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
    have h2 : 1 ≤ V := by
      have : 0 ≤ n * Hc + U + n * la + n * lb := by positivity
      rw [hV]; linarith
    exact one_le_mul_of_one_le_of_one_le h1 h2
  have hIn : 0 ≤ I := info_nonneg hp hw
  obtain ⟨M, hMpos, hM1, hM2⟩ := exists_ceil (r := Real.exp (n * I + U) * m0) (by
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (show 0 ≤ n * I + U by positivity)) hm1)
  have hcond : S * (Fintype.card A : ℝ) ^ n *
        Real.exp (-(ε ^ 2 * (M / Real.exp ((n * I + E1) + 2 * Λ * Real.sqrt n * s)))) +
      (Fintype.card B : ℝ) ^ n *
        Real.exp (-(ε ^ 2 / 4 * (S * M * Real.exp (-((n * H + E1) + 2 * Λ * Real.sqrt n * s))))) < 1 := by
    rw [card_pow_exp, card_pow_exp, ← hla, ← hlb, ← hr, ← hT]
    exact cond_num (by positivity) (by positivity) (by positivity) hU0 hU hIH hV hε0 hm0 hm0pos
      (by exact_mod_cast hSpos) hS1 hS2 hM1
  obtain ⟨c, hcM, hcS, hU1, hF, hc⟩ := sim hp hw hn hΛ hb (n * I + E1) (n * H + E1) s ε hε0
    (by rw [hε]; linarith) S M hSpos hMpos hcond
  have herr : 3 * ε + 2 * Real.exp (1 - s) ≤ lam / 2 := by rw [hexp, hε]; linarith
  have hlogz : ∀ X : ℝ, X ≤ K' * (l * r) → X / Real.log 2 ≤ K' / Real.log 2 * l * r := by
    intro X hX
    rw [div_le_iff₀ hl2]
    have : K' / Real.log 2 * l * r * Real.log 2 = K' * (l * r) := by field_simp
    rw [this]; exact hX
  have hz1 : 1 ≤ l * r := one_le_mul_of_one_le_of_one_le hl1' hr1
  have hzr : r ≤ l * r := le_mul_of_one_le_left (by linarith) hl1'
  have hzl : l ≤ l * r := le_mul_of_one_le_right (by linarith) hr1
  have hzC : 0 < C1 * (l * r) := mul_pos hC1pos (by linarith)
  have hUz : U ≤ (24 * Λ + W) * (l * r) := by
    have h1 : T ≤ 12 * Λ * (l * r) := by
      rw [hT]
      have := mul_le_mul_of_nonneg_left hs5 (show 0 ≤ 2 * Λ * r by positivity); linarith
    have h2 := mul_le_mul_of_nonneg_left hzr hW0
    rw [hU, hE1]; linarith
  have hlogm : Real.log m0 ≤ (21 + C1) * (l * r) := by
    have hVb : V ≤ C1 * (n * s) := by
      have h1 : (n:ℝ) ≤ n * s := le_mul_of_one_le_right hn'.le hs1
      have h2 : r * s ≤ n * s := mul_le_mul_of_nonneg_right hrn' (by linarith)
      have h3 : r ≤ n * s := by linarith
      have h4 : (1:ℝ) ≤ n * s := by linarith
      have a1 := mul_le_mul_of_nonneg_left h1 hHc0
      have a2 := mul_le_mul_of_nonneg_left h1 hla0
      have a3 := mul_le_mul_of_nonneg_left h1 hlb0
      have a4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 * Λ by positivity)
      have a5 := mul_le_mul_of_nonneg_left h3 hW0
      rw [hV, hU, hE1, hT, hC1]; linarith
    have hVl : Real.log V ≤ C1 + 2 * r + 6 * l := by
      have h1 := Real.log_le_log hV0 hVb
      rw [Real.log_mul hC1pos.ne' (by positivity), Real.log_mul hn'.ne' (by positivity)] at h1
      have h2 := Real.log_le_sub_one_of_pos hC1pos
      have h3 := Real.log_le_sub_one_of_pos (show 0 < s by linarith)
      have h4 : Real.log n = 2 * Real.log r := by
        rw [← hrn, Real.log_mul (by positivity) (by positivity)]; ring
      have h5 := Real.log_le_sub_one_of_pos (show 0 < r by linarith)
      linarith
    have h1 : Real.log (4 / ε ^ 2) ≤ 2 + 8 + 2 * l := by
      rw [Real.log_div (by norm_num) (by positivity), Real.log_pow, hε,
        Real.log_div hl.ne' (by norm_num), hlog, show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      have h2 : Real.log 12 ≤ 4 * Real.log 2 := by
        have := Real.log_le_log (show (0:ℝ) < 12 by norm_num) (show (12:ℝ) ≤ 2 ^ 4 by norm_num)
        rw [Real.log_pow] at this; exact_mod_cast this
      push_cast
      linarith
    rw [hm0, Real.log_mul (by positivity) hV0.ne']
    have := mul_le_mul_of_nonneg_left hz1 hC1pos.le
    linarith
  refine ⟨c, hU1, hF, ?_, ?_, ?_, ?_⟩
  · rw [hcM]
    rw [Real.log_mul (Real.exp_pos _).ne' hm0pos.ne', Real.log_exp] at hM2
    have h1 := hlogz (Real.log M - n * I) (by rw [hK']; linarith)
    rw [logb_eq]
    have h2 : Real.log M / Real.log 2 = n * sourceInformationBits p w +
        (Real.log M - n * I) / Real.log 2 := by rw [hI]; field_simp; ring
    rw [h2]; linarith
  · rw [hcS]
    rw [Real.log_exp] at hS2
    have h1 := hlogz (Real.log S - n * Hc) (by rw [hK']; linarith)
    rw [logb_eq]
    have h2 : Real.log S / Real.log 2 = n * sourceConditionalEntropyBits p w +
        (Real.log S - n * Hc) / Real.log 2 := by rw [hHc]; field_simp; ring
    rw [h2]; linarith
  · have t1 := tail_p hn hp hΛ hDb s
    have t2 := tail_p hn hp hΛ hhb s
    rw [sum_p_Dl hp hw, ← hI, ← hr, ← hT, hexp] at t1
    rw [sum_p_hl, ← hH, ← hr, ← hT, hexp] at t2
    have : ∀ x : SourceWord A n, wordMass p x * tv (wordChannel w x) (c.output x) ≤
        wordMass p x * (lam / 2) + (if n * I + T ≤ ∑ i, Dl p w (x i) then wordMass p x else 0) +
        (if n * H + T ≤ ∑ i, P38.hl p w (x i) then wordMass p x else 0) := by
      intro x
      have h0 := wordMass_nonneg hp x
      have h1 := tv_le_one (wordChannel_law hw x) (output_law c x)
      have h2 : wordMass p x * tv (wordChannel w x) (c.output x) ≤ wordMass p x :=
        mul_le_of_le_one_right h0 h1
      have h3 : 0 ≤ wordMass p x * (lam / 2) := by positivity
      split_ifs with g1 g2 g2
      · linarith
      · linarith
      · linarith
      · rcases h0.eq_or_lt with h4 | h4
        · simp [← h4]
        have hx : ∀ i, 0 < p (x i) := fun i =>
          (hp.1 _).lt_of_ne' fun h => h4.ne' (Finset.prod_eq_zero (Finset.mem_univ i) h)
        push Not at g1 g2
        have hWr : 0 ≤ W * r := by positivity
        have := hc x hx (by rw [hE1]; linarith) (by rw [hE1]; linarith)
        have := mul_le_mul_of_nonneg_left (this.trans herr) h0
        linarith
    refine (Finset.sum_le_sum fun x _ => this x).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, wordMass_sum hp]
    linarith
  · intro x hx
    have h1 := typ_sum hp hd hx hΛ hDb
    have h2 := typ_sum hp hd hx hΛ hhb
    rw [sum_p_Dl hp hw, ← hI, ← hr, ← hW] at h1
    rw [sum_p_hl, ← hH, ← hr, ← hW] at h2
    have := hc x (typ_pos hp hx) (by rw [hE1]; linarith) (by rw [hE1]; linarith)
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

lemma variance {S : Type} [Fintype S] {q v : S → ℝ} (hq : IsLaw q) (hv0 : ∀ s, 0 ≤ v s)
    (hv1 : ∀ s, v s ≤ 1) {N : ℕ} (hN : 0 < N) :
    ∑ σ : Fin N → S, (∏ j, q (σ j)) * ((∑ j, v (σ j)) / N - ∑ s, q s * v s) ^ 2 ≤ 1 / N := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  set m := ∑ s, q s * v s with hm
  set u : S → ℝ := fun s => v s - m with hu
  have hu0 : ∑ s, q s * u s = 0 := by
    simp only [hu, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq.2]
    rw [hm]; ring
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun s _ => mul_nonneg (hq.1 s) (hv0 s)
  have hm1 : m ≤ 1 := by
    rw [← hq.2]; exact Finset.sum_le_sum fun s _ => mul_le_of_le_one_right (hq.1 s) (hv1 s)
  have hu1 : ∀ s, u s * u s ≤ 1 := by
    intro s; have := hv0 s; have := hv1 s; simp only [hu]; nlinarith
  have h1 : ∀ σ : Fin N → S, (∏ j, q (σ j)) * ((∑ j, v (σ j)) / N - m) ^ 2 =
      ∑ j, ∑ k, (1 / (N:ℝ) ^ 2) * ((∏ j, q (σ j)) * (u (σ j) * u (σ k))) := by
    intro σ
    have : (∑ j, v (σ j)) / N - m = (∑ j, u (σ j)) / N := by
      simp only [hu, Finset.sum_sub_distrib]; simp; field_simp
    rw [this, div_pow, sq (∑ j, u (σ j)), Finset.sum_mul_sum]
    simp_rw [← Finset.mul_sum]; ring
  have h2 : ∀ j k : Fin N, ∑ σ : Fin N → S, (∏ i, q (σ i)) * (u (σ j) * u (σ k)) ≤
      if j = k then 1 else 0 := by
    intro j k
    have h3 : ∀ σ : Fin N → S, (∏ i, q (σ i)) * (u (σ j) * u (σ k)) =
        ∏ i, (q (σ i) * ((if i = j then u (σ i) else 1) * (if i = k then u (σ i) else 1))) := by
      intro σ; rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]; simp
    simp_rw [h3]
    rw [sum_fun (fun (i : Fin N) s =>
      q s * ((if i = j then u s else 1) * (if i = k then u s else 1)))]
    split_ifs with hjk
    · subst hjk
      refine Finset.prod_le_one (fun i _ => ?_) (fun i _ => ?_)
      · refine Finset.sum_nonneg fun s _ => mul_nonneg (hq.1 s) ?_
        split_ifs; exacts [mul_self_nonneg _, by norm_num]
      · refine le_trans (Finset.sum_le_sum fun s _ => mul_le_of_le_one_right (hq.1 s) ?_) hq.2.le
        split_ifs; exacts [hu1 s, by norm_num]
    · refine le_of_eq (Finset.prod_eq_zero (Finset.mem_univ j) ?_)
      simp [hjk, hu0]
  simp_rw [h1]
  rw [Finset.sum_comm]
  calc _ = ∑ j : Fin N, ∑ k : Fin N, (1 / (N:ℝ) ^ 2) *
        ∑ σ : Fin N → S, (∏ i, q (σ i)) * (u (σ j) * u (σ k)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
    _ ≤ ∑ j : Fin N, ∑ k : Fin N, (1 / (N:ℝ) ^ 2) * (if j = k then 1 else 0) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (h2 j k) (by positivity)
    _ = _ := by simp; field_simp

lemma abs_dev {S : Type} [Fintype S] {q v : S → ℝ} (hq : IsLaw q) (hv0 : ∀ s, 0 ≤ v s)
    (hv1 : ∀ s, v s ≤ 1) {N : ℕ} (hN : 0 < N) {τ : ℝ} (hτ : 0 < τ) (hNτ : 1 / τ ^ 2 ≤ N) :
    ∑ σ : Fin N → S, (∏ j, q (σ j)) * |(∑ s, q s * v s) - (∑ j, v (σ j)) / N| ≤ τ := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have h := variance hq hv0 hv1 hN
  have h1 : ∀ z : ℝ, |z| ≤ τ / 2 + z ^ 2 / (2 * τ) := by
    intro z
    rw [← sq_abs, ← sub_nonneg]
    have : τ / 2 + |z| ^ 2 / (2 * τ) - |z| = (|z| - τ) ^ 2 / (2 * τ) := by field_simp; ring
    rw [this]; positivity
  have hP1 : ∑ σ : Fin N → S, ∏ j, q (σ j) = 1 := by
    rw [sum_fun (fun _ s => q s)]; simp [hq.2]
  calc _ ≤ ∑ σ : Fin N → S, ((∏ j, q (σ j)) * (τ / 2) +
        ((∏ j, q (σ j)) * ((∑ j, v (σ j)) / N - ∑ s, q s * v s) ^ 2) / (2 * τ)) := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [abs_sub_comm, mul_div_assoc, ← mul_add]
        exact mul_le_mul_of_nonneg_left (h1 _) (Finset.prod_nonneg fun j _ => hq.1 _)
    _ ≤ τ / 2 + 1 / N / (2 * τ) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hP1, one_mul, ← Finset.sum_div]
        have := div_le_div_of_nonneg_right h (show 0 ≤ 2 * τ by positivity)
        linarith
    _ ≤ τ := by
        have : 1 / (N:ℝ) ≤ τ ^ 2 := by
          rw [div_le_iff₀ (by positivity)] at hNτ ⊢; linarith
        have := div_le_div_of_nonneg_right this (show 0 ≤ 2 * τ by positivity)
        have h3 : τ ^ 2 / (2 * τ) = τ / 2 := by field_simp
        linarith

lemma posMarg_word {A B : Type} [Fintype B] [DecidableEq B] {n : ℕ} {w : A → B → ℝ}
    (hw : IsStochastic w) (x : SourceWord A n) (i : Fin n) (b : B) :
    positionMarginal (wordChannel w x) i b = w (x i) b := by
  unfold positionMarginal wordChannel
  have : ∀ y : SourceWord B n, (if y i = b then ∏ j, w (x j) (y j) else 0) =
      ∏ j, (w (x j) (y j) * if j = i then (if y j = b then 1 else 0) else 1) := by
    intro y; rw [Finset.prod_mul_distrib]; simp
  simp_rw [this]
  rw [sum_words (fun j c => w (x j) c * if j = i then (if c = b then 1 else 0) else 1),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  rw [Finset.prod_eq_one]
  · simp
  · intro j hj
    simp [Finset.ne_of_mem_erase hj, (hw _).2]

lemma posMarg_tv {B : Type} [Fintype B] [DecidableEq B] {n : ℕ} (u v : SourceWord B n → ℝ)
    (i : Fin n) : tv (positionMarginal u i) (positionMarginal v i) ≤ tv u v := by
  unfold tv positionMarginal
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  calc _ ≤ ∑ b, ∑ y : SourceWord B n, if y i = b then |u y - v y| else 0 := by
        refine Finset.sum_le_sum fun b _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
        split_ifs <;> simp
    _ = _ := by rw [Finset.sum_comm]; simp

lemma tv_triangle {A : Type} [Fintype A] (p q r : A → ℝ) : tv p r ≤ tv p q + tv q r := by
  unfold tv
  rw [← add_div, ← Finset.sum_add_distrib]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => abs_sub_le _ _ _) (by norm_num)

lemma th13 {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    [Nonempty A] [Nonempty B] (p : A → ℝ) (w : A → B → ℝ)
    (hp : IsLaw p) (hw : IsStochastic w) (error : ℝ) (he : 0 < error) :
    ∃ k : ℝ, 0 < k ∧ ∃ threshold : ℕ, ∀ n ≥ threshold, 0 < n →
      ∃ c : DistributionCompressionCode A B n,
        Real.logb 2 (c.size : ℝ) ≤ n * sourceInformationBits p w + k * Real.sqrt n ∧
        letterError p w c ≤ error := by
  obtain ⟨K, hK, hmain⟩ := main_sim hp hw one_pos
  set lam := min (error / 2) (1 / 2) with hlam
  have hl0 : 0 < lam := lt_min (by positivity) (by norm_num)
  have hl1 : lam ≤ 1 / 2 := min_le_right _ _
  have hl2 : lam ≤ error / 2 := min_le_left _ _
  have hBpos : (0:ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  set τ := error / Fintype.card B with hτ
  have hτ0 : 0 < τ := by positivity
  obtain ⟨N0, hN0⟩ := exists_nat_gt (1 / τ ^ 2)
  have hNpos : 0 < N0 := by
    have : (0:ℝ) < N0 := lt_trans (by positivity) hN0
    exact_mod_cast this
  have hNr : (0:ℝ) < N0 := by exact_mod_cast hNpos
  have hell : 0 < -Real.logb 2 lam := by
    rw [logb_eq, neg_pos]
    exact div_neg_of_neg_of_pos (Real.log_neg hl0 (by linarith)) log2_pos
  have hlN : 0 ≤ Real.logb 2 N0 := div_nonneg (Real.log_natCast_nonneg _) log2_pos.le
  refine ⟨K * (-Real.logb 2 lam) + Real.logb 2 N0, by positivity, 0, fun n _ hn => ?_⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hsq1 : 1 ≤ Real.sqrt n := by rw [Real.one_le_sqrt]; exact_mod_cast hn
  obtain ⟨c, _, _, hsize, _, hav, _⟩ := hmain lam hl0 hl1 n hn
  set o : Fin c.seeds → SourceWord A n → SourceWord B n → ℝ := fun s x y =>
    ∑ m, c.enc s x m * c.dec s m y with ho
  have ho0 : ∀ s x y, 0 ≤ o s x y := fun s x y => Finset.sum_nonneg fun m _ =>
    mul_nonneg ((c.enc_law s x).1 m) ((c.dec_law s m).1 y)
  have ho1 : ∀ s x, ∑ y, o s x y = 1 := by
    intro s x; simp only [ho]; rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, (c.dec_law s _).2, mul_one]; exact (c.enc_law s x).2
  set g : SourceWord A n → Fin n → B → Fin c.seeds → ℝ := fun x i b s =>
    positionMarginal (o s x) i b with hg
  have hg0 : ∀ x i b s, 0 ≤ g x i b s := fun x i b s => Finset.sum_nonneg fun y _ => by
    split_ifs; exacts [ho0 s x y, le_rfl]
  have hg1 : ∀ x i b s, g x i b s ≤ 1 := by
    intro x i b s; rw [← ho1 s x]
    exact Finset.sum_le_sum fun y _ => by split_ifs; exacts [le_rfl, ho0 s x y]
  have hgavg : ∀ x i b, positionMarginal (c.output x) i b = ∑ s, c.seed s * g x i b s := by
    intro x i b
    simp only [hg, positionMarginal, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs
    · rfl
    · simp
  set P : (Fin N0 → Fin c.seeds) → ℝ := fun σ => ∏ j, c.seed (σ j) with hP
  have hP0 : ∀ σ, 0 ≤ P σ := fun σ => Finset.prod_nonneg fun j _ => c.seed_law.1 _
  have hP1 : ∑ σ, P σ = 1 := by
    simp only [hP]; rw [sum_fun (fun _ s => c.seed s)]; simp [c.seed_law.2]
  set F : (Fin N0 → Fin c.seeds) → ℝ := fun σ => ∑ x, wordMass p x *
    ((∑ i : Fin n, (∑ b, |positionMarginal (c.output x) i b - (∑ j, g x i b (σ j)) / N0|) / 2) / n)
    with hF
  have hFavg : ∑ σ, P σ * F σ ≤ error / 2 := by
    calc _ = ∑ x, wordMass p x * ((∑ i : Fin n, (∑ b, ∑ σ, P σ *
          |positionMarginal (c.output x) i b - (∑ j, g x i b (σ j)) / N0|) / 2) / n) := by
          simp only [hF, Finset.mul_sum, Finset.sum_div]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          refine Finset.sum_congr rfl fun σ _ => ?_
          ring
      _ ≤ ∑ x, wordMass p x * ((∑ i : Fin n, (∑ b : B, τ) / 2) / n) := by
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (wordMass_nonneg hp x)
          refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_) hn'.le
          refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun b _ => ?_) (by norm_num)
          simp only [hP, hgavg]
          exact abs_dev c.seed_law (hg0 x i b) (hg1 x i b) hNpos hτ0 hN0.le
      _ = error / 2 := by
          rw [← Finset.sum_mul, wordMass_sum hp, hτ]; simp; field_simp
  obtain ⟨σ, hσ⟩ : ∃ σ, F σ ≤ error / 2 := by
    by_contra hc; push Not at hc
    obtain ⟨σ0, _, hσ0⟩ : ∃ σ ∈ Finset.univ, 0 < P σ := by
      by_contra h; push Not at h
      have := Finset.sum_nonpos h; linarith
    have : ∑ σ, P σ * (error / 2) < ∑ σ, P σ * F σ := by
      refine Finset.sum_lt_sum (fun σ _ => mul_le_mul_of_nonneg_left (hc σ).le (hP0 σ))
        ⟨σ0, Finset.mem_univ _, mul_lt_mul_of_pos_left (hc σ0) hσ0⟩
    rw [← Finset.sum_mul, hP1] at this; linarith
  haveI : Nonempty (Fin N0) := ⟨⟨0, hNpos⟩⟩
  haveI : Nonempty (Fin c.size) := ⟨⟨0, c.size_pos⟩⟩
  obtain ⟨d, hd1, hd2⟩ := mkCode (A := A) (B := B) (n := n) (M := Fin N0 × Fin c.size)
    (fun x jm => 1 / (N0:ℝ) * c.enc (σ jm.1) x jm.2)
    (fun x => ⟨fun jm => mul_nonneg (by positivity) ((c.enc_law _ x).1 _), by
      rw [Fintype.sum_prod_type]; simp only [← Finset.mul_sum, (c.enc_law _ x).2]
      simp [hNr.ne']⟩)
    (fun jm => c.dec (σ jm.1) jm.2) (fun jm => c.dec_law _ _)
  refine ⟨d, ?_, ?_⟩
  · rw [hd1, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    push_cast
    have hMpos : (0:ℝ) < c.size := by exact_mod_cast c.size_pos
    rw [Real.logb_mul hNr.ne' hMpos.ne']
    have := mul_le_mul_of_nonneg_left hsq1 hlN
    linarith
  · have hout : ∀ x i b, positionMarginal (d.output x) i b = (∑ j, g x i b (σ j)) / N0 := by
      intro x i b
      rw [hd2]
      simp only [hg, positionMarginal, Finset.sum_div]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [ho, Finset.sum_div]
        refine Finset.sum_congr rfl fun m _ => ?_
        ring
      · simp
    have hmain2 : letterError p w d ≤ sourceAverageBlockError p w c.output + F σ := by
      unfold letterError sourceAverageBlockError
      simp only [hF]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (wordMass_nonneg hp x)
      rw [div_le_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne']
      calc _ ≤ ∑ i : Fin n, (tv (wordChannel w x) (c.output x) + (∑ b,
            |positionMarginal (c.output x) i b - (∑ j, g x i b (σ j)) / N0|) / 2) := by
            refine Finset.sum_le_sum fun i _ => ?_
            refine (tv_triangle _ (positionMarginal (c.output x) i) _).trans (add_le_add ?_ ?_)
            · have := posMarg_tv (wordChannel w x) (c.output x) i
              have h2 : positionMarginal (wordChannel w x) i = w (x i) :=
                funext fun b => posMarg_word hw x i b
              rwa [h2] at this
            · unfold tv; simp only [hout]; exact le_rfl
        _ = _ := by rw [Finset.sum_add_distrib]; simp; ring
    linarith

end P38

open QAlgorithms.Papers.Independent.Support50.P38
open scoped BigOperators Matrix ComplexConjugate
open Filter
open QAlgorithms.Papers.Independent.Information100.P56 (IsLaw)
open QAlgorithms.Papers.Independent.Frontier30.P12 (IsStochastic)
open QAlgorithms.Papers.Independent.Information100.P27 (shannon labelInformation)
attribute [local instance] Classical.propDecidable

theorem solution {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    [Nonempty A] [Nonempty B] (p : A → ℝ) (w : A → B → ℝ)
    (hp : IsLaw p) (hw : IsStochastic w) (error : ℝ) (he : 0 < error) (he1 : error < 1) :
    ∃ k : ℝ, 0 < k ∧ ∃ threshold : ℕ, ∀ n ≥ threshold, 0 < n →
      ∃ c : DistributionCompressionCode A B n,
        Real.logb 2 (c.size : ℝ) ≤ n * sourceInformationBits p w + k * Real.sqrt n ∧
        letterError p w c ≤ error := by
  exact P38.th13 p w hp hw error he

end
