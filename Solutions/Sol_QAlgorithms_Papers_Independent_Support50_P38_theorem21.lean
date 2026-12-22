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

/-! ### quantum strong converse -/

section Q
open QAlgorithms Matrix
open scoped Matrix ComplexOrder MatrixOrder

/-- real trace pairing -/
def tr2 {I : Type} [Fintype I] (T S : Matrix I I ℂ) : ℝ := (T * S).trace.re

lemma tr2_nonneg {I : Type} [Fintype I] [DecidableEq I] {Q S : Matrix I I ℂ}
    (hQ : Q.PosSemidef) (hS : S.PosSemidef) : 0 ≤ tr2 Q S := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hS.nonneg
  unfold tr2
  have h : (Q * (star B * B)).trace = (B * Q * Bᴴ).trace := by
    rw [Matrix.star_eq_conjTranspose, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  rw [h]
  have := (hQ.mul_mul_conjTranspose_same B).trace_nonneg
  exact (RCLike.nonneg_iff.mp this).1

lemma tr2_sub_left {I : Type} [Fintype I] (T T' S : Matrix I I ℂ) :
    tr2 (T - T') S = tr2 T S - tr2 T' S := by simp [tr2, Matrix.sub_mul, Matrix.trace_sub]

lemma tr2_add_left {I : Type} [Fintype I] (T T' S : Matrix I I ℂ) :
    tr2 (T + T') S = tr2 T S + tr2 T' S := by simp [tr2, Matrix.add_mul, Matrix.trace_add]

lemma tr2_sub_right {I : Type} [Fintype I] (T S S' : Matrix I I ℂ) :
    tr2 T (S - S') = tr2 T S - tr2 T S' := by simp [tr2, Matrix.mul_sub, Matrix.trace_sub]

lemma tr2_smul_left {I : Type} [Fintype I] (r : ℝ) (T S : Matrix I I ℂ) :
    tr2 ((r : ℂ) • T) S = r * tr2 T S := by simp [tr2, Matrix.trace_smul]

lemma tr2_sum_right {I X : Type} [Fintype I] [Fintype X] (P : X → ℝ) (T : Matrix I I ℂ)
    (S : X → Matrix I I ℂ) : tr2 T (∑ x, (P x : ℂ) • S x) = ∑ x, P x * tr2 T (S x) := by
  simp [tr2, Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_smul]

lemma tr2_comm {I : Type} [Fintype I] (T S : Matrix I I ℂ) : tr2 T S = tr2 S T := by
  simp [tr2, Matrix.trace_mul_comm T S]

lemma tr2_conj {I : Type} [Fintype I] (P Q S : Matrix I I ℂ) :
    tr2 (P * Q * P) S = tr2 Q (P * S * P) := by
  unfold tr2; congr 1
  rw [Matrix.mul_assoc (P * Q) P S, Matrix.mul_assoc P Q, Matrix.trace_mul_comm P]
  simp only [Matrix.mul_assoc]

lemma spec_eq {I : Type} [Fintype I] [DecidableEq I] {b : Matrix I I ℂ} (hb : b.IsHermitian) :
    b = (hb.eigenvectorUnitary : Matrix I I ℂ) *
      Matrix.diagonal (fun k => ((hb.eigenvalues k : ℝ) : ℂ)) *
        star (hb.eigenvectorUnitary : Matrix I I ℂ) := by
  conv_lhs => rw [hb.spectral_theorem]
  simp [Function.comp_def]

lemma traceNorm_herm {I : Type} [Fintype I] [DecidableEq I] {Δ : Matrix I I ℂ} (hΔ : Δ.IsHermitian) :
    traceNorm Δ = ∑ i, |hΔ.eigenvalues i| := by
  have hsa : IsSelfAdjoint Δ := hΔ
  unfold traceNorm
  have h1 : Δᴴ * Δ = cfc (fun x : ℝ => x ^ 2) Δ := by
    rw [cfc_pow (fun x : ℝ => x) 2 Δ, cfc_id' ℝ Δ, hΔ.eq, pow_two]
  rw [h1, ← cfc_comp Real.sqrt (fun x : ℝ => x ^ 2) Δ]
  have h2 : (Real.sqrt ∘ fun x : ℝ => x ^ 2) = fun x => |x| := by
    funext x; simp [Real.sqrt_sq_eq_abs]
  rw [h2, hΔ.cfc_eq]
  unfold Matrix.IsHermitian.cfc
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul,
    Matrix.trace_diagonal]
  simp

lemma effect_half {I : Type} [Fintype I] [DecidableEq I] {Q Δ : Matrix I I ℂ}
    (hQ : Q.PosSemidef) (hQ1 : (1 - Q).PosSemidef) (hΔ : Δ.IsHermitian) (htr : Δ.trace = 0) :
    tr2 Q Δ ≤ traceNorm Δ / 2 := by
  set U : Matrix I I ℂ := (hΔ.eigenvectorUnitary : Matrix I I ℂ) with hU
  have h2 : star U * U = 1 := Unitary.coe_star_mul_self _
  set C : Matrix I I ℂ := star U * Q * U with hC
  have hCpsd : C.PosSemidef := by
    rw [hC, Matrix.star_eq_conjTranspose]; exact hQ.conjTranspose_mul_mul_same U
  have h1C : (1 - C).PosSemidef := by
    have : 1 - C = star U * (1 - Q) * U := by
      rw [hC, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h2]
    rw [this, Matrix.star_eq_conjTranspose]; exact hQ1.conjTranspose_mul_mul_same U
  have hsum : ∑ j, hΔ.eigenvalues j = 0 := by
    have := congrArg Complex.re (hΔ.trace_eq_sum_eigenvalues)
    rw [htr] at this
    simpa using this.symm
  have heP : tr2 Q Δ = ∑ i, (C i i).re * hΔ.eigenvalues i := by
    unfold tr2
    have : (Q * Δ).trace = (C * Matrix.diagonal (fun k => ((hΔ.eigenvalues k : ℝ) : ℂ))).trace := by
      conv_lhs => rw [spec_eq hΔ]
      rw [hC, ← hU]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc]
    rw [this, Matrix.trace]
    simp [Matrix.mul_diagonal, Complex.mul_re]
  have hci : ∀ i, 0 ≤ (C i i).re ∧ (C i i).re ≤ 1 := by
    intro i
    have a := hCpsd.diag_nonneg (i := i)
    have b := h1C.diag_nonneg (i := i)
    constructor
    · exact (RCLike.nonneg_iff.mp a).1
    · have := (RCLike.nonneg_iff.mp b).1
      simp [Matrix.sub_apply] at this
      linarith
  rw [heP, traceNorm_herm hΔ]
  have key : ∀ i, (C i i).re * hΔ.eigenvalues i ≤ (|hΔ.eigenvalues i| + hΔ.eigenvalues i) / 2 := by
    intro i
    obtain ⟨c0, c1⟩ := hci i
    rcases le_total 0 (hΔ.eigenvalues i) with h | h
    · rw [abs_of_nonneg h]; nlinarith
    · rw [abs_of_nonpos h]; nlinarith
  calc ∑ i, (C i i).re * hΔ.eigenvalues i ≤ ∑ i, (|hΔ.eigenvalues i| + hΔ.eigenvalues i) / 2 :=
        Finset.sum_le_sum fun i _ => key i
    _ = (∑ i, |hΔ.eigenvalues i|) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, hsum, add_zero]

/-- real diagonal operator in a basis -/
def dg {I : Type} [Fintype I] [DecidableEq I] (U : Matrix I I ℂ) (d : I → ℝ) : Matrix I I ℂ :=
  U * Matrix.diagonal (fun k => ((d k : ℝ) : ℂ)) * star U

section dgs
variable {I : Type} [Fintype I] [DecidableEq I] {U : Matrix I I ℂ}

lemma dg_psd (d : I → ℝ) (hd : ∀ i, 0 ≤ d i) : (dg U d).PosSemidef := by
  unfold dg
  rw [Matrix.star_eq_conjTranspose]
  refine Matrix.PosSemidef.mul_mul_conjTranspose_same (Matrix.PosSemidef.diagonal fun i => ?_) U
  change (0:ℂ) ≤ ((d i : ℝ) : ℂ)
  exact_mod_cast hd i

lemma dg_mul (hU : star U * U = 1) (d e : I → ℝ) : dg U d * dg U e = dg U (fun i => d i * e i) := by
  unfold dg
  calc _ = U * Matrix.diagonal (fun k => ((d k : ℝ) : ℂ)) * (star U * U) *
        Matrix.diagonal (fun k => ((e k : ℝ) : ℂ)) * star U := by simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hU, Matrix.mul_one, Matrix.mul_assoc U, Matrix.diagonal_mul_diagonal]
        simp

lemma dg_sub (d e : I → ℝ) : dg U d - dg U e = dg U (fun i => d i - e i) := by
  unfold dg
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]; simp

lemma dg_const (hU : U * star U = 1) (r : ℝ) : dg U (fun _ => r) = (r : ℂ) • (1 : Matrix I I ℂ) := by
  unfold dg
  rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU]

lemma dg_smul (r : ℝ) (d : I → ℝ) : (r : ℂ) • dg U d = dg U (fun i => r * d i) := by
  unfold dg
  rw [← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2; ext i j; simp [Matrix.diagonal_apply]

lemma dg_trace (hU : star U * U = 1) (d : I → ℝ) : (dg U d).trace = ((∑ i, d i : ℝ) : ℂ) := by
  unfold dg
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, Matrix.trace_diagonal]
  push_cast; rfl

lemma dg_tr2 (hU : star U * U = 1) (d e : I → ℝ) : tr2 (dg U d) (dg U e) = ∑ i, d i * e i := by
  unfold tr2; rw [dg_mul hU, dg_trace hU, Complex.ofReal_re]

lemma dg_herm (d : I → ℝ) : (dg U d)ᴴ = dg U d := by
  unfold dg
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, ← Matrix.star_eq_conjTranspose (star U),
    star_star, Matrix.diagonal_conjTranspose, Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
  congr 3; ext i; simp
end dgs

/-- gentle bound for two projections -/
lemma two_proj {I : Type} [Fintype I] [DecidableEq I] {R Q W : Matrix I I ℂ}
    (hR : Rᴴ = R) (hR2 : R * R = R) (hQ : Qᴴ = Q) (hQp : Q.PosSemidef) (hQ1 : (1 - Q).PosSemidef)
    (hW : W.PosSemidef) (hW1 : W.trace.re = 1) :
    1 - 3 * tr2 (1 - R) W - 2 * tr2 (1 - Q) W ≤ tr2 (R * Q * R) W := by
  have h1 : tr2 1 W = 1 := by simp [tr2, hW1]
  have a1 : 0 ≤ tr2 ((1 + (1 - R)) * (1 - Q) * (1 + (1 - R))) W := by
    refine tr2_nonneg ?_ hW
    have h : (1 + (1 - R))ᴴ = 1 + (1 - R) := by simp [hR]
    have := hQ1.mul_mul_conjTranspose_same (1 + (1 - R)); rwa [h] at this
  have a2 : 0 ≤ tr2 ((1 - R) * Q * (1 - R)) W := by
    refine tr2_nonneg ?_ hW
    have h : (1 - R)ᴴ = 1 - R := by simp [hR]
    have := hQp.mul_mul_conjTranspose_same (1 - R); rwa [h] at this
  have e : tr2 (R * Q * R) W = tr2 1 W - 3 * tr2 (1 - R) W - 2 * tr2 (1 - Q) W +
      tr2 ((1 + (1 - R)) * (1 - Q) * (1 + (1 - R))) W + 2 * tr2 ((1 - R) * Q * (1 - R)) W := by
    have h3 : R * Q * R + 3 • (1 - R) + 2 • (1 - Q) = 1 +
        (1 + (1 - R)) * (1 - Q) * (1 + (1 - R)) + 2 • ((1 - R) * Q * (1 - R)) := by
      have h4 : (1 + (1 - R)) * (1 - Q) * (1 + (1 - R)) =
          4 • 1 - 4 • R + R * R - 4 • Q + 2 • (R * Q) + 2 • (Q * R) - R * Q * R := by noncomm_ring
      have h5 : (1 - R) * Q * (1 - R) = Q - R * Q - Q * R + R * Q * R := by noncomm_ring
      rw [h4, h5, hR2]
      abel
    have h6 := congrArg (fun T => tr2 T W) h3
    simp only [nsmul_eq_mul, tr2_add_left] at h6
    have h7 : ∀ (k : ℕ) (T : Matrix I I ℂ), tr2 ((k : Matrix I I ℂ) * T) W = k * tr2 T W := by
      intro k T
      have : (k : Matrix I I ℂ) * T = ((k : ℝ) : ℂ) • T := by
        rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℂ]; simp
      rw [this, tr2_smul_left]
    rw [h7, h7, h7] at h6
    push_cast at h6
    linarith
  rw [e, h1]; linarith

lemma q_oneshot {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y] {P : X → ℝ} (hP : IsLaw P)
    (U : X → Matrix Y Y ℂ) (hU : ∀ x, star (U x) * U x = 1) (hU' : ∀ x, U x * star (U x) = 1)
    (l : X → Y → ℝ) (hl : ∀ x, IsLaw (l x))
    (V : Matrix Y Y ℂ) (hV : star V * V = 1) (hV' : V * star V = 1) (m : Y → ℝ) (hm : IsLaw m)
    (havg : ∑ x, (P x : ℂ) • dg (U x) (l x) = dg V m) (α β : ℝ)
    (σ : X → Matrix Y Y ℂ) (hσ : ∀ x, IsDensityMatrix (σ x)) (τ : Matrix Y Y ℂ) (hτ : τ.PosSemidef)
    (hστ : ∀ x, (τ - σ x).PosSemidef) {e : ℝ}
    (he : ∑ x, P x * (traceNorm (dg (U x) (l x) - σ x) / 2) ≤ e) :
    1 - e - 3 * (∑ b, if m b ≤ Real.exp (-β) then 0 else m b) -
      2 * (∑ x, P x * ∑ k, if Real.exp (-α) ≤ l x k then 0 else l x k) ≤
      τ.trace.re * Real.exp (α - β) := by
  set R : Matrix Y Y ℂ := dg V (fun b => if m b ≤ Real.exp (-β) then 1 else 0) with hR
  set Q : X → Matrix Y Y ℂ := fun x => dg (U x) (fun k => if Real.exp (-α) ≤ l x k then 1 else 0) with hQ
  have hRh : Rᴴ = R := dg_herm _
  have hR2 : R * R = R := by
    rw [hR, dg_mul hV]; congr 1; funext b; split_ifs <;> simp
  have hone : ∀ {W : Matrix Y Y ℂ}, W * star W = 1 → (1 : Matrix Y Y ℂ) = dg W (fun _ => 1) := by
    intro W hW; rw [dg_const hW]; simp
  have hQp : ∀ x, (Q x).PosSemidef := fun x => dg_psd _ fun k => by split_ifs <;> norm_num
  have hQ1 : ∀ x, (1 - Q x).PosSemidef := by
    intro x; rw [hone (hU' x), hQ, dg_sub]
    exact dg_psd _ fun k => by split_ifs <;> norm_num
  have hTp : ∀ x, (R * Q x * R).PosSemidef := by
    intro x
    have := (hQp x).mul_mul_conjTranspose_same R; rwa [hRh] at this
  have hT1 : ∀ x, (1 - R * Q x * R).PosSemidef := by
    intro x
    have h1 : 1 - R * Q x * R = (1 - R) + R * (1 - Q x) * R := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hR2]; abel
    rw [h1]
    refine Matrix.PosSemidef.add ?_ ?_
    · rw [hone hV', hR, dg_sub]; exact dg_psd _ fun k => by split_ifs <;> norm_num
    · have := (hQ1 x).mul_mul_conjTranspose_same R; rwa [hRh] at this
  have hWp : ∀ x, (dg (U x) (l x)).PosSemidef := fun x => dg_psd _ (hl x).1
  have hWt : ∀ x, (dg (U x) (l x)).trace = 1 := fun x => by rw [dg_trace (hU x), (hl x).2]; simp
  -- lower bound
  have low : ∀ x, 1 - 3 * tr2 (1 - R) (dg (U x) (l x)) -
      2 * (∑ k, if Real.exp (-α) ≤ l x k then 0 else l x k) ≤
      traceNorm (dg (U x) (l x) - σ x) / 2 + tr2 (R * Q x * R) τ := by
    intro x
    have h1 := two_proj hRh hR2 (dg_herm _) (hQp x) (hQ1 x) (hWp x) (by rw [hWt x]; simp)
    have h2 : tr2 (1 - Q x) (dg (U x) (l x)) = ∑ k, if Real.exp (-α) ≤ l x k then 0 else l x k := by
      rw [hone (hU' x), hQ, dg_sub, dg_tr2 (hU x)]
      exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
    rw [h2] at h1
    have h3 := effect_half (hTp x) (hT1 x) ((hWp x).isHermitian.sub (hσ x).1.isHermitian)
      (by rw [Matrix.trace_sub, hWt x, (hσ x).2, sub_self])
    rw [tr2_sub_right] at h3
    have h4 := tr2_nonneg (hTp x) (hστ x)
    rw [tr2_sub_right] at h4
    linarith
  -- upper bound
  have up : ∑ x, P x * tr2 (R * Q x * R) τ ≤ τ.trace.re * Real.exp (α - β) := by
    have hRt : (R * τ * R).PosSemidef := by
      have := hτ.mul_mul_conjTranspose_same R; rwa [hRh] at this
    have h1 : ∀ x, tr2 (R * Q x * R) τ ≤ Real.exp α * tr2 (R * τ * R) (dg (U x) (l x)) := by
      intro x
      rw [tr2_conj, tr2_comm (R * τ * R), ← tr2_smul_left]
      have : ((Real.exp α : ℂ) • dg (U x) (l x) - Q x).PosSemidef := by
        have h : ((Real.exp α : ℝ) : ℂ) • dg (U x) (l x) - Q x =
            dg (U x) (fun k => Real.exp α * l x k - if Real.exp (-α) ≤ l x k then 1 else 0) := by
          rw [dg_smul, hQ, dg_sub]
        rw [h]
        refine dg_psd _ fun k => ?_
        split_ifs with hk
        · have := mul_le_mul_of_nonneg_left hk (Real.exp_pos α).le
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this; linarith
        · have := mul_nonneg (Real.exp_pos α).le ((hl x).1 k); linarith
      have := tr2_nonneg this hRt
      rw [tr2_sub_left] at this; linarith
    calc _ ≤ ∑ x, P x * (Real.exp α * tr2 (R * τ * R) (dg (U x) (l x))) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h1 x) (hP.1 x)
      _ = Real.exp α * tr2 (R * τ * R) (dg V m) := by
          rw [← havg, tr2_sum_right, Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by ring
      _ = Real.exp α * tr2 (R * dg V m * R) τ := by rw [tr2_comm, tr2_conj]
      _ ≤ Real.exp α * (Real.exp (-β) * τ.trace.re) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos α).le
          have h2 : (((Real.exp (-β) : ℝ) : ℂ) • (1 : Matrix Y Y ℂ) - R * dg V m * R).PosSemidef := by
            rw [← dg_const hV', hR, dg_mul hV, dg_mul hV, dg_sub]
            refine dg_psd _ fun b => ?_
            split_ifs with hb
            · linarith
            · have := Real.exp_pos (-β); linarith
          have := tr2_nonneg h2 hτ
          rw [tr2_sub_left, tr2_smul_left] at this
          have h3 : tr2 1 τ = τ.trace.re := by simp [tr2]
          rw [h3] at this; linarith
      _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; ring
  have h5 := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => mul_le_mul_of_nonneg_left (low x) (hP.1 x)
  have h6 : ∑ x, P x * tr2 (1 - R) (dg (U x) (l x)) = ∑ b, if m b ≤ Real.exp (-β) then 0 else m b := by
    rw [← tr2_sum_right, havg, hone hV', hR, dg_sub, dg_tr2 hV]
    exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
  have h7 : ∑ x, P x * (1 - 3 * tr2 (1 - R) (dg (U x) (l x)) -
      2 * (∑ k, if Real.exp (-α) ≤ l x k then 0 else l x k)) =
      1 - 3 * (∑ x, P x * tr2 (1 - R) (dg (U x) (l x))) -
      2 * ∑ x, P x * (∑ k, if Real.exp (-α) ≤ l x k then 0 else l x k) := by
    simp only [mul_sub, Finset.sum_sub_distrib, mul_one, hP.2]
    rw [Finset.mul_sum, Finset.mul_sum]
    congr 1
    · congr 1; exact Finset.sum_congr rfl fun x _ => by ring
    · exact Finset.sum_congr rfl fun x _ => by ring
  rw [h7, h6] at h5
  simp only [mul_add, Finset.sum_add_distrib] at h5
  linarith

/-! tensor words of matrices -/

def tw {B : Type} {n : ℕ} (M : Fin n → Matrix B B ℂ) : Matrix (Fin n → B) (Fin n → B) ℂ :=
  fun y z => ∏ i, M i (y i) (z i)

lemma sum_wordsC {B : Type} [Fintype B] {n : ℕ} (h : Fin n → B → ℂ) :
    ∑ y : Fin n → B, ∏ i, h i (y i) = ∏ i, ∑ b, h i b := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

lemma tw_mul {B : Type} [Fintype B] {n : ℕ} (M N : Fin n → Matrix B B ℂ) :
    tw M * tw N = tw (fun i => M i * N i) := by
  ext y z
  simp only [tw, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  exact sum_wordsC (fun i b => M i (y i) b * N i b (z i))

lemma tw_diag {B : Type} [DecidableEq B] {n : ℕ} (d : Fin n → B → ℂ) :
    tw (fun i => Matrix.diagonal (d i)) = Matrix.diagonal (fun y : Fin n → B => ∏ i, d i (y i)) := by
  ext y z
  simp only [tw, Matrix.diagonal_apply]
  rw [Fintype.prod_ite_zero]
  by_cases h : y = z
  · rw [if_pos h, if_pos fun i => congrFun h i]
  · rw [if_neg h, if_neg fun h' => h (funext fun i => h' i)]

lemma tw_star {B : Type} {n : ℕ} (M : Fin n → Matrix B B ℂ) :
    star (tw M) = tw (fun i => star (M i)) := by
  ext y z; simp [tw, Matrix.star_apply]

lemma tw_one {B : Type} [DecidableEq B] {n : ℕ} : tw (fun _ : Fin n => (1 : Matrix B B ℂ)) = 1 := by
  have := tw_diag (n := n) (fun _ (_ : B) => (1 : ℂ))
  simpa using this

lemma tw_dg {B : Type} [Fintype B] [DecidableEq B] {n : ℕ} (U : Fin n → Matrix B B ℂ)
    (d : Fin n → B → ℝ) : tw (fun i => dg (U i) (d i)) = dg (tw U) (fun y => ∏ i, d i (y i)) := by
  unfold dg
  rw [tw_star, ← tw_mul, ← tw_mul, tw_diag]
  push_cast; rfl

lemma tw_sum {A B : Type} [Fintype A] {n : ℕ} (p : A → ℝ) (ρ : A → Matrix B B ℂ) :
    ∑ x : Fin n → A, ((wordMass p x : ℝ) : ℂ) • tw (fun i => ρ (x i)) =
      tw (fun _ => QAlgorithms.Papers.Independent.Information100.P27.average p ρ) := by
  ext y z
  simp only [QAlgorithms.Papers.Independent.Information100.P27.average, tw, wordMass,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  exact sum_wordsC (fun i a => (p a : ℂ) * ρ a (y i) (z i))

lemma vn_eq {I : Type} [Fintype I] [DecidableEq I] {Δ : Matrix I I ℂ} (hΔ : Δ.IsHermitian) :
    vnEntropy Δ = shannon hΔ.eigenvalues := by
  unfold vnEntropy shannon
  rw [hΔ.cfc_eq]
  unfold Matrix.IsHermitian.cfc
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul,
    Matrix.trace_diagonal]
  simp

lemma spec_data {I : Type} [Fintype I] [DecidableEq I] {ρ : Matrix I I ℂ} (h : IsDensityMatrix ρ) :
    ∃ (U : Matrix I I ℂ) (l : I → ℝ), star U * U = 1 ∧ U * star U = 1 ∧ IsLaw l ∧ ρ = dg U l ∧
      vnEntropy ρ = shannon l := by
  have hh := h.1.isHermitian
  refine ⟨(hh.eigenvectorUnitary : Matrix I I ℂ), hh.eigenvalues, Unitary.coe_star_mul_self _,
    Unitary.coe_mul_star_self _, ⟨h.1.eigenvalues_nonneg, ?_⟩, spec_eq hh, vn_eq hh⟩
  have := congrArg Complex.re (hh.trace_eq_sum_eigenvalues)
  rw [h.2] at this
  simpa using this.symm

lemma density_le_one {I : Type} [Fintype I] [DecidableEq I] {ρ : Matrix I I ℂ}
    (h : IsDensityMatrix ρ) : (1 - ρ).PosSemidef := by
  obtain ⟨U, l, hU, hU', hl, h1, _⟩ := spec_data h
  have : (1 : Matrix I I ℂ) = dg U (fun _ => 1) := by rw [dg_const hU']; simp
  rw [h1, this, dg_sub]
  refine dg_psd _ fun i => ?_
  have : l i ≤ 1 := by rw [← hl.2]; exact Finset.single_le_sum (fun j _ => hl.1 j) (Finset.mem_univ i)
  linarith

lemma chan_psd {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] {Φ : Superop I J}
    (h : IsChannel Φ) {D : Matrix I I ℂ} (hD : D.PosSemidef) : (Φ D).PosSemidef := by
  obtain ⟨m, E, _, h2⟩ := h
  rw [h2]; unfold krausApply
  exact Matrix.posSemidef_sum _ fun j _ => hD.mul_mul_conjTranspose_same (E j)

lemma chan_trace {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] {Φ : Superop I J}
    (h : IsChannel Φ) (D : Matrix I I ℂ) : (Φ D).trace = D.trace := by
  obtain ⟨m, E, h1, h2⟩ := h
  rw [h2]; unfold krausApply
  rw [Matrix.trace_sum]
  have : ∀ j, (E j * D * (E j)ᴴ).trace = ((E j)ᴴ * E j * D).trace := fun j => by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  simp_rw [this]
  rw [← Matrix.trace_sum, ← Matrix.sum_mul, h1, Matrix.one_mul]

lemma chan_sub {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] {Φ : Superop I J}
    (h : IsChannel Φ) (D D' : Matrix I I ℂ) : Φ D - Φ D' = Φ (D - D') := by
  obtain ⟨m, E, _, h2⟩ := h
  rw [h2, h2, h2]; unfold krausApply
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [Matrix.mul_sub, Matrix.sub_mul]

lemma label_eq {Y T : Type} [Fintype Y] [Fintype T] [i : DecidableEq T] (p : Y → ℝ)
    (τ : Y → Matrix T T ℂ) : labelInformation p τ =
      vnEntropy (QAlgorithms.Papers.Independent.Information100.P27.average p τ) -
        ∑ y, p y * vnEntropy (τ y) := by
  unfold labelInformation
  have : i = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst this; rfl

lemma avg_density {A B : Type} [Fintype A] [Fintype B] {p : A → ℝ} (hp : IsLaw p)
    {ρ : A → Matrix B B ℂ} (hρ : ∀ a, IsDensityMatrix (ρ a)) :
    IsDensityMatrix (QAlgorithms.Papers.Independent.Information100.P27.average p ρ) := by
  unfold QAlgorithms.Papers.Independent.Information100.P27.average
  constructor
  · refine Matrix.posSemidef_sum _ fun a _ => (hρ a).1.smul ?_
    exact_mod_cast hp.1 a
  · rw [Matrix.trace_sum]
    simp only [Matrix.trace_smul, (hρ _).2, smul_eq_mul, mul_one]
    exact_mod_cast hp.2

/-- two-stage lower tail for channel outputs -/
lemma tail2 {A B : Type} [Fintype A] [Fintype B] {p : A → ℝ} {w : A → B → ℝ}
    (hp : IsLaw p) (hw : IsStochastic w) {n : ℕ} (hn : 0 < n) {Λ : ℝ} (hΛ : 0 < Λ)
    (hb : ∀ a b, 0 < w a b → |-Real.log (w a b)| ≤ Λ) (s : ℝ) :
    ∑ x : SourceWord A n, wordMass p x * ∑ y : SourceWord B n,
      (if Real.exp (-(n * (sourceConditionalEntropyBits p w * Real.log 2) + 4 * Λ * Real.sqrt n * s)) ≤
        ∏ i, w (x i) (y i) then 0 else ∏ i, w (x i) (y i)) ≤ 2 * Real.exp (1 - s) := by
  set g : A → ℝ := fun a => ∑ b, w a b * -Real.log (w a b) with hg
  have hgb : ∀ a, 0 < p a → |g a| ≤ Λ := fun a _ => abs_mean (hw a) (hb a)
  have hgm : ∑ a, p a * g a = sourceConditionalEntropyBits p w * Real.log 2 := by
    unfold sourceConditionalEntropyBits
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by rw [mul_assoc, shannon_log]
  have t1 := tail_p hn hp hΛ hgb s
  rw [hgm] at t1
  set H := sourceConditionalEntropyBits p w * Real.log 2 with hH
  have t2 : ∀ x : SourceWord A n, ∑ y : SourceWord B n,
      (if ∑ i, g (x i) + 2 * Λ * Real.sqrt n * s ≤ ∑ i, -Real.log (w (x i) (y i))
        then ∏ i, w (x i) (y i) else 0) ≤ Real.exp (1 - s) := fun x =>
    tail hn (fun i => w (x i)) (fun i b => -Real.log (w (x i) b)) (fun i => hw (x i))
      (2 * Λ) (by positivity) (fun i b hpos => mean_bd (hw (x i))
        (g := fun b => -Real.log (w (x i) b)) (hb (x i)) b hpos) s
  have key : ∀ x : SourceWord A n, wordMass p x * ∑ y : SourceWord B n,
      (if Real.exp (-(n * H + 4 * Λ * Real.sqrt n * s)) ≤ ∏ i, w (x i) (y i) then 0
        else ∏ i, w (x i) (y i)) ≤ (if n * H + 2 * Λ * Real.sqrt n * s ≤ ∑ i, g (x i) then
          wordMass p x else 0) + wordMass p x * Real.exp (1 - s) := by
    intro x
    have h0 := wordMass_nonneg hp x
    have hnn : ∀ y : SourceWord B n, 0 ≤ ∏ i, w (x i) (y i) := fun y => wordChannel_nonneg hw x y
    split_ifs with h1
    · have h2 : ∑ y : SourceWord B n,
          (if Real.exp (-(n * H + 4 * Λ * Real.sqrt n * s)) ≤ ∏ i, w (x i) (y i) then 0
            else ∏ i, w (x i) (y i)) ≤ 1 := by
        rw [← wordChannel_sum hw x]
        refine Finset.sum_le_sum fun y _ => ?_
        split_ifs; exacts [hnn y, le_rfl]
      have := mul_le_mul_of_nonneg_left h2 h0
      have := mul_nonneg h0 (Real.exp_pos (1 - s)).le
      linarith
    · rw [zero_add]
      refine mul_le_mul_of_nonneg_left (le_trans (Finset.sum_le_sum fun y _ => ?_) (t2 x)) h0
      split_ifs with h2 h3 h3
      · exact hnn y
      · exact le_rfl
      · exact le_rfl
      · rcases (hnn y).eq_or_lt with h4 | h4
        · exact h4.ge
        have hpos : ∀ i, 0 < w (x i) (y i) := fun i =>
          ((hw _).1 _).lt_of_ne' fun h => h4.ne' (Finset.prod_eq_zero (Finset.mem_univ i) h)
        exfalso
        apply h2
        have : ∏ i, w (x i) (y i) = Real.exp (∑ i, Real.log (w (x i) (y i))) := by
          rw [Real.exp_sum]; exact Finset.prod_congr rfl fun i _ => (Real.exp_log (hpos i)).symm
        rw [this]; apply Real.exp_le_exp.2
        rw [Finset.sum_neg_distrib] at h3
        linarith
  refine (Finset.sum_le_sum fun x _ => key x).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, wordMass_sum hp]; linarith

/-- square-root strong converse for quantum sources -/
lemma q_conv {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] {p : A → ℝ}
    {ρ : A → Matrix B B ℂ} (hp : IsLaw p) (hρ : ∀ a, IsDensityMatrix (ρ a)) {error : ℝ}
    (he1 : error < 1) :
    ∃ k : ℝ, 0 < k ∧ ∀ n : ℕ, 0 < n → ∀ c : VisibleDensityCompressionCode A B n,
      quantumError p ρ c ≤ error →
        n * labelInformation p ρ - k * Real.sqrt n ≤ Real.logb 2 (c.size : ℝ) := by
  choose U l hU hU' hl hρl hvn using fun a => spec_data (hρ a)
  obtain ⟨V, m, hV, hV', hm, hρm, hvm⟩ := spec_data (avg_density hp hρ)
  have hlw : IsStochastic l := hl
  set Λ := 1 + ∑ a, ∑ b, |Real.log (l a b)| + ∑ b, |Real.log (m b)| with hΛ
  have q1 : 0 ≤ ∑ a, ∑ b, |Real.log (l a b)| :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _
  have q2 : 0 ≤ ∑ b, |Real.log (m b)| := Finset.sum_nonneg fun b _ => abs_nonneg _
  have hΛ0 : 0 < Λ := by linarith
  have hbl : ∀ a b, 0 < l a b → |-Real.log (l a b)| ≤ Λ := by
    intro a b _
    rw [abs_neg]
    have h3 := Finset.single_le_sum (f := fun b => |Real.log (l a b)|)
      (fun b _ => abs_nonneg _) (Finset.mem_univ b)
    have h4 := Finset.single_le_sum (f := fun a => ∑ b, |Real.log (l a b)|)
      (fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _) (Finset.mem_univ a)
    (try simp only at h3 h4); linarith
  have hbm : ∀ b, 0 < m b → |Real.log (m b)| ≤ Λ := by
    intro b _
    have h3 := Finset.single_le_sum (f := fun b => |Real.log (m b)|)
      (fun b _ => abs_nonneg _) (Finset.mem_univ b)
    (try simp only at h3); linarith
  have hI : labelInformation p ρ = shannon m - sourceConditionalEntropyBits p l := by
    rw [label_eq, hvm]; unfold sourceConditionalEntropyBits; simp_rw [hvn]
  set δ := (1 - error) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set s := 1 + |Real.log (δ / 7)| with hs
  have hs0 : 0 < s := by positivity
  have hexp : 7 * Real.exp (1 - s) ≤ δ := by
    have : Real.exp (1 - s) ≤ δ / 7 := by
      rw [← Real.exp_log (show 0 < δ / 7 by positivity)]
      apply Real.exp_le_exp.2; rw [hs]
      have := neg_abs_le (Real.log (δ / 7)); linarith
    linarith
  have hl2 := log2_pos
  refine ⟨(6 * Λ * s + |Real.log δ|) / Real.log 2, by positivity, fun n hn c hc => ?_⟩
  have hsq1 : 1 ≤ Real.sqrt n := by rw [Real.one_le_sqrt]; exact_mod_cast hn
  have hMpos : (0:ℝ) < c.size := by exact_mod_cast c.size_pos
  set α := n * (sourceConditionalEntropyBits p l * Real.log 2) + 4 * Λ * Real.sqrt n * s with hα
  set β := n * (shannon m * Real.log 2) - 2 * Λ * Real.sqrt n * s with hβ
  have hW : ∀ x : SourceWord A n, quantumWord ρ x =
      dg (tw fun i => U (x i)) (fun y => ∏ i, l (x i) (y i)) := by
    intro x
    rw [← tw_dg]
    show tw (fun i => ρ (x i)) = _
    congr 1; funext i; exact hρl _
  have hUw : ∀ x : SourceWord A n, star (tw fun i => U (x i)) * (tw fun i => U (x i)) = 1 := by
    intro x; rw [tw_star, tw_mul]; simp only [hU]; exact tw_one
  have hUw' : ∀ x : SourceWord A n, (tw fun i => U (x i)) * star (tw fun i => U (x i)) = 1 := by
    intro x; rw [tw_star, tw_mul]; simp only [hU']; exact tw_one
  have hone := q_oneshot (X := SourceWord A n) (Y := SourceWord B n) (P := wordMass p)
    ⟨wordMass_nonneg hp, wordMass_sum hp⟩ (fun x => tw fun i => U (x i)) hUw hUw'
    (fun x y => ∏ i, l (x i) (y i)) (wordChannel_law hlw) (tw fun _ => V)
    (by rw [tw_star, tw_mul]; simp only [hV]; exact tw_one)
    (by rw [tw_star, tw_mul]; simp only [hV']; exact tw_one)
    (fun y => ∏ i, m (y i)) ⟨wordMass_nonneg hm, wordMass_sum hm⟩
    (by
      rw [← tw_dg, ← hρm, ← tw_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [← hW x]; rfl) α β
    (fun x => c.dec (c.enc x))
    (fun x => ⟨chan_psd c.dec_channel (c.enc_state x).1,
      by rw [chan_trace c.dec_channel]; exact (c.enc_state x).2⟩)
    (c.dec 1) (chan_psd c.dec_channel Matrix.PosSemidef.one)
    (fun x => by rw [chan_sub c.dec_channel]
                 exact chan_psd c.dec_channel (density_le_one (c.enc_state x)))
    (e := error) (by
      refine le_trans (le_of_eq ?_) hc
      unfold quantumError
      exact Finset.sum_congr rfl fun x _ => by rw [← hW x])
  have t1 := tail2 hp hlw hn hΛ0 hbl s
  rw [← hα] at t1
  have t2 : ∑ y : SourceWord B n, (if ∏ i, m (y i) ≤ Real.exp (-β) then 0 else ∏ i, m (y i)) ≤
      Real.exp (1 - s) := by
    have t3 := tail_p hn hm (g := fun b => Real.log (m b)) hΛ0 hbm s
    have e1 : (n:ℝ) * ∑ b, m b * Real.log (m b) = -(n * (shannon m * Real.log 2)) := by
      rw [shannon_log]; simp [Finset.sum_neg_distrib]
    rw [e1] at t3
    refine le_trans (Finset.sum_le_sum fun y _ => ?_) t3
    have hy0 := wordMass_nonneg hm y
    split_ifs with h1 h2 h2
    · exact hy0
    · exact le_rfl
    · exact le_rfl
    · exfalso
      push Not at h1
      have h0 : 0 < ∏ i, m (y i) := lt_trans (Real.exp_pos _) h1
      have hpos : ∀ i, 0 < m (y i) := fun i =>
        (hm.1 _).lt_of_ne' fun h => h0.ne' (Finset.prod_eq_zero (Finset.mem_univ i) h)
      have : ∏ i, m (y i) = Real.exp (∑ i, Real.log (m (y i))) := by
        rw [Real.exp_sum]; exact Finset.prod_congr rfl fun i _ => (Real.exp_log (hpos i)).symm
      rw [this, Real.exp_lt_exp, hβ] at h1
      apply h2; linarith
  have htr : (c.dec 1).trace.re = c.size := by
    rw [chan_trace c.dec_channel]; simp
  rw [htr] at hone
  have t1' : ∑ x : SourceWord A n, wordMass p x * ∑ y : SourceWord B n,
      (if Real.exp (-α) ≤ ∏ i, l (x i) (y i) then 0 else ∏ i, l (x i) (y i)) ≤
      2 * Real.exp (1 - s) := t1
  have h8 : δ ≤ c.size * Real.exp (-(β - α)) := by
    rw [neg_sub]
    have : δ = 1 - error - δ := by rw [hδ]; ring
    linarith
  have h9 := log_of_exp hδ0 hMpos h8
  rw [hI, logb_eq, le_div_iff₀ hl2, sub_mul]
  have : (6 * Λ * s + |Real.log δ|) / Real.log 2 * Real.sqrt n * Real.log 2 =
      6 * Λ * Real.sqrt n * s + |Real.log δ| * Real.sqrt n := by field_simp
  rw [this]
  have habs : -(|Real.log δ| * Real.sqrt n) ≤ Real.log δ := by
    have := neg_abs_le (Real.log δ)
    have := mul_le_mul_of_nonneg_left hsq1 (abs_nonneg (Real.log δ)); linarith
  rw [hα, hβ] at h9
  linarith

lemma qword_density {A B : Type} [Fintype B] {ρ : A → Matrix B B ℂ}
    (hρ : ∀ a, IsDensityMatrix (ρ a)) {n : ℕ} (x : SourceWord A n) :
    IsDensityMatrix (quantumWord ρ x) := by
  choose U l hU hU' hl hρl hvn using fun a => spec_data (hρ a)
  have hW : quantumWord ρ x = dg (tw fun i => U (x i)) (fun y => ∏ i, l (x i) (y i)) := by
    rw [← tw_dg]
    show tw (fun i => ρ (x i)) = _
    congr 1; funext i; exact hρl _
  have hlaw := wordChannel_law (n := n) (w := l) hl x
  rw [hW]
  refine ⟨dg_psd _ hlaw.1, ?_⟩
  rw [dg_trace (by rw [tw_star, tw_mul]; simp only [hU]; exact tw_one)]
  have := hlaw.2; unfold wordChannel at this; rw [this]; simp

/-- the trivial quantum code -/
lemma q_idCode {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] [Nonempty B] (p : A → ℝ)
    {ρ : A → Matrix B B ℂ} (hρ : ∀ a, IsDensityMatrix (ρ a)) (n : ℕ) :
    ∃ c : VisibleDensityCompressionCode A B n, c.size = Fintype.card (SourceWord B n) ∧
      quantumError p ρ c = 0 := by
  let φ := Fintype.equivFin (SourceWord B n)
  obtain ⟨K, hKa⟩ : ∃ K : Matrix (SourceWord B n) (Fin (Fintype.card (SourceWord B n))) ℂ,
      ∀ y j, K y j = if φ y = j then 1 else 0 := ⟨fun y j => if φ y = j then 1 else 0, fun _ _ => rfl⟩
  have hK : ∀ D : Matrix (Fin (Fintype.card (SourceWord B n))) (Fin (Fintype.card (SourceWord B n))) ℂ,
      K * D * Kᴴ = D.submatrix φ φ := by
    intro D; ext y z
    simp [hKa, Matrix.mul_apply, Matrix.conjTranspose_apply, apply_ite]
  have hKK : Kᴴ * K = 1 := by
    ext i j
    simp only [hKa, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
    rw [← Equiv.sum_comp φ.symm]
    simp [apply_ite]
    split_ifs with h
    · exact h.symm
    · exact fun h' => h h'.symm
  refine ⟨{ size := Fintype.card (SourceWord B n), size_pos := Fintype.card_pos
            enc := fun x => (quantumWord ρ x).submatrix φ.symm φ.symm
            enc_state := fun x => ⟨(qword_density hρ x).1.submatrix _, ?_⟩
            dec := fun D => D.submatrix φ φ
            dec_channel := ⟨1, fun _ => K, by simp [IsKrausFamily, hKK], fun D => by
              simp [krausApply, hK]⟩ }, rfl, ?_⟩
  · rw [← (qword_density hρ x).2]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
    exact Equiv.sum_comp φ.symm (fun y => quantumWord ρ x y y)
  · unfold quantumError
    refine Finset.sum_eq_zero fun x _ => ?_
    have : (quantumWord ρ x) - ((quantumWord ρ x).submatrix φ.symm φ.symm).submatrix φ φ = 0 := by
      ext y z; simp
    simp only [this]
    simp [traceNorm]

lemma th21 {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    [Nonempty B] (p : A → ℝ) (rho : A → Matrix B B ℂ)
    (hp : IsLaw p) (hrho : ∀ a, QAlgorithms.IsDensityMatrix (rho a))
    (error : ℝ) (he : 0 < error) (he1 : error < 1) :
    labelInformation p rho ≤ Filter.liminf (quantumSizeRate p rho error) atTop := by
  obtain ⟨k, hk, h⟩ := q_conv hp hrho he1
  have hmem : ∀ n, ∃ c : VisibleDensityCompressionCode A B n, c.size = minimumQuantumSize p rho n error ∧
      quantumError p rho c ≤ error := by
    intro n
    have hne : {m | ∃ c : VisibleDensityCompressionCode A B n, c.size = m ∧
        quantumError p rho c ≤ error}.Nonempty := by
      obtain ⟨c, _, h2⟩ := q_idCode p hrho n
      exact ⟨c.size, c, rfl, by rw [h2]; exact he.le⟩
    exact Nat.sInf_mem hne
  have hbd : ∀ n, quantumSizeRate p rho error n ≤ Real.logb 2 (Fintype.card B) := by
    intro n
    obtain ⟨c, h1, h2⟩ := q_idCode p hrho (n + 1)
    have h3 : minimumQuantumSize p rho (n + 1) error ≤ c.size :=
      Nat.sInf_le ⟨c, rfl, by rw [h2]; exact he.le⟩
    obtain ⟨c', h4, _⟩ := hmem (n + 1)
    have h5 : 0 < minimumQuantumSize p rho (n + 1) error := by rw [← h4]; exact c'.size_pos
    unfold quantumSizeRate
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ Real.logb 2 (c.size : ℝ) := by
          rw [logb_eq, logb_eq]
          exact div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast h5)
            (by exact_mod_cast h3)) log2_pos.le
      _ = _ := by
          rw [h1, Fintype.card_fun, Fintype.card_fin]
          push_cast
          rw [Real.logb_pow]; push_cast; ring
  refine le_of_forall_pos_sub_le fun η hη => ?_
  refine le_liminf_of_le (isBoundedUnder_of ⟨_, hbd⟩ :
    IsBoundedUnder (· ≤ ·) atTop (quantumSizeRate p rho error)).isCoboundedUnder_ge ?_
  obtain ⟨N, hN⟩ := exists_nat_gt ((k / η) ^ 2)
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨c, h1, h2⟩ := hmem (n + 1)
  have h5 := h (n + 1) n.succ_pos c h2
  rw [h1] at h5
  unfold quantumSizeRate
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

end Q

end P38

open QAlgorithms.Papers.Independent.Support50.P38
open scoped BigOperators Matrix ComplexConjugate
open Filter
open QAlgorithms.Papers.Independent.Information100.P56 (IsLaw)
open QAlgorithms.Papers.Independent.Frontier30.P12 (IsStochastic)
open QAlgorithms.Papers.Independent.Information100.P27 (shannon labelInformation)
attribute [local instance] Classical.propDecidable

theorem solution {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    [Nonempty A] [Nonempty B] (p : A → ℝ) (rho : A → Matrix B B ℂ)
    (hp : IsLaw p) (hrho : ∀ a, QAlgorithms.IsDensityMatrix (rho a))
    (error : ℝ) (he : 0 < error) (he1 : error < 1) :
    labelInformation p rho ≤ Filter.liminf (quantumSizeRate p rho error) atTop := by
  exact P38.th21 p rho hp hrho error he he1

end
