import Mathlib
import Definitions.Def_SilverRateSC_pOf
import Definitions.Def_SilverRateSC_score
import Definitions.Def_SilverRateSC_costV

open SilverRateSC

/-! ### The two-point inequality -/

lemma sr_convE (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    ConvexOn ℝ (Set.Icc (0:ℝ) 1) (fun s => (1 + s) ^ q - (1 - s) ^ q) := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1)
    (f' := fun s => q * (1 + s) ^ (q - 1) + q * (1 - s) ^ (q - 1))
    (f'' := fun s => q * ((q - 1) * (1 + s) ^ (q - 1 - 1)) - q * ((q - 1) * (1 - s) ^ (q - 1 - 1)))
  · apply Continuous.continuousOn
    exact ((continuous_const.add continuous_id).rpow_const (fun _ => Or.inr hq0.le)).sub
      ((continuous_const.sub continuous_id).rpow_const (fun _ => Or.inr hq0.le))
  · intro s hs
    rw [interior_Icc] at hs
    have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 s := by simpa using (hasDerivAt_id s).const_add 1
    have h2 : HasDerivAt (fun s : ℝ => 1 - s) (-1) s := by simpa using (hasDerivAt_id s).const_sub 1
    have h3 := h1.rpow_const (p := q) (Or.inl (by linarith [hs.1]))
    have h4 := h2.rpow_const (p := q) (Or.inl (by linarith [hs.2]))
    refine ((h3.sub h4).congr_deriv ?_).hasDerivWithinAt
    ring
  · intro s hs
    rw [interior_Icc] at hs
    have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 s := by simpa using (hasDerivAt_id s).const_add 1
    have h2 : HasDerivAt (fun s : ℝ => 1 - s) (-1) s := by simpa using (hasDerivAt_id s).const_sub 1
    have h3 := (h1.rpow_const (p := q - 1) (Or.inl (by linarith [hs.1]))).const_mul q
    have h4 := (h2.rpow_const (p := q - 1) (Or.inl (by linarith [hs.2]))).const_mul q
    refine ((h3.add h4).congr_deriv ?_).hasDerivWithinAt
    ring
  · intro s hs
    rw [interior_Icc] at hs
    have h := Real.rpow_le_rpow_of_nonpos (show 0 < 1 - s by linarith [hs.2])
      (show 1 - s ≤ 1 + s by linarith [hs.1]) (show q - 1 - 1 ≤ 0 by linarith)
    have h2 := mul_le_mul_of_nonneg_left h (mul_nonneg hq0.le (show 0 ≤ 1 - q by linarith))
    linarith

lemma sr_key (p : ℝ) (hp1 : 1 < p) (hp2 : p < 2) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (1 + s) ^ p + (1 - s) ^ p ≤ 2 + (2 ^ p - 2) * s ^ 2 := by
  by_contra hcon
  push Not at hcon
  set k : ℝ → ℝ := fun s => (1 + s) ^ p + (1 - s) ^ p - (2 ^ p - 2) * s ^ 2 with hk
  have hcont : Continuous k := by
    exact (((continuous_const.add continuous_id).rpow_const (fun _ => Or.inr (by linarith))).add
      ((continuous_const.sub continuous_id).rpow_const (fun _ => Or.inr (by linarith)))).sub
      (continuous_const.mul (continuous_id.pow 2))
  have k0 : k 0 = 2 := by simp [hk]; norm_num
  have k1 : k 1 = 2 := by
    simp only [hk, sub_self, one_pow, mul_one]
    rw [Real.zero_rpow (by linarith)]; norm_num
  have ks : 2 < k s := by simp only [hk]; linarith
  have s0 : 0 < s := lt_of_le_of_ne hs0 (fun h => by rw [← h, k0] at ks; exact lt_irrefl _ ks)
  have s1 : s < 1 := lt_of_le_of_ne hs1 (fun h => by rw [h, k1] at ks; exact lt_irrefl _ ks)
  set k' : ℝ → ℝ := fun s => p * ((1 + s) ^ (p - 1) - (1 - s) ^ (p - 1)) - 2 * (2 ^ p - 2) * s with hk'
  have hd : ∀ x ∈ Set.Ioo (0:ℝ) 1, HasDerivAt k (k' x) x := by
    intro x hx
    have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 x := by simpa using (hasDerivAt_id x).const_add 1
    have h2 : HasDerivAt (fun s : ℝ => 1 - s) (-1) x := by simpa using (hasDerivAt_id x).const_sub 1
    have h3 := h1.rpow_const (p := p) (Or.inl (by linarith [hx.1]))
    have h4 := h2.rpow_const (p := p) (Or.inl (by linarith [hx.2]))
    have h5 := (hasDerivAt_pow 2 x).const_mul ((2:ℝ) ^ p - 2)
    refine ((h3.add h4).sub h5).congr_deriv ?_
    simp only [hk']
    push_cast
    ring
  obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope k k' s0 hcont.continuousOn
    (fun x hx => hd x ⟨hx.1, hx.2.trans s1⟩)
  obtain ⟨ζ, hζ, hζe⟩ := exists_hasDerivAt_eq_slope k k' s1 hcont.continuousOn
    (fun x hx => hd x ⟨s0.trans hx.1, hx.2⟩)
  have a1 : 0 < k' ξ := by rw [hξe, k0]; apply div_pos <;> linarith
  have a2 : k' ζ < 0 := by rw [hζe, k1]; apply div_neg_of_neg_of_pos <;> linarith
  have hζ0 : 0 < ζ := s0.trans hζ.1
  have hlt : ξ < ζ := hξ.2.trans hζ.1
  have hb1 : ξ / ζ ≤ 1 := (div_le_one hζ0).2 hlt.le
  have hb0 : 0 < ξ / ζ := div_pos hξ.1 hζ0
  have hc := (sr_convE (p - 1) (by linarith) (by linarith)).2
    (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 by simp) (show ζ ∈ Set.Icc (0:ℝ) 1 from ⟨hζ0.le, hζ.2.le⟩)
    (show 0 ≤ 1 - ξ / ζ by linarith) hb0.le (by ring)
  have e1 : (1 - ξ / ζ) • (0:ℝ) + (ξ / ζ) • ζ = ξ := by
    simp only [smul_eq_mul, mul_zero, zero_add]; field_simp
  rw [e1] at hc
  simp only [smul_eq_mul, add_zero, sub_zero, Real.one_rpow, sub_self, mul_zero, zero_add] at hc
  have hc2 := mul_le_mul_of_nonneg_left hc (show 0 ≤ p by linarith)
  have e2 : 2 * (2 ^ p - 2) * ξ = ξ / ζ * (2 * (2 ^ p - 2) * ζ) := by field_simp
  have a3 : k' ξ ≤ ξ / ζ * k' ζ := by
    simp only [hk']
    rw [e2]
    linarith
  have a4 : ξ / ζ * k' ζ < 0 := mul_neg_of_pos_of_neg hb0 a2
  linarith

lemma sr_two_point (p c : ℝ) (hp1 : 1 < p) (hp2 : p < 2) (hc : c = 2 ^ p * (2 ^ p - 2))
    (X Y : ℝ) (hY : 0 < Y) (hXY : Y ≤ X) :
    X ^ p + Y ^ p + c * (X * Y / (X + Y)) ^ p ≤ (X + Y) ^ p := by
  have hX : 0 < X := hY.trans_le hXY
  set Z := (X + Y) / 2 with hZ
  have hZ0 : 0 < Z := by positivity
  set s := (X - Y) / (X + Y) with hs
  have hs0 : 0 ≤ s := div_nonneg (by linarith) (by linarith)
  have hs1 : s < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have e1 : X = Z * (1 + s) := by rw [hZ, hs]; field_simp; ring
  have e2 : Y = Z * (1 - s) := by rw [hZ, hs]; field_simp; ring
  have e3 : X * Y / (X + Y) = Z * ((1 - s ^ 2) / 2) := by rw [hZ, hs]; field_simp; ring
  have e4 : X + Y = Z * 2 := by rw [hZ]; ring
  have hs2 : 0 ≤ 1 - s ^ 2 := by nlinarith
  have hs3 : 1 - s ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
  have h2p : (0:ℝ) < 2 ^ p := Real.rpow_pos_of_pos two_pos p
  have h2p2 : (2:ℝ) ≤ 2 ^ p := by
    calc (2:ℝ) = 2 ^ (1:ℝ) := (Real.rpow_one 2).symm
      _ ≤ 2 ^ p := Real.rpow_le_rpow_of_exponent_le one_le_two hp1.le
  have t1 : X ^ p = Z ^ p * (1 + s) ^ p := by
    conv_lhs => rw [e1]
    exact Real.mul_rpow hZ0.le (by linarith)
  have t2 : Y ^ p = Z ^ p * (1 - s) ^ p := by
    conv_lhs => rw [e2]
    exact Real.mul_rpow hZ0.le (by linarith)
  have t3 : (X * Y / (X + Y)) ^ p = Z ^ p * ((1 - s ^ 2) ^ p / 2 ^ p) := by
    rw [e3, Real.mul_rpow hZ0.le (by linarith), Real.div_rpow hs2 two_pos.le]
  have t4 : (X + Y) ^ p = Z ^ p * 2 ^ p := by
    rw [e4, Real.mul_rpow hZ0.le two_pos.le]
  rw [t1, t2, t3, t4]
  have k1 := sr_key p hp1 hp2 s hs0 hs1.le
  have k2 : (1 - s ^ 2) ^ p ≤ 1 - s ^ 2 := by
    rcases hs2.eq_or_lt with h | h
    · rw [← h, Real.zero_rpow (by linarith)]
    · calc (1 - s ^ 2) ^ p ≤ (1 - s ^ 2) ^ (1:ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge h hs3 hp1.le
        _ = _ := Real.rpow_one _
  have k3 : c * ((1 - s ^ 2) ^ p / 2 ^ p) = (2 ^ p - 2) * (1 - s ^ 2) ^ p := by
    rw [hc]; field_simp
  have k4 := mul_le_mul_of_nonneg_left k2 (show (0:ℝ) ≤ 2 ^ p - 2 by linarith)
  have k5 : (1 + s) ^ p + (1 - s) ^ p + c * ((1 - s ^ 2) ^ p / 2 ^ p) ≤ 2 ^ p := by
    rw [k3]; linarith
  have := mul_le_mul_of_nonneg_left k5 (Real.rpow_pos_of_pos hZ0 p).le
  calc _ = Z ^ p * ((1 + s) ^ p + (1 - s) ^ p + c * ((1 - s ^ 2) ^ p / 2 ^ p)) := by ring
    _ ≤ _ := this

lemma sr_rr (p x : ℝ) (hp : 0 < p) (hx : 0 ≤ x) : (x ^ (1 / p)) ^ p = x := by
  rw [← Real.rpow_mul hx, one_div_mul_cancel hp.ne', Real.rpow_one]

lemma sr_rr' (p x : ℝ) (hp : 0 < p) (hx : 0 ≤ x) : (x ^ p) ^ (1 / p) = x := by
  rw [← Real.rpow_mul hx, mul_one_div_cancel hp.ne', Real.rpow_one]

lemma sr_root_le (p z L : ℝ) (hp : 0 < p) (hz : 0 ≤ z) (hL : 0 ≤ L) (h : z ≤ L ^ p) :
    z ^ (1 / p) ≤ L := by
  rw [← sr_rr' p L hp hL]
  exact Real.rpow_le_rpow hz h (by positivity)

lemma sr_min2 (p c : ℝ) (hp1 : 1 < p) (hp2 : p < 2) (hc0 : 0 < c) (hc : c = 2 ^ p * (2 ^ p - 2))
    (x y B : ℝ) (hx : 0 < x) (hy : 0 < y) (hB : 0 < B) :
    min (x + B + y) (c * x * y / B) ≤ (x ^ (1 / p) + y ^ (1 / p)) ^ p := by
  have hp0 : 0 < p := by linarith
  set X := x ^ (1 / p) with hX
  set Y := y ^ (1 / p) with hY
  have hX0 : 0 < X := Real.rpow_pos_of_pos hx _
  have hY0 : 0 < Y := Real.rpow_pos_of_pos hy _
  have ex : X ^ p = x := sr_rr p x hp0 hx.le
  have ey : Y ^ p = y := sr_rr p y hp0 hy.le
  have tp : X ^ p + Y ^ p + c * (X * Y / (X + Y)) ^ p ≤ (X + Y) ^ p := by
    rcases le_total Y X with h | h
    · exact sr_two_point p c hp1 hp2 hc X Y hY0 h
    · have := sr_two_point p c hp1 hp2 hc Y X hX0 h
      rw [add_comm X Y, mul_comm X Y, add_comm (X ^ p)]; exact this
  have hXY : 0 < (X * Y / (X + Y)) ^ p := by positivity
  rcases le_total B (c * (X * Y / (X + Y)) ^ p) with h | h
  · refine (min_le_left _ _).trans ?_
    rw [ex, ey] at tp; linarith
  · refine (min_le_right _ _).trans ?_
    rw [div_le_iff₀ hB]
    have e : c * x * y = (X + Y) ^ p * (c * (X * Y / (X + Y)) ^ p) := by
      rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow hX0.le hY0.le, ex, ey]
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left h (by positivity)

/-! ### The optimal cost as a recursion over lists -/

noncomputable def srV (c : ℝ) : ℝ → List (ℝ × ℝ) → ℝ
  | x, [] => x
  | x, (B, y) :: l => min (srV c (x + B + y) l) (c * x * srV c y l / B)

def srPos (l : List (ℝ × ℝ)) : Prop := ∀ q ∈ l, 0 < q.1 ∧ 0 < q.2

noncomputable def srS (p : ℝ) (l : List (ℝ × ℝ)) : ℝ := (l.map (fun q => q.2 ^ (1 / p))).sum

noncomputable def srT (l : List (ℝ × ℝ)) : ℝ := (l.map (fun q => q.1 + q.2)).sum

lemma srPos_cons {B y : ℝ} {l : List (ℝ × ℝ)} : srPos ((B, y) :: l) ↔ (0 < B ∧ 0 < y) ∧ srPos l := by
  simp [srPos]

lemma srPos_append {l₁ l₂ : List (ℝ × ℝ)} : srPos (l₁ ++ l₂) ↔ srPos l₁ ∧ srPos l₂ := by
  simp only [srPos, List.mem_append, or_imp, forall_and]
  exact and_and_and_comm

lemma srS_cons (p B y : ℝ) (l : List (ℝ × ℝ)) : srS p ((B, y) :: l) = y ^ (1 / p) + srS p l := by
  simp [srS]

lemma srS_append (p : ℝ) (l₁ l₂ : List (ℝ × ℝ)) : srS p (l₁ ++ l₂) = srS p l₁ + srS p l₂ := by
  simp [srS]

lemma srT_cons (B y : ℝ) (l : List (ℝ × ℝ)) : srT ((B, y) :: l) = B + y + srT l := by
  simp [srT]

lemma srS_nonneg (p : ℝ) (l : List (ℝ × ℝ)) (hl : srPos l) : 0 ≤ srS p l := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
  exact Real.rpow_nonneg (hl q hq).2.le _

lemma srT_nonneg (l : List (ℝ × ℝ)) (hl : srPos l) : 0 ≤ srT l := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
  have := hl q hq
  linarith

lemma srV_pos (c : ℝ) (hc : 0 < c) (l : List (ℝ × ℝ)) (hl : srPos l) :
    ∀ x, 0 < x → 0 < srV c x l := by
  induction l with
  | nil => intro x hx; exact hx
  | cons q l ih =>
    obtain ⟨B, y⟩ := q
    obtain ⟨⟨hB, hy⟩, hl'⟩ := srPos_cons.1 hl
    intro x hx
    have h1 := ih hl' (x + B + y) (by positivity)
    have h2 := ih hl' y hy
    exact lt_min h1 (by positivity)

lemma srV_mono (c : ℝ) (hc : 0 < c) (l : List (ℝ × ℝ)) (hl : srPos l) :
    ∀ x x', x ≤ x' → srV c x l ≤ srV c x' l := by
  induction l with
  | nil => intro x x' hx; exact hx
  | cons q l ih =>
    obtain ⟨B, y⟩ := q
    obtain ⟨⟨hB, hy⟩, hl'⟩ := srPos_cons.1 hl
    intro x x' hx
    have h2 := srV_pos c hc l hl' y hy
    apply min_le_min (ih hl' _ _ (by linarith))
    apply div_le_div_of_nonneg_right _ hB.le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hc.le) h2.le

lemma srV_cont (c : ℝ) (l : List (ℝ × ℝ)) : Continuous (fun x => srV c x l) := by
  induction l with
  | nil => exact continuous_id
  | cons q l ih =>
    obtain ⟨B, y⟩ := q
    simp only [srV]
    apply Continuous.min
    · exact ih.comp ((continuous_id.add continuous_const).add continuous_const)
    · exact ((continuous_const.mul continuous_id).mul continuous_const).div_const _

lemma srV_append_le (c : ℝ) (l₁ l₂ : List (ℝ × ℝ)) :
    ∀ x, srV c x (l₁ ++ l₂) ≤ srV c (x + srT l₁) l₂ := by
  induction l₁ with
  | nil => intro x; simp [srT]
  | cons q l ih =>
    obtain ⟨B, y⟩ := q
    intro x
    refine (min_le_left _ _).trans ((ih _).trans (le_of_eq ?_))
    rw [srT_cons]; congr 1; ring

lemma srV_split (c : ℝ) (hc : 0 < c) (B y : ℝ) (l₂ : List (ℝ × ℝ)) (hB : 0 < B) (hy : 0 < y)
    (hl₂ : srPos l₂) (l₁ : List (ℝ × ℝ)) (hl₁ : srPos l₁) :
    ∀ x, 0 < x → srV c x (l₁ ++ (B, y) :: l₂) ≤ c * srV c x l₁ * srV c y l₂ / B := by
  have hv := srV_pos c hc l₂ hl₂ y hy
  induction l₁ with
  | nil => intro x _; exact min_le_right _ _
  | cons q l ih =>
    obtain ⟨B1, y1⟩ := q
    obtain ⟨⟨hB1, hy1⟩, hl'⟩ := srPos_cons.1 hl₁
    intro x hx
    rcases le_total (srV c (x + B1 + y1) l) (c * x * srV c y1 l / B1) with h | h
    · have e : srV c x ((B1, y1) :: l) = srV c (x + B1 + y1) l := min_eq_left h
      rw [e]
      exact (min_le_left _ _).trans (ih hl' _ (by positivity))
    · have e : srV c x ((B1, y1) :: l) = c * x * srV c y1 l / B1 := min_eq_right h
      rw [e]
      refine (min_le_right _ _).trans ?_
      have h2 := ih hl' y1 hy1
      calc c * x * srV c y1 (l ++ (B, y) :: l₂) / B1
          ≤ c * x * (c * srV c y1 l * srV c y l₂ / B) / B1 := by
            apply div_le_div_of_nonneg_right _ hB1.le
            exact mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by field_simp

/-- the first block of an optimal selection -/
lemma srV_ext (c : ℝ) (hc : 0 < c) (l : List (ℝ × ℝ)) (hl : srPos l) :
    ∀ x, 0 < x → ∃ l₁ rest, l = l₁ ++ rest ∧ ∀ w l₀, 0 < w → srPos l₀ →
      srV c w l₀ < x + srT l₁ → srV c w (l₀ ++ rest) < srV c x l := by
  induction l with
  | nil =>
    intro x _
    refine ⟨[], [], rfl, fun w l₀ _ _ h => ?_⟩
    simpa [srT, srV] using h
  | cons q l ih =>
    obtain ⟨B, y⟩ := q
    obtain ⟨⟨hB, hy⟩, hl'⟩ := srPos_cons.1 hl
    intro x hx
    rcases le_total (srV c (x + B + y) l) (c * x * srV c y l / B) with h | h
    · have e : srV c x ((B, y) :: l) = srV c (x + B + y) l := min_eq_left h
      obtain ⟨l₁, rest, hlr, hh⟩ := ih hl' (x + B + y) (by positivity)
      refine ⟨(B, y) :: l₁, rest, by rw [hlr]; rfl, fun w l₀ hw hl₀ hlt => ?_⟩
      rw [e]
      apply hh w l₀ hw hl₀
      rw [srT_cons] at hlt
      linarith
    · have e : srV c x ((B, y) :: l) = c * x * srV c y l / B := min_eq_right h
      refine ⟨[], (B, y) :: l, rfl, fun w l₀ hw hl₀ hlt => ?_⟩
      rw [e]
      refine (srV_split c hc B y l hB hy hl' l₀ hl₀ w hw).trans_lt ?_
      have hv := srV_pos c hc l hl' y hy
      have : srV c w l₀ < x := by simpa [srT] using hlt
      apply div_lt_div_of_pos_right _ hB
      exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left this hc) hv

def srIH (p c : ℝ) (n : ℕ) : Prop := ∀ l : List (ℝ × ℝ), l.length < n → srPos l → ∀ x, 0 < x →
  srV c x l ≤ (x ^ (1 / p) + srS p l) ^ p

lemma srV_goodA (p c : ℝ) (hp : 0 < p) (hc : 0 < c) (x B1 y1 B2 y2 : ℝ) (l : List (ℝ × ℝ))
    (IH : srIH p c (l.length + 2)) (hx : 0 < x)
    (hl : srPos ((B1, y1) :: (B2, y2) :: l))
    (h : srV c (y1 + B2 + y2) l ≤ c * y1 * srV c y2 l / B2) :
    srV c x ((B1, y1) :: (B2, y2) :: l) ≤
      (x ^ (1 / p) + srS p ((B1, y1) :: (B2, y2) :: l)) ^ p := by
  obtain ⟨⟨hB1, hy1⟩, hl2⟩ := srPos_cons.1 hl
  obtain ⟨⟨hB2, hy2⟩, hl3⟩ := srPos_cons.1 hl2
  obtain ⟨l₁, rest, rfl, hext⟩ := srV_ext c hc l hl3 (y1 + B2 + y2) (by positivity)
  obtain ⟨hp1, hpr⟩ := srPos_append.1 hl3
  have hbl : srPos ((B2, y2) :: l₁) := srPos_cons.2 ⟨⟨hB2, hy2⟩, hp1⟩
  have hT := srT_nonneg _ hbl
  set y' := y1 + srT ((B2, y2) :: l₁) with hy'
  have hy'0 : 0 < y' := by positivity
  have hb : y' ≤ srV c y1 ((B2, y2) :: l₁) := by
    by_contra hcon
    push Not at hcon
    have h1 := hext y1 ((B2, y2) :: l₁) hy1 hbl (by rw [hy', srT_cons] at hcon; linarith)
    have e : srV c y1 ((B2, y2) :: l₁ ++ rest) = srV c (y1 + B2 + y2) (l₁ ++ rest) :=
      min_eq_left h
    rw [e] at h1
    exact lt_irrefl _ h1
  have h2 := hb.trans (IH ((B2, y2) :: l₁) (by simp) hbl y1 hy1)
  have hS1 := srS_nonneg p _ hbl
  have hSr := srS_nonneg p _ hpr
  have h3 : y' ^ (1 / p) ≤ y1 ^ (1 / p) + srS p ((B2, y2) :: l₁) :=
    sr_root_le p _ _ hp hy'0.le (by positivity) h2
  have h4 : srV c x ((B1, y1) :: (B2, y2) :: (l₁ ++ rest)) ≤ srV c x ((B1, y') :: rest) := by
    apply min_le_min
    · refine (srV_append_le c ((B2, y2) :: l₁) rest (x + B1 + y1)).trans (le_of_eq ?_)
      congr 1; rw [hy']; ring
    · apply div_le_div_of_nonneg_right _ hB1.le
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact srV_append_le c ((B2, y2) :: l₁) rest y1
  refine h4.trans ((IH ((B1, y') :: rest) (by simp)
    (srPos_cons.2 ⟨⟨hB1, hy'0⟩, hpr⟩) x hx).trans ?_)
  apply Real.rpow_le_rpow _ _ hp.le
  · rw [srS_cons]; positivity
  · rw [srS_cons, srS_cons, srS_cons, srS_append]
    rw [srS_cons] at h3
    linarith

lemma srV_goodB (p c : ℝ) (hp : 0 < p) (hc : 0 < c) (x B1 y1 B2 y2 : ℝ) (l : List (ℝ × ℝ))
    (h2pt : min (x + B1 + y1) (c * x * y1 / B1) ≤ (x ^ (1 / p) + y1 ^ (1 / p)) ^ p)
    (IH : srIH p c (l.length + 2)) (hx : 0 < x)
    (hl : srPos ((B1, y1) :: (B2, y2) :: l))
    (h : x + B1 + y1 ≤ c * x * y1 / B1) :
    srV c x ((B1, y1) :: (B2, y2) :: l) ≤
      (x ^ (1 / p) + srS p ((B1, y1) :: (B2, y2) :: l)) ^ p := by
  obtain ⟨⟨hB1, hy1⟩, hl2⟩ := srPos_cons.1 hl
  rw [min_eq_left h] at h2pt
  have h3 : (x + B1 + y1) ^ (1 / p) ≤ x ^ (1 / p) + y1 ^ (1 / p) :=
    sr_root_le p _ _ hp (by positivity) (by positivity) h2pt
  have hS := srS_nonneg p _ hl2
  refine (min_le_left _ _).trans ((IH ((B2, y2) :: l) (by simp) hl2 _ (by positivity)).trans ?_)
  apply Real.rpow_le_rpow (by positivity) _ hp.le
  rw [srS_cons p B1]
  linarith

lemma srV_core (p c : ℝ) (hp : 0 < p) (hc : 0 < c)
    (h2 : ∀ x y B, 0 < x → 0 < y → 0 < B →
      min (x + B + y) (c * x * y / B) ≤ (x ^ (1 / p) + y ^ (1 / p)) ^ p) :
    ∀ n, srIH p c n := by
  intro n
  induction n with
  | zero => intro l h; simp at h
  | succ n ih =>
    intro l hlen hl x hx
    rcases Nat.lt_succ_iff_lt_or_eq.1 hlen with hlt | heq
    · exact ih l hlt hl x hx
    match l, heq, hl with
    | [], _, _ => simpa [srV, srS] using (sr_rr p x hp hx.le).ge
    | [(B, y)], _, hl =>
      obtain ⟨⟨hB, hy⟩, _⟩ := srPos_cons.1 hl
      have := h2 x y B hx hy hB
      simpa [srV, srS] using this
    | (B1, y1) :: (B2, y2) :: l, heq, hl =>
      obtain ⟨⟨hB1, hy1⟩, hl2⟩ := srPos_cons.1 hl
      obtain ⟨⟨hB2, hy2⟩, hl3⟩ := srPos_cons.1 hl2
      have IH : srIH p c (l.length + 2) := by
        have : l.length + 2 = n := by simpa using heq
        rw [this]; exact ih
      by_cases hA : srV c (y1 + B2 + y2) l ≤ c * y1 * srV c y2 l / B2
      · exact srV_goodA p c hp hc x B1 y1 B2 y2 l IH hx hl hA
      by_cases hB : x + B1 + y1 ≤ c * x * y1 / B1
      · exact srV_goodB p c hp hc x B1 y1 B2 y2 l (h2 x y1 B1 hx hy1 hB1) IH hx hl hB
      push Not at hA hB
      have hv2 := srV_pos c hc l hl3 y2 hy2
      set v := srV c y2 l with hv
      -- it suffices to find a better pair of checkpoints
      have key : ∀ P R : ℝ, 0 < P → 0 < R → P * R = B1 * B2 → B1 + B2 ≤ P + R →
          c * y1 * v / R ≤ srV c (y1 + R + y2) l → c * x * y1 / P ≤ x + P + y1 →
          (srV c (y1 + R + y2) l ≤ c * y1 * v / R ∨ x + P + y1 ≤ c * x * y1 / P) →
          srV c x ((B1, y1) :: (B2, y2) :: l) ≤
            (x ^ (1 / p) + srS p ((B1, y1) :: (B2, y2) :: l)) ^ p := by
        intro P R hP hR hPR hs k1 k2 k3
        have hl' : srPos ((P, y1) :: (R, y2) :: l) :=
          srPos_cons.2 ⟨⟨hP, hy1⟩, srPos_cons.2 ⟨⟨hR, hy2⟩, hl3⟩⟩
        have hle : srV c x ((P, y1) :: (R, y2) :: l) ≤
            (x ^ (1 / p) + srS p ((B1, y1) :: (B2, y2) :: l)) ^ p := by
          have e : srS p ((B1, y1) :: (B2, y2) :: l) = srS p ((P, y1) :: (R, y2) :: l) := by
            simp only [srS_cons]
          rw [e]
          rcases k3 with k3 | k3
          · exact srV_goodA p c hp hc x P y1 R y2 l IH hx hl' k3
          · exact srV_goodB p c hp hc x P y1 R y2 l (h2 x y1 P hx hy1 hP) IH hx hl' k3
        refine le_trans ?_ hle
        have t1 : srV c x ((B1, y1) :: (B2, y2) :: l) ≤ srV c (x + B1 + y1 + B2 + y2) l :=
          (min_le_left _ _).trans (min_le_left _ _)
        have t2 : srV c x ((B1, y1) :: (B2, y2) :: l) ≤ c * x * (c * y1 * v / B2) / B1 := by
          refine (min_le_right _ _).trans ?_
          apply div_le_div_of_nonneg_right _ hB1.le
          exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        have e2 : c * x * (c * y1 * v / B2) / B1 = c * x * (c * y1 * v / R) / P := by
          rw [mul_div_assoc', mul_div_assoc', div_div, div_div, mul_comm R P, hPR, mul_comm B2 B1]
        rw [e2] at t2
        refine le_min (le_min ?_ ?_) ?_
        · exact t1.trans (srV_mono c hc l hl3 _ _ (by linarith))
        · refine t2.trans ?_
          have := mul_le_mul_of_nonneg_left k2 (show 0 ≤ c * v / R by positivity)
          calc _ = c * v / R * (c * x * y1 / P) := by field_simp
            _ ≤ _ := this
            _ = _ := by ring
        · refine t2.trans ?_
          apply div_le_div_of_nonneg_right _ hP.le
          exact mul_le_mul_of_nonneg_left (le_min k1 le_rfl) (by positivity)
      have hVcont := srV_cont c l
      rcases le_total B2 B1 with hBB | hBB
      · -- increase B1, decrease B2
        set M := srV c (y1 + B2 + y2) l with hM
        set U := M / (c * y1 * v / B2) with hU
        have hq0 : 0 < c * y1 * v / B2 := by positivity
        have hU1 : 1 ≤ U := by rw [hU, le_div_iff₀ hq0]; linarith
        have hcont : ContinuousOn
            (fun u : ℝ => srV c (y1 + B2 / u + y2) l - c * y1 * v / B2 * u) (Set.Icc 1 U) := by
          apply ContinuousOn.sub
          · apply hVcont.comp_continuousOn
            apply ContinuousOn.add _ continuousOn_const
            apply continuousOn_const.add
            exact continuousOn_const.div continuousOn_id
              (fun u hu => (lt_of_lt_of_le one_pos hu.1).ne')
          · exact continuousOn_const.mul continuousOn_id
        have hivt := intermediate_value_Icc' hU1 hcont
        have h0 : (0:ℝ) ∈ Set.Icc (srV c (y1 + B2 / U + y2) l - c * y1 * v / B2 * U)
            (srV c (y1 + B2 / 1 + y2) l - c * y1 * v / B2 * 1) := by
          constructor
          · have e : c * y1 * v / B2 * U = M := by rw [hU]; field_simp
            rw [e]
            have : B2 / U ≤ B2 := div_le_self hB2.le hU1
            have := srV_mono c hc l hl3 (y1 + B2 / U + y2) (y1 + B2 + y2) (by linarith)
            linarith
          · rw [div_one, mul_one]; linarith
        obtain ⟨u, hu, hue⟩ := hivt h0
        have hu0 : 0 < u := by linarith [hu.1]
        have hueq : srV c (y1 + B2 / u + y2) l = c * y1 * v / (B2 / u) := by
          have : c * y1 * v / (B2 / u) = c * y1 * v / B2 * u := by field_simp
          rw [this]
          simp only at hue
          linarith
        have hu1 := hu.1
        refine key (B1 * u) (B2 / u) (by positivity) (by positivity) (by field_simp) ?_
          hueq.ge ?_ (Or.inl hueq.le)
        · have h5 : B2 / u ≤ B2 := div_le_self hB2.le hu1
          have h6 : B1 * u + B2 / u - (B1 + B2) = (u - 1) * (B1 - B2 / u) := by field_simp; ring
          have h7 : 0 ≤ (u - 1) * (B1 - B2 / u) := mul_nonneg (by linarith) (by linarith)
          linarith
        · have h5 : B1 ≤ B1 * u := by nlinarith
          have h6 : c * x * y1 / (B1 * u) ≤ c * x * y1 / B1 :=
            div_le_div_of_nonneg_left (by positivity) hB1 h5
          linarith
      · -- decrease B1, increase B2
        set U := (x + B1 + y1) * B1 / (c * x * y1) with hU
        have hq0 : 0 < c * x * y1 := by positivity
        have hB' : c * x * y1 < (x + B1 + y1) * B1 := by rwa [div_lt_iff₀ hB1] at hB
        have hU1 : 1 ≤ U := by rw [hU, le_div_iff₀ hq0]; linarith
        have hU0 : 0 < U := by linarith
        have hcont : ContinuousOn
            (fun u : ℝ => (x + B1 / u + y1) * (B1 / u) - c * x * y1) (Set.Icc 1 U) := by
          have hd : ContinuousOn (fun u : ℝ => B1 / u) (Set.Icc 1 U) :=
            continuousOn_const.div continuousOn_id
              (fun u hu => (lt_of_lt_of_le one_pos hu.1).ne')
          exact (((continuousOn_const.add hd).add continuousOn_const).mul hd).sub continuousOn_const
        have hivt := intermediate_value_Icc' hU1 hcont
        have h0 : (0:ℝ) ∈ Set.Icc ((x + B1 / U + y1) * (B1 / U) - c * x * y1)
            ((x + B1 / 1 + y1) * (B1 / 1) - c * x * y1) := by
          constructor
          · have e : (x + B1 + y1) * (B1 / U) = c * x * y1 := by rw [hU]; field_simp
            have h5 : B1 / U ≤ B1 := div_le_self hB1.le hU1
            have := mul_le_mul_of_nonneg_right (show x + B1 / U + y1 ≤ x + B1 + y1 by linarith)
              (show 0 ≤ B1 / U by positivity)
            linarith
          · rw [div_one]; linarith
        obtain ⟨u, hu, hue⟩ := hivt h0
        have hu0 : 0 < u := by linarith [hu.1]
        have hu1 := hu.1
        have hueq : x + B1 / u + y1 = c * x * y1 / (B1 / u) := by
          rw [eq_div_iff (by positivity)]
          simp only at hue
          linarith
        refine key (B1 / u) (B2 * u) (by positivity) (by positivity) (by field_simp) ?_
          ?_ hueq.ge (Or.inr hueq.le)
        · have h5 : B1 / u ≤ B1 := div_le_self hB1.le hu1
          have h6 : B1 / u + B2 * u - (B1 + B2) = (u - 1) * (B2 - B1 / u) := by field_simp; ring
          have h7 : 0 ≤ (u - 1) * (B2 - B1 / u) := mul_nonneg (by linarith) (by linarith)
          linarith
        · have h5 : B2 ≤ B2 * u := by nlinarith
          have h6 : c * y1 * v / (B2 * u) ≤ c * y1 * v / B2 :=
            div_le_div_of_nonneg_left (by positivity) hB2 h5
          have := srV_mono c hc l hl3 (y1 + B2 + y2) (y1 + B2 * u + y2) (by linarith)
          linarith

lemma srV_bound (p c : ℝ) (hp : 0 < p) (hc : 0 < c)
    (h2 : ∀ x y B, 0 < x → 0 < y → 0 < B →
      min (x + B + y) (c * x * y / B) ≤ (x ^ (1 / p) + y ^ (1 / p)) ^ p)
    (l : List (ℝ × ℝ)) (hl : srPos l) (x : ℝ) (hx : 0 < x) :
    srV c x l ≤ (x ^ (1 / p) + srS p l) ^ p :=
  srV_core p c hp hc h2 (l.length + 1) l (Nat.lt_succ_self _) hl x hx

lemma sr_pOf (c : ℝ) (hc1 : 1 ≤ c) (hc2 : c ≤ 2) : 5 / 4 ≤ pOf c ∧ pOf c < 2 ∧
    c = 2 ^ pOf c * (2 ^ pOf c - 2) := by
  have hs1 : (7:ℝ) / 5 ≤ Real.sqrt (1 + c) := by
    apply Real.le_sqrt_of_sq_le; norm_num; linarith
  have hs2 : Real.sqrt (1 + c) < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith
  have hpos : 0 < 1 + Real.sqrt (1 + c) := by linarith
  have e : (2:ℝ) ^ pOf c = 1 + Real.sqrt (1 + c) :=
    Real.rpow_logb two_pos (by norm_num) hpos
  refine ⟨?_, ?_, ?_⟩
  · unfold pOf
    rw [Real.le_logb_iff_rpow_le (by norm_num) hpos]
    have h1 : (2:ℝ) ^ (5/4:ℝ) ≤ 12 / 5 := by
      have h : ((2:ℝ) ^ (5/4:ℝ)) ^ 4 = 32 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      by_contra hcon
      push Not at hcon
      have := pow_lt_pow_left₀ hcon (by norm_num) (show 4 ≠ 0 by norm_num)
      rw [h] at this
      norm_num at this
    linarith
  · unfold pOf
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) hpos]
    norm_num
    linarith
  · rw [e]
    have := Real.sq_sqrt (show 0 ≤ 1 + c by linarith)
    nlinarith

/-! ### Finite sets of checkpoints -/

lemma sr_tail_succ (r : ℕ) (g B : ℕ → ℝ) (T : Finset ℕ) (hT : T ⊆ Finset.Icc 1 r) :
    costTail (r + 1) g B T = costTail r g B T + (g (r + 1) + B (r + 1)) := by
  unfold costTail
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_Icc_succ_top (by omega), if_pos]
  intro t ht
  have := (Finset.mem_Icc.1 (hT ht)).2
  omega

lemma sr_tail_zero (r : ℕ) (g B : ℕ → ℝ) (T : Finset ℕ) (hT : r ∈ T) :
    costTail r g B T = 0 := by
  unfold costTail
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_filter, Finset.mem_Icc] at hi
  have := hi.2 r hT
  omega

lemma sr_tail_nonneg (r : ℕ) (g B : ℕ → ℝ) (T : Finset ℕ)
    (hg : ∀ j ∈ Finset.Icc 1 r, 0 ≤ g j) (hB : ∀ j ∈ Finset.Icc 1 r, 0 ≤ B j) :
    0 ≤ costTail r g B T := by
  unfold costTail
  apply Finset.sum_nonneg
  intro i hi
  have hi' := (Finset.mem_filter.1 hi).1
  exact add_nonneg (hg i hi') (hB i hi')

lemma sr_tail_decomp (g B : ℕ → ℝ) (U : Finset ℕ) (t : ℕ) (hU : U ⊆ Finset.Icc 1 t) (s : ℕ)
    (hs : t + 1 ≤ s) :
    costTail s g B U = costTail t g B U + (g (t + 1) + B (t + 1)) +
      costTail s g B (insert (t + 1) U) := by
  induction s, hs using Nat.le_induction with
  | base => rw [sr_tail_succ t g B U hU, sr_tail_zero _ g B _ (Finset.mem_insert_self _ _), add_zero]
  | succ s hs ih =>
    rw [sr_tail_succ s g B U (hU.trans (Finset.Icc_subset_Icc_right (by omega))),
      sr_tail_succ s g B (insert (t + 1) U), ih]
    · ring
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact Finset.mem_Icc.2 ⟨by omega, hs⟩
      · have := Finset.mem_Icc.1 (hU hx)
        exact Finset.mem_Icc.2 ⟨this.1, by omega⟩

/-- the gap sum at a new last checkpoint -/
lemma sr_sT_top (r : ℕ) (g B : ℕ → ℝ) (T : Finset ℕ) (hT : T ⊆ Finset.Icc 1 r) :
    sTilde g B (insert (r + 1) T) (r + 1) = g (r + 1) + costTail r g B T := by
  unfold sTilde costTail
  congr 1
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext i
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc, Finset.mem_insert]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨h1, by omega⟩, fun t ht => h3 t (Or.inr ht) ?_⟩
    have := (Finset.mem_Icc.1 (hT ht)).2
    omega
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨h1, by omega⟩, fun t ht h4 => ?_⟩
    rcases ht with rfl | ht
    · omega
    · exact h3 t ht

/-- gap sums only see the selected positions below; and only from the last one on -/
lemma sr_sT_congr (g B : ℕ → ℝ) (T T' : Finset ℕ) (j t : ℕ) (htj : t < j) (ht : t ∈ T) (ht' : t ∈ T')
    (h : ∀ x, t < x → x < j → (x ∈ T ↔ x ∈ T')) : sTilde g B T j = sTilde g B T' j := by
  unfold sTilde
  congr 1
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext i
  simp only [Finset.mem_filter, Finset.mem_Ico]
  refine and_congr_right (fun hi => ?_)
  constructor
  · intro H x hx hxj
    by_cases hxt : t < x
    · exact H x ((h x hxt hxj).2 hx) hxj
    · have := H t ht htj
      omega
  · intro H x hx hxj
    by_cases hxt : t < x
    · exact H x ((h x hxt hxj).1 hx) hxj
    · have := H t ht' htj
      omega

lemma sr_sT_congr' (g B : ℕ → ℝ) (T T' : Finset ℕ) (j : ℕ)
    (h : ∀ x, x < j → (x ∈ T ↔ x ∈ T')) : sTilde g B T j = sTilde g B T' j := by
  unfold sTilde
  congr 1
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext i
  simp only [Finset.mem_filter, Finset.mem_Ico]
  refine and_congr_right (fun hi => ?_)
  constructor
  · intro H x hx hxj; exact H x ((h x hxj).2 hx) hxj
  · intro H x hx hxj; exact H x ((h x hxj).1 hx) hxj

lemma sr_P_insert (a c : ℝ) (r : ℕ) (g B : ℕ → ℝ) (T : Finset ℕ) (hT : T ⊆ Finset.Icc 1 r) :
    costP a c g B (insert (r + 1) T) =
      costP a c g B T * (B (r + 1) / (c * (a + (g (r + 1) + costTail r g B T)))) := by
  have hn : r + 1 ∉ T := fun h => by have := (Finset.mem_Icc.1 (hT h)).2; omega
  unfold costP
  rw [Finset.prod_insert hn, sr_sT_top r g B T hT, mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [sr_sT_congr' g B (insert (r + 1) T) T j]
  intro x hx
  have := (Finset.mem_Icc.1 (hT hj)).2
  rw [Finset.mem_insert]
  constructor
  · rintro (h | h)
    · omega
    · exact h
  · exact Or.inr

lemma sr_sT_nonneg (r : ℕ) (g B : ℕ → ℝ) (T : Finset ℕ) (j : ℕ) (hj : j ∈ Finset.Icc 1 r)
    (hg : ∀ j ∈ Finset.Icc 1 r, 0 ≤ g j) (hB : ∀ j ∈ Finset.Icc 1 r, 0 ≤ B j) :
    0 ≤ sTilde g B T j := by
  unfold sTilde
  refine add_nonneg (hg j hj) (Finset.sum_nonneg ?_)
  intro i hi
  have hi' := Finset.mem_Ico.1 (Finset.mem_filter.1 hi).1
  have hi2 : i ∈ Finset.Icc 1 r :=
    Finset.mem_Icc.2 ⟨hi'.1, hi'.2.le.trans (Finset.mem_Icc.1 hj).2⟩
  exact add_nonneg (hg i hi2) (hB i hi2)

lemma sr_P_pos (a c : ℝ) (ha : 0 < a) (hc : 0 < c) (r : ℕ) (g B : ℕ → ℝ) (T : Finset ℕ)
    (hT : IsCostAdmissible r B T)
    (hg : ∀ j ∈ Finset.Icc 1 r, 0 ≤ g j) (hB : ∀ j ∈ Finset.Icc 1 r, 0 ≤ B j) :
    0 < costP a c g B T := by
  unfold costP
  apply Finset.prod_pos
  intro j hj
  have := sr_sT_nonneg r g B T j (hT.1 hj) hg hB
  have := hT.2 j hj
  positivity

/-- partial sums of the roots -/
noncomputable def srM (a p : ℝ) (g : ℕ → ℝ) (k r : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ioc k r, (a + g i) ^ (1 / p)

lemma srM_succ (a p : ℝ) (g : ℕ → ℝ) (k r : ℕ) (h : k ≤ r) :
    srM a p g k (r + 1) = srM a p g k r + (a + g (r + 1)) ^ (1 / p) := by
  unfold srM; rw [Finset.sum_Ioc_succ_top h]

lemma srM_add (a p : ℝ) (g : ℕ → ℝ) (k j r : ℕ) (h : k ≤ j) (h2 : j ≤ r) :
    srM a p g k j + srM a p g j r = srM a p g k r := by
  unfold srM; exact Finset.sum_Ioc_consecutive _ h h2

lemma srM_nonneg (a p : ℝ) (ha : 0 < a) (g : ℕ → ℝ) (k r r' : ℕ) (hr : r ≤ r')
    (hg : ∀ j ∈ Finset.Icc 1 r', 0 ≤ g j) : 0 ≤ srM a p g k r := by
  unfold srM
  apply Finset.sum_nonneg
  intro i hi
  have := Finset.mem_Ioc.1 hi
  have := hg i (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  positivity

lemma sr_bridge (a c p : ℝ) (ha : 0 < a) (hc : 0 < c) (hp : 1 ≤ p) (g B : ℕ → ℝ) (R : ℕ)
    (hg : ∀ j ∈ Finset.Icc 1 R, 0 ≤ g j) (hB : ∀ j ∈ Finset.Icc 1 R, 0 ≤ B j)
    (k : ℕ) (T₀ : Finset ℕ) (hT₀ : IsCostAdmissible k B T₀) (ht : costTail k g B T₀ = 0)
    (r : ℕ) (hkr : k ≤ r) : r ≤ R →
    ∃ (e : ℝ) (l : List (ℝ × ℝ)), 0 ≤ e ∧ srPos l ∧ ∀ Λ : ℝ, 0 < Λ →
      (Λ + e) ^ (1 / p) + srS p l ≤ Λ ^ (1 / p) + srM a p g k r ∧
      ∃ U, IsCostAdmissible r B U ∧
        costQ a c Λ r g B U ≤ c / costP a c g B T₀ * srV c (Λ + e) l := by
  have hp0 : 0 < p := by linarith
  induction r, hkr using Nat.le_induction with
  | base =>
    intro _
    refine ⟨0, [], le_rfl, by simp [srPos], fun Λ hΛ => ⟨by simp [srS, srM], T₀, hT₀, ?_⟩⟩
    unfold costQ
    rw [ht]
    simp only [add_zero, srV]
    exact le_of_eq (by ring)
  | succ r hkr ih =>
    intro hrR
    obtain ⟨e, l, he, hl, IH⟩ := ih (by omega)
    have hmem : r + 1 ∈ Finset.Icc 1 R := Finset.mem_Icc.2 ⟨by omega, hrR⟩
    have hg1 := hg _ hmem
    have hB1 := hB _ hmem
    have hgr : ∀ j ∈ Finset.Icc 1 r, 0 ≤ g j :=
      fun j hj => hg j (Finset.Icc_subset_Icc_right (by omega) hj)
    have hBr : ∀ j ∈ Finset.Icc 1 r, 0 ≤ B j :=
      fun j hj => hB j (Finset.Icc_subset_Icc_right (by omega) hj)
    have hkR : ∀ j ∈ Finset.Icc 1 k, 0 ≤ g j :=
      fun j hj => hg j (Finset.Icc_subset_Icc_right (by omega) hj)
    have hkB : ∀ j ∈ Finset.Icc 1 k, 0 ≤ B j :=
      fun j hj => hB j (Finset.Icc_subset_Icc_right (by omega) hj)
    have hP0 := sr_P_pos a c ha hc k g B T₀ hT₀ hkR hkB
    have adm : ∀ U, IsCostAdmissible r B U → IsCostAdmissible (r + 1) B U := fun U hU =>
      ⟨hU.1.trans (Finset.Icc_subset_Icc_right (by omega)), hU.2⟩
    -- not selecting `r + 1`
    have skip : ∀ Λ U, IsCostAdmissible r B U →
        costQ a c Λ (r + 1) g B U ≤ costQ a c (Λ + B (r + 1) + (a + g (r + 1))) r g B U := by
      intro Λ U hU
      have hP := sr_P_pos a c ha hc r g B U hU hgr hBr
      unfold costQ
      rw [sr_tail_succ r g B U hU.1]
      apply div_le_div_of_nonneg_right _ hP.le
      apply mul_le_mul_of_nonneg_left _ hc.le
      linarith
    rcases hB1.eq_or_lt with hB0 | hB0
    · refine ⟨a + g (r + 1) + e, l, by positivity, hl, fun Λ hΛ => ?_⟩
      obtain ⟨h1, U, hU, h2⟩ := IH (Λ + (a + g (r + 1))) (by positivity)
      constructor
      · rw [srM_succ a p g k r hkr]
        have := Real.rpow_add_le_add_rpow hΛ.le (show 0 ≤ a + g (r + 1) by positivity)
          (show 0 ≤ 1 / p by positivity) ((div_le_one hp0).2 hp)
        have e1 : Λ + (a + g (r + 1) + e) = Λ + (a + g (r + 1)) + e := by ring
        rw [e1]; linarith
      · refine ⟨U, adm U hU, (skip Λ U hU).trans ?_⟩
        have e1 : Λ + (a + g (r + 1) + e) = Λ + (a + g (r + 1)) + e := by ring
        rw [e1, ← hB0, add_zero]
        exact h2
    · refine ⟨0, (B (r + 1), a + g (r + 1) + e) :: l, le_rfl,
        srPos_cons.2 ⟨⟨hB0, by positivity⟩, hl⟩, fun Λ hΛ => ?_⟩
      have hag : 0 < a + g (r + 1) := by positivity
      constructor
      · obtain ⟨h1, _⟩ := IH (a + g (r + 1)) hag
        rw [srM_succ a p g k r hkr, srS_cons, add_zero]
        linarith
      · rw [add_zero]
        rcases le_total (srV c (Λ + B (r + 1) + (a + g (r + 1) + e)) l)
          (c * Λ * srV c (a + g (r + 1) + e) l / B (r + 1)) with h | h
        · have e1 : srV c Λ ((B (r + 1), a + g (r + 1) + e) :: l) = _ := min_eq_left h
          rw [e1]
          obtain ⟨_, U, hU, h2⟩ := IH (Λ + B (r + 1) + (a + g (r + 1))) (by positivity)
          refine ⟨U, adm U hU, (skip Λ U hU).trans ?_⟩
          rw [show Λ + B (r + 1) + (a + g (r + 1) + e) = Λ + B (r + 1) + (a + g (r + 1)) + e by ring]
          exact h2
        · have e1 : srV c Λ ((B (r + 1), a + g (r + 1) + e) :: l) = _ := min_eq_right h
          rw [e1]
          obtain ⟨_, U, hU, h2⟩ := IH (a + g (r + 1)) hag
          have hP := sr_P_pos a c ha hc r g B U hU hgr hBr
          have hTl := sr_tail_nonneg r g B U hgr hBr
          refine ⟨insert (r + 1) U, ⟨?_, ?_⟩, ?_⟩
          · intro x hx
            rcases Finset.mem_insert.1 hx with rfl | hx
            · exact Finset.mem_Icc.2 ⟨by omega, le_rfl⟩
            · exact (adm U hU).1 hx
          · intro x hx
            rcases Finset.mem_insert.1 hx with rfl | hx
            · exact hB0
            · exact hU.2 x hx
          · have e2 : costQ a c Λ (r + 1) g B (insert (r + 1) U) =
                c * Λ / B (r + 1) * costQ a c (a + g (r + 1)) r g B U := by
              unfold costQ
              rw [sr_tail_zero _ g B _ (Finset.mem_insert_self _ _), sr_P_insert a c r g B U hU.1]
              have : a + (g (r + 1) + costTail r g B U) = a + g (r + 1) + costTail r g B U := by ring
              rw [this]
              have h3 : 0 < a + g (r + 1) + costTail r g B U := by positivity
              field_simp
              ring
            rw [e2]
            calc _ ≤ c * Λ / B (r + 1) * (c / costP a c g B T₀ * srV c (a + g (r + 1) + e) l) :=
                  mul_le_mul_of_nonneg_left h2 (by positivity)
              _ = _ := by ring

lemma sr_br_final (a c p : ℝ) (ha : 0 < a) (hc : 0 < c) (hp : 1 ≤ p)
    (h2 : ∀ x y B, 0 < x → 0 < y → 0 < B →
      min (x + B + y) (c * x * y / B) ≤ (x ^ (1 / p) + y ^ (1 / p)) ^ p)
    (g B : ℕ → ℝ) (r : ℕ)
    (hg : ∀ j ∈ Finset.Icc 1 r, 0 ≤ g j) (hB : ∀ j ∈ Finset.Icc 1 r, 0 ≤ B j)
    (k : ℕ) (T₀ : Finset ℕ) (hT₀ : IsCostAdmissible k B T₀) (ht : costTail k g B T₀ = 0)
    (hkr : k ≤ r) (Λ : ℝ) (hΛ : 0 < Λ) :
    ∃ U, IsCostAdmissible r B U ∧ costQ a c Λ r g B U ≤
      c / costP a c g B T₀ * (Λ ^ (1 / p) + srM a p g k r) ^ p := by
  obtain ⟨e, l, he, hl, H⟩ := sr_bridge a c p ha hc hp g B r hg hB k T₀ hT₀ ht r hkr le_rfl
  obtain ⟨h1, U, hU, h3⟩ := H Λ hΛ
  refine ⟨U, hU, h3.trans ?_⟩
  have hP0 := sr_P_pos a c ha hc k g B T₀ hT₀
    (fun j hj => hg j (Finset.Icc_subset_Icc_right hkr hj))
    (fun j hj => hB j (Finset.Icc_subset_Icc_right hkr hj))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (srV_bound p c (by linarith) hc h2 l hl (Λ + e) (by positivity)).trans ?_
  have hS := srS_nonneg p l hl
  exact Real.rpow_le_rpow (by positivity) h1 (by linarith)

/-! ### Consequences of maximality -/

lemma sr_amgm (A M : ℝ) (n : ℕ) (hA : 0 < A) (hM : 0 ≤ M) :
    A ^ (n + 1) * M ≤ (((n + 1) * A + M) / (n + 2)) ^ (n + 2) := by
  have hn : (0:ℝ) < n + 2 := by positivity
  set G := ((n + 1) * A + M) / ((n:ℝ) + 2) with hG
  have hG0 : 0 ≤ G := by positivity
  have h := one_add_mul_le_pow (show (-2:ℝ) ≤ G / A - 1 by
    have : 0 ≤ G / A := by positivity
    linarith) (n + 2)
  have e1 : 1 + ((n + 2 : ℕ):ℝ) * (G / A - 1) = M / A := by
    rw [hG]; push_cast; field_simp; ring
  have e2 : 1 + (G / A - 1) = G / A := by ring
  rw [e1, e2, div_pow] at h
  have hA2 : 0 < A ^ (n + 2) := by positivity
  rw [le_div_iff₀ hA2] at h
  calc _ = M / A * A ^ (n + 2) := by field_simp; ring
    _ ≤ _ := h

/-- basic data for the block -/
structure SrData (a c p : ℝ) (g B : ℕ → ℝ) (r : ℕ) : Prop where
  ha : 0 < a
  hc : 0 < c
  hp : 1 ≤ p
  h2 : ∀ x y B, 0 < x → 0 < y → 0 < B →
      min (x + B + y) (c * x * y / B) ≤ (x ^ (1 / p) + y ^ (1 / p)) ^ p
  hg : ∀ j ∈ Finset.Icc 1 r, 0 ≤ g j
  hB : ∀ j ∈ Finset.Icc 1 r, 0 ≤ B j

lemma SrData.mono {a c p : ℝ} {g B : ℕ → ℝ} {r : ℕ} (H : SrData a c p g B r) {s : ℕ} (hs : s ≤ r) :
    SrData a c p g B s :=
  ⟨H.ha, H.hc, H.hp, H.h2, fun j hj => H.hg j (Finset.Icc_subset_Icc_right hs hj),
    fun j hj => H.hB j (Finset.Icc_subset_Icc_right hs hj)⟩

lemma srAdm_mono {B : ℕ → ℝ} {U : Finset ℕ} {s r : ℕ} (hs : s ≤ r) (h : IsCostAdmissible s B U) :
    IsCostAdmissible r B U := ⟨h.1.trans (Finset.Icc_subset_Icc_right hs), h.2⟩

lemma srAdm_insert {B : ℕ → ℝ} {U : Finset ℕ} {s : ℕ} (h : IsCostAdmissible s B U)
    (hB : 0 < B (s + 1)) : IsCostAdmissible (s + 1) B (insert (s + 1) U) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact Finset.mem_Icc.2 ⟨by omega, le_rfl⟩
    · exact Finset.Icc_subset_Icc_right (by omega) (h.1 hx)
  · intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hB
    · exact h.2 x hx

lemma sr_P_insert' {a c p : ℝ} {g B : ℕ → ℝ} {s : ℕ} (H : SrData a c p g B (s + 1)) (U : Finset ℕ)
    (hU : IsCostAdmissible s B U) :
    costP a c g B (insert (s + 1) U) = B (s + 1) / costQ a c (a + g (s + 1)) s g B U := by
  have H' := H.mono (Nat.le_succ s)
  have hP := sr_P_pos a c H.ha H.hc s g B U hU H'.hg H'.hB
  have hT := sr_tail_nonneg s g B U H'.hg H'.hB
  have hg1 := H.hg (s + 1) (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)
  have h1 := H.ha
  have h2 := H.hc
  rw [sr_P_insert a c s g B U hU.1]
  unfold costQ
  have e : a + (g (s + 1) + costTail s g B U) = a + g (s + 1) + costTail s g B U := by ring
  rw [e]
  have : 0 < a + g (s + 1) + costTail s g B U := by positivity
  field_simp

lemma sr_Q_pos {a c p : ℝ} {g B : ℕ → ℝ} {s : ℕ} (H : SrData a c p g B s) (U : Finset ℕ)
    (hU : IsCostAdmissible s B U) (Λ : ℝ) (hΛ : 0 < Λ) : 0 < costQ a c Λ s g B U := by
  have hP := sr_P_pos a c H.ha H.hc s g B U hU H.hg H.hB
  have hT := sr_tail_nonneg s g B U H.hg H.hB
  have := H.hc
  unfold costQ; positivity

lemma srM_pos_of_mem {a c p : ℝ} {g B : ℕ → ℝ} {r : ℕ} (H : SrData a c p g B r) (k s : ℕ)
    (hks : k ≤ s) (hs : s + 1 ≤ r) : 0 < srM a p g k (s + 1) := by
  rw [srM_succ a p g k s hks]
  have h1 := srM_nonneg a p H.ha g k s r (by omega) H.hg
  have h2 := H.hg (s + 1) (Finset.mem_Icc.2 ⟨by omega, hs⟩)
  have := H.ha
  positivity

lemma sr_chainC {a c p : ℝ} {g B : ℕ → ℝ} {r : ℕ} (H : SrData a c p g B r)
    (k : ℕ) (T₀ : Finset ℕ) (hT₀ : IsCostAdmissible k B T₀) (ht : costTail k g B T₀ = 0) (n : ℕ) :
    ∀ s, k ≤ s → s ≤ r → ∀ J : Finset ℕ, J.card = n → J ⊆ Finset.Ioc k s → (∀ j ∈ J, 0 < B j) →
      ∀ Λ : ℝ, 0 < Λ → ∃ U, IsCostAdmissible s B U ∧
        costQ a c Λ s g B U * ∏ j ∈ J, B j ≤ c / costP a c g B T₀ * c ^ n *
          (((Λ ^ (1 / p) + srM a p g k s) / (n + 1)) ^ (n + 1)) ^ p := by
  have hp0 : 0 < p := by linarith [H.hp]
  have hc := H.hc
  induction n with
  | zero =>
    intro s hks hsr J hJ _ _ Λ hΛ
    have H' := H.mono hsr
    obtain ⟨U, hU, h⟩ := sr_br_final a c p H.ha H.hc H.hp H.h2 g B s H'.hg H'.hB k T₀ hT₀ ht hks Λ hΛ
    refine ⟨U, hU, ?_⟩
    rw [Finset.card_eq_zero.1 hJ]
    simpa using h
  | succ n ih =>
    intro s hks hsr J hJ hJs hJB Λ hΛ
    have hne : J.Nonempty := Finset.card_pos.1 (by omega)
    set j := J.max' hne with hj
    have hjJ : j ∈ J := Finset.max'_mem _ _
    have hjs := Finset.mem_Ioc.1 (hJs hjJ)
    obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have hBj := hJB j hjJ
    rw [hi] at hBj hjJ hjs
    have Hi := H.mono (show i + 1 ≤ r by omega)
    have Hs := H.mono hsr
    have hgi := H.hg (i + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    have ha := H.ha
    have hag : 0 < a + g (i + 1) := by positivity
    obtain ⟨U', hU', hQ'⟩ := ih i (by omega) (by omega) (J.erase (i + 1))
      (by rw [Finset.card_erase_of_mem hjJ, hJ]; omega)
      (by
        intro x hx
        obtain ⟨hx1, hx2⟩ := Finset.mem_erase.1 hx
        have h1 := Finset.mem_Ioc.1 (hJs hx2)
        have h2 := J.le_max' x hx2
        rw [← hj, hi] at h2
        exact Finset.mem_Ioc.2 ⟨h1.1, by omega⟩)
      (fun x hx => hJB x (Finset.mem_erase.1 hx).2) (a + g (i + 1)) hag
    have hq := sr_Q_pos (Hi.mono (Nat.le_succ i)) U' hU' _ hag
    have hP1 := sr_P_insert' Hi U' hU'
    obtain ⟨U, hU, hQ⟩ := sr_br_final a c p H.ha H.hc H.hp H.h2 g B s Hs.hg Hs.hB (i + 1)
      (insert (i + 1) U') (srAdm_insert hU' hBj)
      (sr_tail_zero _ g B _ (Finset.mem_insert_self _ _)) (by omega) Λ hΛ
    refine ⟨U, hU, ?_⟩
    rw [hP1] at hQ
    set q' := costQ a c (a + g (i + 1)) i g B U'
    set P0 := costP a c g B T₀
    rw [add_comm ((a + g (i + 1)) ^ (1 / p)), ← srM_succ a p g k i (by omega)] at hQ'
    have hM1 := srM_pos_of_mem H k i (by omega) (by omega)
    set M1 := srM a p g k (i + 1) with hM1e
    have hM2' := srM_nonneg a p H.ha g (i + 1) s r hsr H.hg
    set M2 := Λ ^ (1 / p) + srM a p g (i + 1) s with hM2
    have hM20 : 0 ≤ M2 := by positivity
    have hMM : M1 + M2 = Λ ^ (1 / p) + srM a p g k s := by
      rw [← srM_add a p g k (i + 1) s (by omega) (by omega), hM2, hM1e]; ring
    rw [← hMM, ← Finset.mul_prod_erase J B hjJ]
    set Pw := ∏ x ∈ J.erase (i + 1), B x with hPw
    have hPw0 : 0 ≤ Pw := Finset.prod_nonneg (fun x hx => (hJB x (Finset.mem_erase.1 hx).2).le)
    have hAM := sr_amgm (M1 / (n + 1)) M2 n (by positivity) hM20
    have e3 : ((n:ℝ) + 1) * (M1 / (n + 1)) + M2 = M1 + M2 := by field_simp
    rw [e3] at hAM
    have hAM2 := Real.rpow_le_rpow (by positivity) hAM hp0.le
    rw [Real.mul_rpow (by positivity) hM20] at hAM2
    have e4 : (((n + 1 : ℕ):ℝ) + 1) = n + 2 := by push_cast; ring
    rw [e4]
    have hP0 : 0 < c / P0 := by
      have := sr_P_pos a c H.ha H.hc k g B T₀ hT₀ (H.mono (hks.trans hsr)).hg
        (H.mono (hks.trans hsr)).hB
      positivity
    have hM2p : 0 ≤ M2 ^ p := by positivity
    calc costQ a c Λ s g B U * (B (i + 1) * Pw)
        ≤ c / (B (i + 1) / q') * M2 ^ p * (B (i + 1) * Pw) :=
          mul_le_mul_of_nonneg_right hQ (by positivity)
      _ = c * M2 ^ p * (q' * Pw) := by field_simp
      _ ≤ c * M2 ^ p * (c / P0 * c ^ n * ((M1 / (n + 1)) ^ (n + 1)) ^ p) :=
          mul_le_mul_of_nonneg_left hQ' (by positivity)
      _ = c / P0 * c ^ (n + 1) * (((M1 / (n + 1)) ^ (n + 1)) ^ p * M2 ^ p) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hAM2 (by positivity)

lemma sr_chain_min {a c p : ℝ} {g B : ℕ → ℝ} {r : ℕ} (H : SrData a c p g B r)
    (k : ℕ) (hkr : k ≤ r) (T₀ : Finset ℕ) (hT₀ : IsCostAdmissible k B T₀)
    (ht : costTail k g B T₀ = 0)
    (hmax : ∀ U, IsCostAdmissible r B U → costP a c g B U ≤ costP a c g B T₀)
    (J : Finset ℕ) (hJ : J.Nonempty) (hJs : J ⊆ Finset.Ioc k r) (hJB : ∀ j ∈ J, 0 < B j) :
    ∃ j ∈ J, B j ≤ c * srM a p g k r ^ p * (1 / (J.card : ℝ) ^ p) := by
  have hp0 : 0 < p := by linarith [H.hp]
  have hc := H.hc
  obtain ⟨n, hn⟩ : ∃ n, J.card = n + 1 := ⟨J.card - 1, by have := Finset.card_pos.2 hJ; omega⟩
  set j := J.max' hJ with hj
  have hjJ : j ∈ J := Finset.max'_mem _ _
  have hjs := Finset.mem_Ioc.1 (hJs hjJ)
  obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hBj := hJB j hjJ
  rw [hi] at hBj hjJ hjs
  have Hi := H.mono (show i + 1 ≤ r by omega)
  have hgi := H.hg (i + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  have ha := H.ha
  have hag : 0 < a + g (i + 1) := by positivity
  obtain ⟨U', hU', hQ'⟩ := sr_chainC H k T₀ hT₀ ht n i (by omega) (by omega) (J.erase (i + 1))
    (by rw [Finset.card_erase_of_mem hjJ, hn]; omega)
    (by
      intro x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_erase.1 hx
      have h1 := Finset.mem_Ioc.1 (hJs hx2)
      have h2 := J.le_max' x hx2
      rw [← hj, hi] at h2
      exact Finset.mem_Ioc.2 ⟨h1.1, by omega⟩)
    (fun x hx => hJB x (Finset.mem_erase.1 hx).2) (a + g (i + 1)) hag
  have hq := sr_Q_pos (Hi.mono (Nat.le_succ i)) U' hU' _ hag
  have hP1 := sr_P_insert' Hi U' hU'
  have hm := hmax _ (srAdm_mono (show i + 1 ≤ r by omega) (srAdm_insert hU' hBj))
  rw [hP1, div_le_iff₀ hq] at hm
  have hP0 : 0 < costP a c g B T₀ := sr_P_pos a c H.ha H.hc k g B T₀ hT₀ (H.mono hkr).hg
    (H.mono hkr).hB
  set q' := costQ a c (a + g (i + 1)) i g B U'
  set P0 := costP a c g B T₀
  rw [add_comm ((a + g (i + 1)) ^ (1 / p)), ← srM_succ a p g k i (by omega)] at hQ'
  have hM1 := srM_pos_of_mem H k i (by omega) (by omega)
  have hM1le : srM a p g k (i + 1) ≤ srM a p g k r := by
    rw [← srM_add a p g k (i + 1) r (by omega) (by omega)]
    have := srM_nonneg a p H.ha g (i + 1) r r le_rfl H.hg
    linarith
  set M1 := srM a p g k (i + 1)
  set M := srM a p g k r
  by_contra hcon
  push Not at hcon
  rw [hn] at hcon
  have e5 : c * M ^ p * (1 / ((n + 1 : ℕ):ℝ) ^ p) = c * (M / (n + 1)) ^ p := by
    rw [Real.div_rpow (by linarith) (by positivity)]; push_cast; ring
  rw [e5] at hcon
  have hM0 : 0 < M := hM1.trans_le hM1le
  set A := c * (M / ((n:ℝ) + 1)) ^ p with hA
  have hA0 : 0 < A := by positivity
  have h1 : A ^ (n + 1) < ∏ x ∈ J, B x := by
    rw [← hn, ← Finset.prod_const]
    exact Finset.prod_lt_prod_of_nonempty (fun _ _ => hA0) hcon hJ
  rw [← Finset.mul_prod_erase J B hjJ] at h1
  set Pw := ∏ x ∈ J.erase (i + 1), B x
  have hPw0 : 0 ≤ Pw := Finset.prod_nonneg (fun x hx => (hJB x (Finset.mem_erase.1 hx).2).le)
  have h2 : B (i + 1) * Pw ≤ A ^ (n + 1) := by
    calc B (i + 1) * Pw ≤ P0 * q' * Pw := mul_le_mul_of_nonneg_right hm hPw0
      _ = P0 * (q' * Pw) := by ring
      _ ≤ P0 * (c / P0 * c ^ n * ((M1 / (n + 1)) ^ (n + 1)) ^ p) :=
          mul_le_mul_of_nonneg_left hQ' hP0.le
      _ = c ^ (n + 1) * ((M1 / (n + 1)) ^ (n + 1)) ^ p := by
          have hcp : P0 * (c / P0) = c := by field_simp
          generalize ((M1 / ((n:ℝ) + 1)) ^ (n + 1)) ^ p = X
          calc _ = P0 * (c / P0) * c ^ n * X := by ring
            _ = _ := by rw [hcp]; ring
      _ ≤ c ^ (n + 1) * ((M / (n + 1)) ^ (n + 1)) ^ p := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.rpow_le_rpow (by positivity) _ hp0.le
          apply pow_le_pow_left₀ (by positivity)
          exact div_le_div_of_nonneg_right hM1le (by positivity)
      _ = A ^ (n + 1) := by
          rw [hA, mul_pow]
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            ← Real.rpow_mul (by positivity), mul_comm]
  linarith

lemma sr_sum_sorted (p A : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    ∀ s : Finset ℕ, s.card = n →
      (∀ J ⊆ s, J.Nonempty → ∃ j ∈ J, f j ≤ A * (1 / (J.card : ℝ) ^ p)) →
      ∑ j ∈ s, f j ≤ A * ∑ i ∈ Finset.range n, 1 / ((i + 1 : ℕ) : ℝ) ^ p := by
  induction n with
  | zero => intro s hs _; simp [Finset.card_eq_zero.1 hs]
  | succ n ih =>
    intro s hs h
    have hne : s.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨j, hj, hjf⟩ := h s subset_rfl hne
    rw [hs] at hjf
    have h2 := ih (s.erase j) (by rw [Finset.card_erase_of_mem hj, hs]; omega)
      (fun J hJ hJn => h J (hJ.trans (Finset.erase_subset _ _)) hJn)
    rw [← Finset.add_sum_erase s f hj, Finset.sum_range_succ, mul_add]
    linarith

/-- the absolute constant `∑ n^{-5/4}` -/
noncomputable def srZ : ℝ := ∑' i : ℕ, 1 / ((i + 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ)

lemma srZ_summable : Summable (fun i : ℕ => 1 / ((i + 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ)) :=
  (summable_nat_add_iff (f := fun i : ℕ => 1 / (i : ℝ) ^ (5 / 4 : ℝ)) 1).2
    (Real.summable_one_div_nat_rpow.2 (by norm_num))

lemma srZ_nonneg : 0 ≤ srZ := tsum_nonneg (fun i => by positivity)

lemma srZ_le (p : ℝ) (hp : 5 / 4 ≤ p) (n : ℕ) :
    ∑ i ∈ Finset.range n, 1 / ((i + 1 : ℕ) : ℝ) ^ p ≤ srZ := by
  refine le_trans (Finset.sum_le_sum (fun i _ => ?_))
    (srZ_summable.sum_le_tsum (Finset.range n) (fun i _ => by positivity))
  apply one_div_le_one_div_of_le (by positivity)
  exact Real.rpow_le_rpow_of_exponent_le (by push_cast; linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)]) hp

lemma sr_tail_sum {a c p : ℝ} {g B : ℕ → ℝ} {r : ℕ} (H : SrData a c p g B r) (hp : 5 / 4 ≤ p)
    (k : ℕ) (hkr : k ≤ r) (T₀ : Finset ℕ) (hT₀ : IsCostAdmissible k B T₀)
    (ht : costTail k g B T₀ = 0)
    (hmax : ∀ U, IsCostAdmissible r B U → costP a c g B U ≤ costP a c g B T₀) :
    ∑ j ∈ Finset.Ioc k r, B j ≤ c * srM a p g k r ^ p * srZ := by
  classical
  have hM := srM_nonneg a p H.ha g k r r le_rfl H.hg
  have hc := H.hc
  have h0 : ∑ j ∈ (Finset.Ioc k r).filter (fun j => 0 < B j), B j = ∑ j ∈ Finset.Ioc k r, B j := by
    apply Finset.sum_filter_of_ne
    intro x hx hne
    have := Finset.mem_Ioc.1 hx
    exact lt_of_le_of_ne (H.hB x (Finset.mem_Icc.2 ⟨by omega, this.2⟩)) (Ne.symm hne)
  rw [← h0]
  refine (sr_sum_sorted p (c * srM a p g k r ^ p) B _ _ rfl (fun J hJ hJn => ?_)).trans ?_
  · exact sr_chain_min H k hkr T₀ hT₀ ht hmax J hJn (hJ.trans (Finset.filter_subset _ _))
      (fun j hj => (Finset.mem_filter.1 (hJ hj)).2)
  · exact mul_le_mul_of_nonneg_left (srZ_le p hp _) (by positivity)

/-! ### Cutting a selection at a checkpoint -/

lemma sr_cut (a c : ℝ) (g B : ℕ → ℝ) (T : Finset ℕ) (t : ℕ) :
    ∃ R : ℝ, (∀ W : Finset ℕ, t ∈ W → (∀ x ∈ W, x ≤ t) →
      costP a c g B (W ∪ T.filter (fun x => t < x)) = costP a c g B W * R) ∧
      R = ∏ j ∈ T.filter (fun x => t < x),
        B j / (c * (a + sTilde g B ({t} ∪ T.filter (fun x => t < x)) j)) := by
  refine ⟨_, fun W ht hW => ?_, rfl⟩
  unfold costP
  rw [Finset.prod_union]
  · congr 1
    · apply Finset.prod_congr rfl
      intro j hj
      rw [sr_sT_congr' g B _ W j]
      intro x hx
      have := hW j hj
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (h | h)
        · exact h
        · omega
      · exact Or.inl
    · apply Finset.prod_congr rfl
      intro j hj
      have htj := (Finset.mem_filter.1 hj).2
      rw [sr_sT_congr g B _ ({t} ∪ T.filter (fun x => t < x)) j t htj
        (Finset.mem_union_left _ ht) (by simp)]
      intro x hx _
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro (h | h)
        · have := hW x h; omega
        · exact Or.inr h
      · rintro (h | h)
        · omega
        · exact Or.inr h
  · rw [Finset.disjoint_left]
    intro x hx hx2
    have := hW x hx
    have := (Finset.mem_filter.1 hx2).2
    omega

lemma sr_max_cut {a c p : ℝ} {g B : ℕ → ℝ} {r : ℕ} (H : SrData a c p g B r) (T : Finset ℕ)
    (hT : IsCostAdmissible r B T)
    (hmax : ∀ U, IsCostAdmissible r B U → costP a c g B U ≤ costP a c g B T)
    (t : ℕ) (ht : t ∈ T) (W : Finset ℕ) (hW : IsCostAdmissible t B W) (htW : t ∈ W) :
    costP a c g B W ≤ costP a c g B (T.filter (fun x => x ≤ t)) := by
  obtain ⟨R, hR, hRe⟩ := sr_cut a c g B T t
  have htr := (Finset.mem_Icc.1 (hT.1 ht)).2
  have hR0 : 0 < R := by
    rw [hRe]
    apply Finset.prod_pos
    intro j hj
    have hjT := (Finset.mem_filter.1 hj).1
    have h1 := hT.2 j hjT
    have h2 := sr_sT_nonneg r g B ({t} ∪ T.filter (fun x => t < x)) j (hT.1 hjT) H.hg H.hB
    have := H.ha
    have := H.hc
    positivity
  have e1 := hR W htW (fun x hx => (Finset.mem_Icc.1 (hW.1 hx)).2)
  have e2 := hR (T.filter (fun x => x ≤ t)) (Finset.mem_filter.2 ⟨ht, le_rfl⟩)
    (fun x hx => (Finset.mem_filter.1 hx).2)
  have e3 : T.filter (fun x => x ≤ t) ∪ T.filter (fun x => t < x) = T := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h
      rcases le_or_gt x t with h1 | h1
      · exact Or.inl ⟨h, h1⟩
      · exact Or.inr ⟨h, h1⟩
  rw [e3] at e2
  have hadm : IsCostAdmissible r B (W ∪ T.filter (fun x => t < x)) := by
    refine ⟨?_, ?_⟩
    · apply Finset.union_subset (hW.1.trans (Finset.Icc_subset_Icc_right htr))
      exact (Finset.filter_subset _ _).trans hT.1
    · intro x hx
      rcases Finset.mem_union.1 hx with h | h
      · exact hW.2 x h
      · exact hT.2 x (Finset.mem_filter.1 h).1
  have h3 := hmax _ hadm
  rw [e1, e2] at h3
  exact le_of_mul_le_mul_right h3 hR0

lemma sr_filter_le (T : Finset ℕ) (i : ℕ) (hi : i + 1 ∈ T) :
    T.filter (fun x => x ≤ i + 1) = insert (i + 1) (T.filter (fun x => x ≤ i)) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases h : x = i + 1
    · exact Or.inl h
    · exact Or.inr ⟨h1, by omega⟩
  · rintro (rfl | ⟨h1, h2⟩)
    · exact ⟨hi, le_rfl⟩
    · exact ⟨h1, by omega⟩

lemma sr_adm_filter {B : ℕ → ℝ} {r : ℕ} {T : Finset ℕ} (hT : IsCostAdmissible r B T) (i : ℕ) :
    IsCostAdmissible i B (T.filter (fun x => x ≤ i)) := by
  refine ⟨fun x hx => ?_, fun x hx => hT.2 x (Finset.mem_filter.1 hx).1⟩
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
  exact Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 (hT.1 h1)).1, h2⟩

/-- last selected position (or `0`) -/
def srLast (U : Finset ℕ) : ℕ := U.sup id

lemma srLast_le {U : Finset ℕ} {x : ℕ} (hx : x ∈ U) : x ≤ srLast U := Finset.le_sup (f := id) hx

lemma srLast_mem {U : Finset ℕ} (hU : U.Nonempty) : srLast U ∈ U := by
  obtain ⟨x, hx, h⟩ := Finset.exists_mem_eq_sup U hU id
  unfold srLast; rw [h]; exact hx

lemma srLast_bd {U : Finset ℕ} {s : ℕ} (hU : ∀ x ∈ U, x ≤ s) : srLast U ≤ s :=
  Finset.sup_le hU

lemma srLast_adm {B : ℕ → ℝ} {r : ℕ} {U : Finset ℕ} (hU : IsCostAdmissible r B U) :
    IsCostAdmissible (srLast U) B U :=
  ⟨fun _ hx => Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 (hU.1 hx)).1, srLast_le hx⟩, hU.2⟩

lemma srLast_tail (g B : ℕ → ℝ) (U : Finset ℕ) : costTail (srLast U) g B U = 0 := by
  rcases U.eq_empty_or_nonempty with rfl | h
  · simp [srLast, costTail]
  · exact sr_tail_zero _ g B U (srLast_mem h)

lemma sr_sT_filter (g B : ℕ → ℝ) (T : Finset ℕ) (i : ℕ) :
    sTilde g B T (i + 1) = g (i + 1) + costTail i g B (T.filter (fun x => x ≤ i)) := by
  unfold sTilde costTail
  congr 1
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext j
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, by omega⟩, fun t ht => h3 t ht.1 (by omega)⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, by omega⟩, fun t ht h4 => h3 t ⟨ht, by omega⟩⟩

lemma sr_gap {a c p : ℝ} {g B : ℕ → ℝ} {r : ℕ} (H : SrData a c p g B r) (T : Finset ℕ)
    (hT : IsCostAdmissible r B T)
    (hmax : ∀ U, IsCostAdmissible r B U → costP a c g B U ≤ costP a c g B T)
    (i : ℕ) (hi : i + 1 ∈ T) :
    a + sTilde g B T (i + 1) ≤
      srM a p g (srLast (T.filter (fun x => x ≤ i))) (i + 1) ^ p := by
  have hir := (Finset.mem_Icc.1 (hT.1 hi)).2
  have Hi := H.mono hir
  have Hi' := H.mono (show i ≤ r by omega)
  have hA := sr_adm_filter hT i
  set T' := T.filter (fun x => x ≤ i) with hT'
  have hk : srLast T' ≤ i := srLast_bd (fun x hx => (Finset.mem_filter.1 hx).2)
  have hag : 0 < a + g (i + 1) := by
    have := H.hg (i + 1) (hT.1 hi); have := H.ha; positivity
  obtain ⟨U, hU, hQ⟩ := sr_br_final a c p H.ha H.hc H.hp H.h2 g B i Hi'.hg Hi'.hB (srLast T') T'
    (srLast_adm hA) (srLast_tail g B T') hk (a + g (i + 1)) hag
  have hBi := hT.2 _ hi
  have h1 := sr_max_cut H T hT hmax (i + 1) hi (insert (i + 1) U) (srAdm_insert hU hBi)
    (Finset.mem_insert_self _ _)
  rw [sr_filter_le T i hi, sr_P_insert' Hi U hU, sr_P_insert' Hi T' hA] at h1
  have q1 := sr_Q_pos Hi' U hU _ hag
  have q2 := sr_Q_pos Hi' T' hA _ hag
  have h2 : costQ a c (a + g (i + 1)) i g B T' ≤ costQ a c (a + g (i + 1)) i g B U := by
    rw [div_le_div_iff₀ q1 q2] at h1
    exact le_of_mul_le_mul_left h1 hBi
  have h3 := h2.trans hQ
  have hP := sr_P_pos a c H.ha H.hc i g B T' hA Hi'.hg Hi'.hB
  have hc := H.hc
  rw [sr_sT_filter, ← add_assoc]
  have h4 : costQ a c (a + g (i + 1)) i g B T' =
      c / costP a c g B T' * (a + g (i + 1) + costTail i g B T') := by unfold costQ; ring
  rw [h4, add_comm ((a + g (i + 1)) ^ (1 / p)), ← srM_succ a p g _ i hk] at h3
  exact le_of_mul_le_mul_left h3 (by positivity)

lemma sr_gap_sum {a c p : ℝ} {g B : ℕ → ℝ} {r : ℕ} (H : SrData a c p g B r) (T : Finset ℕ)
    (hT : IsCostAdmissible r B T)
    (hmax : ∀ U, IsCostAdmissible r B U → costP a c g B U ≤ costP a c g B T) :
    ∀ s ≤ r, ∑ t ∈ T.filter (fun x => x ≤ s), (a + sTilde g B T t) ≤ srM a p g 0 s ^ p := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro hsr
    rcases (T.filter (fun x => x ≤ s)).eq_empty_or_nonempty with h | h
    · rw [h, Finset.sum_empty]
      exact Real.rpow_nonneg (srM_nonneg a p H.ha g 0 s r hsr H.hg) _
    · have ht := srLast_mem h
      set t := srLast (T.filter (fun x => x ≤ s)) with hte
      obtain ⟨htT, hts⟩ := Finset.mem_filter.1 ht
      have ht1 := (Finset.mem_Icc.1 (hT.1 htT)).1
      obtain ⟨i, hi⟩ : ∃ i, t = i + 1 := ⟨t - 1, by omega⟩
      rw [hi] at htT hts
      have e1 : T.filter (fun x => x ≤ s) = insert (i + 1) (T.filter (fun x => x ≤ i)) := by
        rw [← sr_filter_le T i htT]
        ext x
        simp only [Finset.mem_filter]
        refine and_congr_right (fun hx => ⟨fun h1 => ?_, fun h1 => by omega⟩)
        have := srLast_le (Finset.mem_filter.2 ⟨hx, h1⟩ : x ∈ T.filter (fun x => x ≤ s))
        omega
      set T' := T.filter (fun x => x ≤ i) with hT'
      have hk : srLast T' ≤ i := srLast_bd (fun x hx => (Finset.mem_filter.1 hx).2)
      have e2 : T' = T.filter (fun x => x ≤ srLast T') := by
        ext x
        constructor
        · intro hx
          exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hx).1, srLast_le hx⟩
        · intro hx
          obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
          exact Finset.mem_filter.2 ⟨h1, h2.trans hk⟩
      have h1 := ih (srLast T') (by omega) (by omega)
      rw [← e2] at h1
      have h2 := sr_gap H T hT hmax i htT
      rw [← hT'] at h2
      rw [e1, Finset.sum_insert (by simp [hT'])]
      have m1 := srM_nonneg a p H.ha g 0 (srLast T') r (by omega) H.hg
      have m2 := srM_nonneg a p H.ha g (srLast T') (i + 1) r (by omega) H.hg
      have m3 := srM_nonneg a p H.ha g (i + 1) s r hsr H.hg
      have h3 := Real.add_rpow_le_rpow_add m1 m2 H.hp
      rw [srM_add a p g 0 _ _ (Nat.zero_le _) (by omega)] at h3
      have h4 : srM a p g 0 (i + 1) ^ p ≤ srM a p g 0 s ^ p := by
        apply Real.rpow_le_rpow _ _ (by linarith [H.hp])
        · rw [← srM_add a p g 0 _ (i + 1) (Nat.zero_le (srLast T')) (by omega)]; linarith
        · rw [← srM_add a p g 0 (i + 1) s (Nat.zero_le _) hts]; linarith
      linarith

/-! ### Translation to the score of a block -/

noncomputable def srG (w : ℝ) (h : ℕ → ℝ) (j : ℕ) : ℝ := min (h j) 8 + if j = 1 then w else 0

noncomputable def srB (h : ℕ → ℝ) (j : ℕ) : ℝ := max (h j - 8) 0

lemma srGB (w : ℝ) (h : ℕ → ℝ) (j : ℕ) : srG w h j + srB h j = h j + if j = 1 then w else 0 := by
  unfold srG srB
  rcases le_total (h j) 8 with h1 | h1
  · rw [min_eq_left h1, max_eq_right (by linarith)]; ring
  · rw [min_eq_right h1, max_eq_left (by linarith)]; ring

lemma srB_pos (h : ℕ → ℝ) (j : ℕ) : 0 < srB h j ↔ 8 < h j := by
  unfold srB; rw [lt_max_iff]; constructor
  · rintro (h | h)
    · linarith
    · exact absurd h (lt_irrefl _)
  · intro h; left; linarith

lemma srB_eq (h : ℕ → ℝ) (j : ℕ) (hj : 8 < h j) : srB h j = h j - 8 :=
  max_eq_left (by linarith)

lemma srAdm_iff (r : ℕ) (h : ℕ → ℝ) (T : Finset ℕ) :
    IsAdmissible r h T ↔ IsCostAdmissible r (srB h) T := by
  unfold IsAdmissible IsCostAdmissible
  simp only [srB_pos]

lemma srG_nonneg (w : ℝ) (hw : 0 ≤ w) (r : ℕ) (h : ℕ → ℝ) (hh : ∀ j ∈ Finset.Icc 1 r, 0 ≤ h j) :
    ∀ j ∈ Finset.Icc 1 r, 0 ≤ srG w h j := by
  intro j hj
  unfold srG
  have := le_min (hh j hj) (show (0:ℝ) ≤ 8 by norm_num)
  split_ifs <;> linarith

lemma sr_sT_gap (r : ℕ) (w : ℝ) (h : ℕ → ℝ) (T : Finset ℕ) (hT : IsAdmissible r h T) (t : ℕ)
    (ht : t ∈ T) : sTilde (srG w h) (srB h) T t = gapSum w h T t + 8 := by
  have ht8 := hT.2 t ht
  have ht1 := (Finset.mem_Icc.1 (hT.1 ht)).1
  unfold sTilde gapSum
  simp only [srGB, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_filter, Finset.mem_Ico]
  have e : srG w h t = 8 + if t = 1 then w else 0 := by unfold srG; rw [min_eq_right ht8.le]
  rw [e]
  by_cases h1 : t = 1
  · have h2 : ¬ ∃ t' ∈ T, t' < t := by
      rintro ⟨x, hx, hxt⟩
      have := (Finset.mem_Icc.1 (hT.1 hx)).1
      omega
    rw [if_pos h1, if_neg h2, if_neg (by omega)]
    ring
  · rw [if_neg h1]
    by_cases h2 : ∃ t' ∈ T, t' < t
    · rw [if_pos h2, if_neg]
      · ring
      · rintro ⟨_, h3⟩
        obtain ⟨x, hx, hxt⟩ := h2
        have := h3 x hx hxt
        have := (Finset.mem_Icc.1 (hT.1 hx)).1
        omega
    · rw [if_neg h2, if_pos]
      · ring
      · refine ⟨⟨le_rfl, by omega⟩, fun x hx hxt => absurd ⟨x, hx, hxt⟩ h2⟩

lemma sr_score_eq (a c w : ℝ) (r : ℕ) (h : ℕ → ℝ) (T : Finset ℕ) (hT : IsAdmissible r h T) :
    score a c w h T = costP a c (srG w h) (srB h) T := by
  unfold score costP
  apply Finset.prod_congr rfl
  intro t ht
  rw [sr_sT_gap r w h T hT t ht, srB_eq h t (hT.2 t ht), ← add_assoc]

lemma sr_max_iff (a c w : ℝ) (r : ℕ) (h : ℕ → ℝ) (T : Finset ℕ)
    (hT : IsMaximizing a c w r h T) : IsCostAdmissible r (srB h) T ∧
      ∀ U, IsCostAdmissible r (srB h) U →
        costP a c (srG w h) (srB h) U ≤ costP a c (srG w h) (srB h) T := by
  refine ⟨(srAdm_iff r h T).1 hT.1, fun U hU => ?_⟩
  have hU' := (srAdm_iff r h U).2 hU
  rw [← sr_score_eq a c w r h U hU', ← sr_score_eq a c w r h T hT.1]
  exact hT.2 U hU'

lemma sr_data (a c w : ℝ) (r : ℕ) (h : ℕ → ℝ) (hc1 : 1 ≤ c) (hc2 : c ≤ 2) (ha : 8 ≤ a)
    (hw : 0 ≤ w) (hh : ∀ j ∈ Finset.Icc 1 r, 0 ≤ h j) :
    SrData a c (pOf c) (srG w h) (srB h) r := by
  obtain ⟨hp1, hp2, hpc⟩ := sr_pOf c hc1 hc2
  exact ⟨by linarith, by linarith, by linarith,
    fun x y B hx hy hB => sr_min2 (pOf c) c (by linarith) hp2 (by linarith) hpc x y B hx hy hB,
    srG_nonneg w hw r h hh, fun j _ => le_max_right _ _⟩

lemma sr_rpow_add4 (p x y : ℝ) (hp0 : 0 < p) (hp : p ≤ 2) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ p ≤ 4 * (x ^ p + y ^ p) := by
  wlog h : y ≤ x generalizing x y
  · have := this y x hy hx (le_of_not_ge h)
    rw [add_comm x y, add_comm (x ^ p)]; exact this
  have h1 : (x + y) ^ p ≤ (2 * x) ^ p := Real.rpow_le_rpow (by positivity) (by linarith) hp0.le
  have h2 : (2 * x) ^ p = 2 ^ p * x ^ p := Real.mul_rpow two_pos.le hx
  have h3 : (2:ℝ) ^ p ≤ 4 := by
    calc (2:ℝ) ^ p ≤ 2 ^ (2:ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hp
      _ = 4 := by norm_num
  have h4 : 0 ≤ x ^ p := Real.rpow_nonneg hx p
  have h5 : 0 ≤ y ^ p := Real.rpow_nonneg hy p
  rw [h2] at h1
  nlinarith

lemma srM_bound (a p w : ℝ) (ha : 8 ≤ a) (hp1 : 1 ≤ p) (hp : p ≤ 2) (hw : 0 ≤ w) (r m : ℕ)
    (hrm : r ≤ m) (h : ℕ → ℝ) (hh : ∀ j ∈ Finset.Icc 1 r, 0 ≤ h j) (k : ℕ) :
    srM a p (srG w h) k r ^ p ≤ 8 * a * (m:ℝ) ^ p + if k = 0 then 4 * w else 0 := by
  have hp0 : 0 < p := by linarith
  have hroot : (0:ℝ) ≤ 1 / p := by positivity
  have hroot1 : 1 / p ≤ 1 := (div_le_one hp0).2 hp1
  have hA : 0 ≤ (a + 8) ^ (1 / p) := by positivity
  have hW : 0 ≤ w ^ (1 / p) := by positivity
  set X := (m:ℝ) * (a + 8) ^ (1 / p) with hX
  have hX0 : 0 ≤ X := by positivity
  have hXp : X ^ p ≤ 2 * a * (m:ℝ) ^ p := by
    rw [hX, Real.mul_rpow (by positivity) hA, sr_rr p _ hp0 (by linarith)]
    have : 0 ≤ (m:ℝ) ^ p := by positivity
    nlinarith
  have hWp : (w ^ (1 / p)) ^ p = w := sr_rr p w hp0 hw
  have hM := srM_nonneg a p (by linarith) (srG w h) k r r le_rfl (srG_nonneg w hw r h hh)
  -- termwise bound
  have hterm : ∀ i ∈ Finset.Ioc k r, (a + srG w h i) ^ (1 / p) ≤
      (a + 8) ^ (1 / p) + if i = 1 then w ^ (1 / p) else 0 := by
    intro i hi
    have hi' := Finset.mem_Ioc.1 hi
    have h1 := hh i (Finset.mem_Icc.2 ⟨by omega, hi'.2⟩)
    have h2 := le_min h1 (show (0:ℝ) ≤ 8 by norm_num)
    have h3 := min_le_right (h i) 8
    unfold srG
    split_ifs with h4
    · rw [← add_assoc]
      refine (Real.rpow_add_le_add_rpow (by linarith) hw hroot hroot1).trans ?_
      have := Real.rpow_le_rpow (by linarith) (show a + min (h i) 8 ≤ a + 8 by linarith) hroot
      linarith
    · rw [add_zero, add_zero]
      exact Real.rpow_le_rpow (by linarith) (by linarith) hroot
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_ite_eq', Nat.card_Ioc, nsmul_eq_mul]
    at hsum
  have hcard : ((r - k : ℕ):ℝ) * (a + 8) ^ (1 / p) ≤ X := by
    apply mul_le_mul_of_nonneg_right _ hA
    exact_mod_cast (Nat.sub_le r k).trans hrm
  have ham : 0 ≤ a * (m:ℝ) ^ p := by positivity
  split_ifs with hk
  · have h5 : srM a p (srG w h) k r ≤ X + w ^ (1 / p) := by
      have : (if 1 ∈ Finset.Ioc k r then w ^ (1 / p) else 0) ≤ w ^ (1 / p) := by
        split_ifs <;> linarith
      unfold srM; linarith
    refine (Real.rpow_le_rpow hM h5 hp0.le).trans ((sr_rpow_add4 p _ _ hp0 hp hX0 hW).trans ?_)
    rw [hWp]; linarith
  · have h5 : srM a p (srG w h) k r ≤ X := by
      rw [if_neg (by rw [Finset.mem_Ioc]; omega)] at hsum
      unfold srM; linarith
    refine (Real.rpow_le_rpow hM h5 hp0.le).trans ?_
    linarith

lemma sr_tail_set (r k : ℕ) (g B : ℕ → ℝ) (T : Finset ℕ) (hk : k = srLast T) :
    costTail r g B T = ∑ i ∈ Finset.Ioc k r, (g i + B i) := by
  unfold costTail
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext i
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨?_, h2⟩
    rcases T.eq_empty_or_nonempty with rfl | hT
    · rw [hk]; simp [srLast]; omega
    · rw [hk]; exact h3 _ (srLast_mem hT)
  · rintro ⟨h1, h2⟩
    refine ⟨⟨by omega, h2⟩, fun t ht => ?_⟩
    have := srLast_le ht
    omega

lemma sr_41 (a c : ℝ) (ha : 8 ≤ a) (hc1 : 1 ≤ c) (hc2 : c ≤ 2) (m r : ℕ) (hm : 1 ≤ m)
    (hr : 1 ≤ r) (hrm : r ≤ m) (w : ℝ) (hw : 0 ≤ w) (h : ℕ → ℝ)
    (hh : ∀ j ∈ Finset.Icc 1 r, 0 ≤ h j) (T : Finset ℕ) (hT : IsMaximizing a c w r h T) :
    (T = ∅ → w + ∑ j ∈ Finset.Icc 1 r, h j ≤ (17 + 16 * srZ) * (w + a * (m:ℝ) ^ pOf c)) ∧
    c * ∑ t ∈ T, (a + gapSum w h T t + 8) ≤ (17 + 16 * srZ) * (w + a * (m:ℝ) ^ pOf c) ∧
    (T.Nonempty → tailSum r h T ≤ (17 + 16 * srZ) * a * (m:ℝ) ^ pOf c) := by
  obtain ⟨hp1, hp2, hpc⟩ := sr_pOf c hc1 hc2
  have H := sr_data a c w r h hc1 hc2 ha hw hh
  obtain ⟨hadm, hmax⟩ := sr_max_iff a c w r h T hT
  have hZ := srZ_nonneg
  set p := pOf c
  set Am := a * (m:ℝ) ^ p with hAm
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hmp : (m:ℝ) ≤ (m:ℝ) ^ p := by
    calc (m:ℝ) = (m:ℝ) ^ (1:ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
  have hAm8 : 8 * (m:ℝ) ≤ Am := by rw [hAm]; nlinarith
  have hAm0 : 0 ≤ Am := by linarith
  have hZA := mul_nonneg hZ hAm0
  have hZw := mul_nonneg hZ hw
  -- the tail
  set k := srLast T with hk
  have hkr : k ≤ r := srLast_bd (fun x hx => (Finset.mem_Icc.1 (hadm.1 hx)).2)
  have htail := sr_tail_sum H hp1 k hkr T (srLast_adm hadm) (srLast_tail _ _ T) hmax
  have hMb := srM_bound a p w ha (by linarith) hp2.le hw r m hrm h hh k
  have hMn : 0 ≤ srM a p (srG w h) k r ^ p :=
    Real.rpow_nonneg (srM_nonneg a p H.ha _ k r r le_rfl H.hg) _
  have hGs : ∑ i ∈ Finset.Ioc k r, srG w h i ≤ 8 * m + if k = 0 then w else 0 := by
    have h1 : ∀ i ∈ Finset.Ioc k r, srG w h i ≤ 8 + if i = 1 then w else 0 := by
      intro i _
      have := min_le_right (h i) 8
      unfold srG; linarith
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_ite_eq', Nat.card_Ioc, nsmul_eq_mul]
      at h2
    have h3 : ((r - k : ℕ):ℝ) ≤ m := by exact_mod_cast (Nat.sub_le r k).trans hrm
    by_cases hk0 : k = 0
    · rw [if_pos hk0]
      have : (if 1 ∈ Finset.Ioc k r then w else 0) ≤ w := by split_ifs <;> linarith
      linarith
    · rw [if_neg hk0]
      rw [if_neg (by rw [Finset.mem_Ioc]; omega)] at h2
      linarith
  have hct : c * srM a p (srG w h) k r ^ p * srZ ≤
      2 * (8 * a * (m:ℝ) ^ p + if k = 0 then 4 * w else 0) * srZ := by
    apply mul_le_mul_of_nonneg_right _ hZ
    exact mul_le_mul hc2 hMb hMn (by norm_num)
  have e8 : 8 * a * (m:ℝ) ^ p = 8 * Am := by rw [hAm]; ring
  rw [e8] at hct
  have hTe := sr_tail_set r k (srG w h) (srB h) T hk
  rw [Finset.sum_add_distrib] at hTe
  refine ⟨?_, ?_, ?_⟩
  · intro hT0
    have hk0 : k = 0 := by rw [hk, hT0]; rfl
    rw [if_pos hk0] at hct hGs
    have e : ∑ i ∈ Finset.Ioc k r, (srG w h i + srB h i) = w + ∑ j ∈ Finset.Icc 1 r, h j := by
      simp only [srGB, Finset.sum_add_distrib]
      rw [Finset.sum_ite_eq', if_pos (by rw [Finset.mem_Ioc]; omega), hk0, add_comm]
      rfl
    rw [← e, Finset.sum_add_distrib]
    nlinarith
  · have h1 := sr_gap_sum H T hadm hmax r le_rfl
    have e : T.filter (fun x => x ≤ r) = T :=
      Finset.filter_true_of_mem (fun x hx => (Finset.mem_Icc.1 (hadm.1 hx)).2)
    rw [e] at h1
    have h2 : ∑ t ∈ T, (a + sTilde (srG w h) (srB h) T t) = ∑ t ∈ T, (a + gapSum w h T t + 8) := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [sr_sT_gap r w h T hT.1 t ht]; ring
    rw [h2] at h1
    have h3 := srM_bound a p w ha (by linarith) hp2.le hw r m hrm h hh 0
    rw [if_pos rfl, e8] at h3
    have h4 : 0 ≤ ∑ t ∈ T, (a + gapSum w h T t + 8) := by
      rw [← h2]
      apply Finset.sum_nonneg
      intro t ht
      have := sr_sT_nonneg r _ _ T t (hadm.1 ht) H.hg H.hB
      linarith
    have h5 := mul_le_mul_of_nonneg_right hc2 h4
    nlinarith
  · intro hTn
    have hk1 : k ≠ 0 := by
      have := (Finset.mem_Icc.1 (hadm.1 (srLast_mem hTn))).1
      omega
    rw [if_neg hk1] at hct hGs
    have e : tailSum r h T = costTail r (srG w h) (srB h) T := by
      unfold tailSum costTail
      apply Finset.sum_congr rfl
      intro i hi
      rw [srGB, if_neg, add_zero]
      rintro rfl
      have h1 := (Finset.mem_filter.1 hi).2 k (srLast_mem hTn)
      omega
    rw [e, hTe, mul_assoc, ← hAm]
    nlinarith

lemma sr_41b (a c : ℝ) (ha : 8 ≤ a) (hc1 : 1 ≤ c) (hc2 : c ≤ 2) (r : ℕ)
    (w : ℝ) (hw : 0 ≤ w) (h : ℕ → ℝ)
    (hh : ∀ j ∈ Finset.Icc 1 r, 0 ≤ h j) (T : Finset ℕ) (hT : IsMaximizing a c w r h T) :
    (∀ t ∈ T, ∀ t' ∈ T, t < t' → (∀ u ∈ T, ¬ (t < u ∧ u < t')) →
      1 / (h t - 8) ≤ 2 / (a + gapSum w h T t + 8) + 2 / (a + gapSum w h T t' + 8)) ∧
    (∀ t ∈ T, (∀ u ∈ T, u ≤ t) → c * (a + gapSum w h T t + 8) ≤ h t - 8) := by
  have H := sr_data a c w r h hc1 hc2 ha hw hh
  obtain ⟨hadm, hmax⟩ := sr_max_iff a c w r h T hT
  have hc0 := H.hc
  have hgap : ∀ t ∈ T, a + gapSum w h T t + 8 = a + sTilde (srG w h) (srB h) T t := by
    intro t ht; rw [sr_sT_gap r w h T hT.1 t ht]; ring
  constructor
  · intro t ht t' ht' htt hcons
    rw [hgap t ht, hgap t' ht', ← srB_eq h t (hT.1.2 t ht)]
    have ht1 := (Finset.mem_Icc.1 (hadm.1 ht)).1
    have htr := (Finset.mem_Icc.1 (hadm.1 ht')).2
    obtain ⟨i, rfl⟩ : ∃ i, t = i + 1 := ⟨t - 1, by omega⟩
    obtain ⟨i', rfl⟩ : ∃ i, t' = i + 1 := ⟨t' - 1, by omega⟩
    have hx0 := sr_sT_nonneg r _ _ T (i + 1) (hadm.1 ht) H.hg H.hB
    have hx0' := sr_sT_nonneg r _ _ T (i' + 1) (hadm.1 ht') H.hg H.hB
    have ea := sr_sT_filter (srG w h) (srB h) T i
    have eb := sr_sT_filter (srG w h) (srB h) T i'
    have Hi := H.mono htr
    set g := srG w h
    set B := srB h
    have hAi := sr_adm_filter hadm i
    have hAi' := sr_adm_filter hadm i'
    have ef : T.filter (fun x => x ≤ i') = insert (i + 1) (T.filter (fun x => x ≤ i)) := by
      rw [← sr_filter_le T i ht]
      ext x
      simp only [Finset.mem_filter]
      refine and_congr_right (fun hx => ⟨fun h1 => ?_, fun h1 => by omega⟩)
      by_contra h2
      exact hcons x hx ⟨by omega, by omega⟩
    set U := T.filter (fun x => x ≤ i)
    have hBi := hadm.2 _ ht
    have hBi' := hadm.2 _ ht'
    have hUi' : IsCostAdmissible i' B U := srAdm_mono (by omega) hAi
    have h1 := sr_max_cut H T hadm hmax (i' + 1) ht' (insert (i' + 1) U)
      (srAdm_insert hUi' hBi') (Finset.mem_insert_self _ _)
    rw [sr_filter_le T i' ht', ef, sr_P_insert a c i' g B U hUi'.1,
      sr_P_insert a c i' g B _ (ef ▸ hAi'.1), sr_P_insert a c i g B U hAi.1,
      sr_tail_decomp g B U i hAi.1 i' (by omega), ← ef, ← ea, ← eb] at h1
    have hP := sr_P_pos a c H.ha hc0 i g B U hAi (H.mono (by omega)).hg (H.mono (by omega)).hB
    have ha0 := H.ha
    set P := costP a c g B U
    set x := a + sTilde g B T (i + 1) with hx
    set x' := a + sTilde g B T (i' + 1) with hx'
    set b := B (i + 1)
    set b' := B (i' + 1)
    have hxp : 0 < x := by positivity
    have hxp' : 0 < x' := by positivity
    have hgi' : 0 ≤ g (i' + 1) := H.hg _ (hadm.1 ht')
    have hgi : 0 ≤ g (i + 1) := H.hg _ (hadm.1 ht)
    have et : a + (g (i' + 1) + (costTail i g B U + (g (i + 1) + b) +
        costTail i' g B (T.filter (fun x => x ≤ i')))) = x + x' + b - a := by
      rw [hx, hx', ea, eb]; ring
    rw [et] at h1
    have hxa : a ≤ x := by rw [hx]; linarith
    have hs : 0 < x + x' + b - a := by linarith
    have h2 : c * x * x' ≤ b * (x + x' + b - a) := by
      rw [mul_assoc P, div_mul_div_comm] at h1
      have h3 := le_of_mul_le_mul_left h1 hP
      rw [div_le_div_iff₀ (by positivity) (by positivity)] at h3
      have h4 : b' * c * (c * x * x') ≤ b' * c * (b * (x + x' + b - a)) := by linarith
      exact le_of_mul_le_mul_left h4 (by positivity)
    have h3 : x * x' ≤ 2 * b * (x + x') := by
      by_contra hcon
      push Not at hcon
      have h5 : x * x' ≤ c * x * x' := by
        have := mul_pos hxp hxp'
        nlinarith
      have h6 : b * b ≤ b * x := by
        apply mul_le_mul_of_nonneg_left _ hBi.le
        by_contra h7
        push Not at h7
        nlinarith [mul_pos hxp hxp', mul_pos hBi hxp', mul_pos hxp hxp]
      have h7 : b * b ≤ b * x' := by
        apply mul_le_mul_of_nonneg_left _ hBi.le
        by_contra h7
        push Not at h7
        nlinarith [mul_pos hxp hxp', mul_pos hBi hxp, mul_pos hxp' hxp']
      nlinarith [mul_pos hBi ha0]
    rw [div_add_div _ _ hxp.ne' hxp'.ne', div_le_div_iff₀ hBi (by positivity)]
    linarith
  · intro t ht hlast
    rw [hgap t ht, ← srB_eq h t (hT.1.2 t ht)]
    have ht1 := (Finset.mem_Icc.1 (hadm.1 ht)).1
    have htr := (Finset.mem_Icc.1 (hadm.1 ht)).2
    obtain ⟨i, rfl⟩ : ∃ i, t = i + 1 := ⟨t - 1, by omega⟩
    have hx0 := sr_sT_nonneg r _ _ T (i + 1) (hadm.1 ht) H.hg H.hB
    have hBi := hadm.2 _ ht
    have ea := sr_sT_filter (srG w h) (srB h) T i
    have hAi := sr_adm_filter hadm i
    have eT : T = insert (i + 1) (T.filter (fun x => x ≤ i)) := by
      rw [← sr_filter_le T i ht]
      exact (Finset.filter_true_of_mem hlast).symm
    have h1 := hmax _ (srAdm_mono (show i ≤ r by omega) hAi)
    have eP : costP a c (srG w h) (srB h) T = costP a c (srG w h) (srB h) (T.filter (fun x => x ≤ i)) *
        (srB h (i + 1) / (c * (a + sTilde (srG w h) (srB h) T (i + 1)))) := by
      conv_lhs => rw [eT]
      rw [sr_P_insert a c i _ _ _ hAi.1, ← ea]
    rw [eP] at h1
    have hP := sr_P_pos a c H.ha hc0 i _ _ _ hAi (H.mono (by omega)).hg (H.mono (by omega)).hB
    have ha0 := H.ha
    have h2 : 1 ≤ srB h (i + 1) / (c * (a + sTilde (srG w h) (srB h) T (i + 1))) := by
      by_contra hcon
      push Not at hcon
      nlinarith
    rwa [one_le_div (by positivity)] at h2

theorem solution :
    ∃ Cb : ℝ, ∀ a c : ℝ, 8 ≤ a → 1 ≤ c → c ≤ 2 → ∀ m r : ℕ, 1 ≤ m → 1 ≤ r → r ≤ m →
      ∀ w : ℝ, 0 ≤ w → ∀ h : ℕ → ℝ, (∀ j ∈ Finset.Icc 1 r, 0 ≤ h j) →
        (IsMaximizing a c w r h ∅ →
          w + ∑ j ∈ Finset.Icc 1 r, h j ≤ Cb * (w + a * (m : ℝ) ^ pOf c)) ∧
        ∀ T : Finset ℕ, T.Nonempty → IsMaximizing a c w r h T →
          (c * ∑ t ∈ T, (a + gapSum w h T t + 8) ≤ Cb * (w + a * (m : ℝ) ^ pOf c) ∧
            tailSum r h T ≤ Cb * a * (m : ℝ) ^ pOf c) ∧
          (∀ t ∈ T, ∀ t' ∈ T, t < t' → (∀ u ∈ T, ¬ (t < u ∧ u < t')) →
            1 / (h t - 8) ≤ 2 / (a + gapSum w h T t + 8) + 2 / (a + gapSum w h T t' + 8)) ∧
          (∀ t ∈ T, (∀ u ∈ T, u ≤ t) → c * (a + gapSum w h T t + 8) ≤ h t - 8) := by
  refine ⟨17 + 16 * srZ, fun a c ha hc1 hc2 m r hm hr hrm w hw h hh => ⟨fun hT => ?_, fun T hTn hT => ?_⟩⟩
  · exact (sr_41 a c ha hc1 hc2 m r hm hr hrm w hw h hh ∅ hT).1 rfl
  · obtain ⟨_, h2, h3⟩ := sr_41 a c ha hc1 hc2 m r hm hr hrm w hw h hh T hT
    obtain ⟨h4, h5⟩ := sr_41b a c ha hc1 hc2 r w hw h hh T hT
    exact ⟨⟨h2, h3 hTn⟩, h4, h5⟩
