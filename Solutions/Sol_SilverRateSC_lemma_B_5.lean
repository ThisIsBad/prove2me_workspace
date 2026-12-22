import Mathlib
import Definitions.Def_SilverRateSC_pOf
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

theorem solution (a c Λ : ℝ) (r : ℕ) (g : ℕ → ℝ) (hc1 : 1 ≤ c) (hc2 : c ≤ 2) (ha : 8 ≤ a)
    (hΛ : a ≤ Λ) (hg : ∀ j ∈ Finset.Icc 1 r, 0 ≤ g j) :
    ∀ B : ℕ → ℝ, (∀ j ∈ Finset.Icc 1 r, 0 ≤ B j) →
      (costV a c Λ r g B / c) ^ (1 / pOf c) ≤
        Λ ^ (1 / pOf c) + ∑ j ∈ Finset.Icc 1 r, (a + g j) ^ (1 / pOf c) := by
  classical
  intro B hB
  obtain ⟨hp1, hp2, hpc⟩ := sr_pOf c hc1 hc2
  have hc0 : 0 < c := by linarith
  have ha0 : 0 < a := by linarith
  have hΛ0 : 0 < Λ := by linarith
  obtain ⟨U, hU, hQ⟩ := sr_br_final a c (pOf c) ha0 hc0 (by linarith)
    (fun x y B hx hy hB => sr_min2 (pOf c) c (by linarith) hp2 hc0 hpc x y B hx hy hB)
    g B r hg hB 0 ∅ ⟨by simp, by simp⟩ (by simp [costTail]) (Nat.zero_le _) Λ hΛ0
  have hM := srM_nonneg a (pOf c) ha0 g 0 r r le_rfl hg
  have hMe : srM a (pOf c) g 0 r = ∑ j ∈ Finset.Icc 1 r, (a + g j) ^ (1 / pOf c) := rfl
  rw [← hMe]
  have h1 : costV a c Λ r g B ≤ c * (Λ ^ (1 / pOf c) + srM a (pOf c) g 0 r) ^ pOf c := by
    refine (Finset.inf'_le _ (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hU.1, hU⟩)).trans
      (hQ.trans (le_of_eq ?_))
    simp [costP]
  have h0 : 0 ≤ costV a c Λ r g B := by
    unfold costV
    apply Finset.le_inf'
    intro T hT
    have hT' := (Finset.mem_filter.1 hT).2
    have h3 := sr_P_pos a c ha0 hc0 r g B T hT' hg hB
    have h4 := sr_tail_nonneg r g B T hg hB
    unfold costQ
    positivity
  apply sr_root_le _ _ _ (by linarith) (by positivity) (by positivity)
  rw [div_le_iff₀ hc0]
  linarith
