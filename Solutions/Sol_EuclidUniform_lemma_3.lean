import Mathlib
import Definitions.Def_EuclidUniform_EuclideanPrefix

open EuclidUniform

namespace L3Aux

/-- Partial quotients. -/
def q (r : ℕ → ℕ) (t : ℕ) : ℕ := r t / r (t+1)

/-- Absolute values of the Bezout coefficients (continuants). -/
def U (r : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | (t+2) => U r t + q r t * U r (t+1)

/-- Signed Bezout coefficients of `b`. -/
def T (r : ℕ → ℕ) (t : ℕ) : ℤ := (-1) ^ (t+1) * (U r t : ℤ)

/-- Signed determinants. -/
def S (r : ℕ → ℕ) (j k : ℕ) : ℤ := (-1) ^ (k+1) * ((r j : ℤ) * T r k - (r k : ℤ) * T r j)

variable {a b h : ℕ} {r : ℕ → ℕ}

theorem rec_nat (hr : IsEuclideanPrefix a b h r) {t : ℕ} (ht : t + 2 ≤ h) :
    1 ≤ q r t ∧ r t = q r t * r (t+1) + r (t+2) := by
  obtain ⟨q', hq', hrec⟩ := hr.recurrence t (by omega)
  have hlt : r (t+2) < r (t+1) := hr.decreasing (t+1) (by omega)
  have hpos : 0 < r (t+1) := by omega
  have e : q r t = q' := by
    unfold q
    rw [hrec, Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlt, zero_add]
  rw [e]
  exact ⟨hq', hrec⟩

theorem Rrec (hr : IsEuclideanPrefix a b h r) {t : ℕ} (ht : t + 2 ≤ h) :
    (r (t+2) : ℤ) = r t - (q r t : ℤ) * r (t+1) := by
  have h1 := (rec_nat hr ht).2
  have h2 : (r t : ℤ) = (q r t : ℤ) * r (t+1) + r (t+2) := by exact_mod_cast h1
  linarith

theorem Trec (r : ℕ → ℕ) (t : ℕ) : T r (t+2) = T r t - (q r t : ℤ) * T r (t+1) := by
  have hU : U r (t+2) = U r t + q r t * U r (t+1) := rfl
  simp only [T]
  rw [hU]
  push_cast
  ring

theorem anti_aux (hr : IsEuclideanPrefix a b h r) (s : ℕ) :
    ∀ n, s + n ≤ h → r (s+n) ≤ r s := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    have h1 := hr.decreasing (s+n) (by omega)
    have h2 := ih (by omega)
    rw [← add_assoc]
    omega

theorem anti (hr : IsEuclideanPrefix a b h r) {s t : ℕ} (hst : s ≤ t) (ht : t ≤ h) :
    r t ≤ r s := by
  have := anti_aux hr s (t - s) (by omega)
  rwa [Nat.add_sub_cancel' hst] at this

theorem santi (hr : IsEuclideanPrefix a b h r) {s t : ℕ} (hst : s < t) (ht : t ≤ h) :
    r t < r s := by
  have h1 := anti hr (s := s+1) (t := t) hst ht
  have h2 := hr.decreasing s (by omega)
  omega

theorem rpos (hr : IsEuclideanPrefix a b h r) {t : ℕ} (ht : t ≤ h) : 0 < r t := by
  have h1 := anti hr ht le_rfl
  have h2 := hr.last_pos
  omega

theorem U_id (hr : IsEuclideanPrefix a b h r) :
    ∀ t, t + 1 ≤ h → U r (t+1) * r t + U r t * r (t+1) = a := by
  intro t
  induction t with
  | zero => intro _; simp [U, hr.first]
  | succ t ih =>
    intro ht
    obtain ⟨_, hrec⟩ := rec_nat hr (t := t) (by omega)
    have h1 := ih (by omega)
    rw [hrec] at h1
    show U r (t+2) * r (t+1) + U r (t+1) * r (t+2) = a
    rw [show U r (t+2) = U r t + q r t * U r (t+1) from rfl]
    calc (U r t + q r t * U r (t+1)) * r (t+1) + U r (t+1) * r (t+2)
        = U r (t+1) * (q r t * r (t+1) + r (t+2)) + U r t * r (t+1) := by ring
      _ = a := h1

theorem U_bound (hr : IsEuclideanPrefix a b h r) {t : ℕ} (ht : t ≤ h) : U r t * r h ≤ a := by
  rcases t with _ | s
  · simp [U]
  · have h1 := U_id hr s ht
    calc U r (s+1) * r h ≤ U r (s+1) * r s := Nat.mul_le_mul_left _ (anti hr (by omega) le_rfl)
      _ ≤ U r (s+1) * r s + U r s * r (s+1) := Nat.le_add_right _ _
      _ = a := h1

theorem U_pos (hr : IsEuclideanPrefix a b h r) : ∀ t, t + 1 ≤ h → 1 ≤ U r (t+1) := by
  intro t
  induction t with
  | zero => intro _; simp [U]
  | succ t ih =>
    intro ht
    obtain ⟨hq, _⟩ := rec_nat hr (t := t) (by omega)
    have h1 := ih (by omega)
    show 1 ≤ U r t + q r t * U r (t+1)
    nlinarith

theorem U_step (hr : IsEuclideanPrefix a b h r) {t : ℕ} (ht : t + 2 ≤ h) :
    U r t < U r (t+2) := by
  obtain ⟨hq, _⟩ := rec_nat hr ht
  have h1 := U_pos hr t (by omega)
  show U r t < U r t + q r t * U r (t+1)
  nlinarith

theorem U_mono (hr : IsEuclideanPrefix a b h r) (i : ℕ) :
    ∀ n, i + 2 * (n+1) ≤ h → U r i < U r (i + 2*(n+1)) := by
  intro n
  induction n with
  | zero => intro hn; exact U_step hr (by omega)
  | succ n ih =>
    intro hn
    have h1 := ih (by omega)
    have h2 := U_step hr (t := i + 2*(n+1)) (by omega)
    rw [show i + 2*(n+1+1) = i + 2*(n+1) + 2 by ring]
    omega

theorem U_par (hr : IsEuclideanPrefix a b h r) {i j : ℕ} (hij : i < j) (hj : j ≤ h)
    (hp : i % 2 = j % 2) : U r i < U r j := by
  obtain ⟨n, rfl⟩ : ∃ n, j = i + 2*(n+1) := ⟨(j - i)/2 - 1, by omega⟩
  exact U_mono hr i n hj

theorem T_even {t : ℕ} (ht : t % 2 = 0) : T r t = -(U r t : ℤ) := by
  have : Odd (t+1) := Nat.odd_iff.mpr (by omega)
  rw [T, this.neg_one_pow]
  ring

theorem T_odd {t : ℕ} (ht : t % 2 = 1) : T r t = (U r t : ℤ) := by
  have : Even (t+1) := Nat.even_iff.mpr (by omega)
  rw [T, this.neg_one_pow]
  ring

theorem T_abs (t : ℕ) : -(U r t : ℤ) ≤ T r t ∧ T r t ≤ U r t := by
  have h0 : (0:ℤ) ≤ U r t := by positivity
  rcases Nat.mod_two_eq_zero_or_one t with ht | ht
  · rw [T_even ht]; constructor <;> linarith
  · rw [T_odd ht]; constructor <;> linarith

theorem det_id (hr : IsEuclideanPrefix a b h r) {t : ℕ} (ht : t + 1 ≤ h) :
    (r t : ℤ) * T r (t+1) - (r (t+1) : ℤ) * T r t = (-1)^t * (a:ℤ) := by
  have h1 : ((U r (t+1) : ℤ) * r t + U r t * r (t+1)) = a := by exact_mod_cast U_id hr t ht
  simp only [T]
  linear_combination (-1:ℤ)^t * h1

theorem cong_aux (hr : IsEuclideanPrefix a b h r) : ∀ t, t + 1 ≤ h →
    ((a:ℤ) ∣ (r t : ℤ) - T r t * b) ∧ ((a:ℤ) ∣ (r (t+1) : ℤ) - T r (t+1) * b) := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨?_, ?_⟩
    · norm_num [T, U, hr.first]
    · norm_num [T, U, hr.second]
  | succ t ih =>
    intro ht
    obtain ⟨h1, h2⟩ := ih (by omega)
    refine ⟨h2, ?_⟩
    show (a:ℤ) ∣ (r (t+2) : ℤ) - T r (t+2) * b
    have hR := Rrec hr (t := t) (by omega)
    have hT := Trec r t
    have e : (r (t+2) : ℤ) - T r (t+2) * b =
        ((r t : ℤ) - T r t * b) - (q r t : ℤ) * ((r (t+1) : ℤ) - T r (t+1) * b) := by
      rw [hR, hT]; ring
    rw [e]
    exact dvd_sub h1 (dvd_mul_of_dvd_right h2 _)

theorem cong (hr : IsEuclideanPrefix a b h r) {t : ℕ} (ht : t ≤ h) :
    (a:ℤ) ∣ (r t : ℤ) - T r t * b := by
  rcases Nat.lt_or_ge t h with h1 | h1
  · exact (cong_aux hr t h1).1
  · have h0 := hr.one_le
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    exact (cong_aux hr s (by omega)).2

theorem S_rec (hr : IsEuclideanPrefix a b h r) {j k : ℕ} (hk : k + 2 ≤ h) :
    S r j (k+2) = S r j k + (q r k : ℤ) * S r j (k+1) := by
  have hR := Rrec hr hk
  have hT := Trec r k
  simp only [S]
  rw [hR, hT]
  ring

theorem S_succ (hr : IsEuclideanPrefix a b h r) {j : ℕ} (hj : j + 1 ≤ h) :
    S r j (j+1) = a := by
  have hd := det_id hr hj
  simp only [S]
  rw [hd]
  have e : ((-1:ℤ)^j)^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  linear_combination (a:ℤ) * e

theorem apos (hr : IsEuclideanPrefix a b h r) : 0 < a := by
  have := hr.decreasing 0 hr.one_le
  rw [hr.first] at this
  omega

theorem S_pos_aux (hr : IsEuclideanPrefix a b h r) (j : ℕ) :
    ∀ n, j + n + 1 ≤ h → 0 ≤ S r j (j+n) ∧ 0 < S r j (j+n+1) := by
  intro n
  induction n with
  | zero =>
    intro hn
    have ha := apos hr
    refine ⟨by simp [S], ?_⟩
    rw [show j + 0 + 1 = j + 1 by ring, S_succ hr (by omega)]
    exact_mod_cast ha
  | succ n ih =>
    intro hn
    obtain ⟨h1, h2⟩ := ih (by omega)
    refine ⟨by rw [show j + (n+1) = j + n + 1 by ring]; exact h2.le, ?_⟩
    obtain ⟨hq, _⟩ := rec_nat hr (t := j + n) (by omega)
    rw [show j + (n+1) + 1 = j + n + 2 by ring, S_rec hr (j := j) (k := j + n) (by omega)]
    have hq' : (1:ℤ) ≤ q r (j+n) := by exact_mod_cast hq
    nlinarith

theorem S_pos (hr : IsEuclideanPrefix a b h r) {j k : ℕ} (hjk : j < k) (hk : k ≤ h) :
    0 < S r j k := by
  obtain ⟨n, rfl⟩ : ∃ n, k = j + n + 1 := ⟨k - j - 1, by omega⟩
  exact (S_pos_aux hr j n hk).2

theorem S_step (hr : IsEuclideanPrefix a b h r) {j k : ℕ} (hjk : j ≤ k) (hk : k + 2 ≤ h) :
    S r j k < S r j (k+2) := by
  rw [S_rec hr hk]
  have h1 := S_pos hr (j := j) (k := k+1) (by omega) (by omega)
  have hq : (1:ℤ) ≤ q r k := by exact_mod_cast (rec_nat hr hk).1
  nlinarith

theorem S_par (hr : IsEuclideanPrefix a b h r) {j k k' : ℕ} (hjk : j ≤ k) (hkk : k < k')
    (hk' : k' ≤ h) (hp : k % 2 = k' % 2) : S r j k < S r j k' := by
  obtain ⟨n, rfl⟩ : ∃ n, k' = k + 2*(n+1) := ⟨(k' - k)/2 - 1, by omega⟩
  clear hkk hp
  induction n with
  | zero => exact S_step hr hjk (by omega)
  | succ n ih =>
    have h1 := ih (by omega)
    have h2 := S_step hr (j := j) (k := k + 2*(n+1)) (by omega) (by omega)
    rw [show k + 2*(n+1+1) = k + 2*(n+1) + 2 by ring]
    linarith

theorem convex (hr : IsEuclideanPrefix a b h r) {y z w : ℕ} (hyz : y < z) (hzw : z < w)
    (hw : w ≤ h) (hp1 : y % 2 = z % 2) (hp2 : z % 2 = w % 2) :
    (-1:ℤ)^(z+1) * (((r z:ℤ) - r y) * (T r w - T r z) - (T r z - T r y) * ((r w : ℤ) - r z))
      < 0 := by
  have hpos : ∀ y', y' + 1 ≤ z → 0 < (-1:ℤ)^(z+1) *
      ((r (y'+1) : ℤ) * (T r w - T r z) - T r (y'+1) * ((r w:ℤ) - r z)) := by
    intro y' hy'
    have h1 := S_par hr (j := y'+1) (k := z) (k' := w) hy' hzw hw hp2
    have e : (-1:ℤ)^(z+1) * ((r (y'+1) : ℤ) * (T r w - T r z) - T r (y'+1) * ((r w:ℤ) - r z))
        = S r (y'+1) w - S r (y'+1) z := by
      simp only [S]
      have hpw : (-1:ℤ)^(w+1) = (-1)^(z+1) := by
        obtain ⟨d, rfl⟩ : ∃ d, w = z + 2 * d := ⟨(w - z)/2, by omega⟩
        rw [show z + 2*d + 1 = (z+1) + 2*d by ring, pow_add, pow_mul, neg_one_sq, one_pow,
          mul_one]
      rw [hpw]; ring
    rw [e]; linarith
  have step : ∀ y', y' + 2 ≤ h →
      ((r z:ℤ) - r y') * (T r w - T r z) - (T r z - T r y') * ((r w:ℤ) - r z) =
      (((r z:ℤ) - r (y'+2)) * (T r w - T r z) - (T r z - T r (y'+2)) * ((r w:ℤ) - r z)) -
        (q r y' : ℤ) * ((r (y'+1):ℤ) * (T r w - T r z) - T r (y'+1) * ((r w:ℤ) - r z)) := by
    intro y' hy'
    rw [Rrec hr hy', Trec r y']
    ring
  have key : ∀ n y', y' + 2*(n+1) = z → (-1:ℤ)^(z+1) *
      (((r z:ℤ) - r y') * (T r w - T r z) - (T r z - T r y') * ((r w:ℤ) - r z)) < 0 := by
    intro n
    induction n with
    | zero =>
      intro y' hy'
      have hq : (1:ℤ) ≤ q r y' := by exact_mod_cast (rec_nat hr (t := y') (by omega)).1
      have hP := hpos y' (by omega)
      rw [step y' (by omega), show y' + 2 = z by omega]
      have e : ∀ P : ℤ, (-1:ℤ)^(z+1) * ((((r z:ℤ) - r z) * (T r w - T r z) -
          (T r z - T r z) * ((r w:ℤ) - r z)) - (q r y' : ℤ) * P) =
          -((q r y':ℤ) * ((-1:ℤ)^(z+1) * P)) := by intro P; ring
      rw [e]
      have := mul_pos (by linarith : (0:ℤ) < q r y') hP
      linarith
    | succ n ih =>
      intro y' hy'
      have hq : (1:ℤ) ≤ q r y' := by exact_mod_cast (rec_nat hr (t := y') (by omega)).1
      have hP := hpos y' (by omega)
      have hI := ih (y'+2) (by omega)
      rw [step y' (by omega)]
      have e : ∀ G P : ℤ, (-1:ℤ)^(z+1) * (G - (q r y' : ℤ) * P) =
          (-1:ℤ)^(z+1) * G - ((q r y':ℤ) * ((-1:ℤ)^(z+1) * P)) := by intro G P; ring
      rw [e]
      have := mul_pos (by linarith : (0:ℤ) < q r y') hP
      linarith
  obtain ⟨n, hn⟩ : ∃ n, y + 2*(n+1) = z := ⟨(z - y)/2 - 1, by omega⟩
  exact key n y hn

theorem collinear (hr : IsEuclideanPrefix a b h r) (hab : Nat.Coprime a b) {m : ℕ}
    (hm : 2 * a < m * r h) {i j k : ℕ} (hij : i < j) (hjk : j < k) (hk : k ≤ h)
    (h1 : (m:ℤ) ∣ (r j : ℤ) - r i) (h2 : (m:ℤ) ∣ (r k : ℤ) - r j) :
    ((r j:ℤ) - r i) * (T r k - T r j) - (T r j - T r i) * ((r k:ℤ) - r j) = 0 := by
  obtain ⟨α, hα⟩ := h1
  obtain ⟨β, hβ⟩ := h2
  have ci := cong hr (t := i) (by omega)
  have cj := cong hr (t := j) (by omega)
  have ck := cong hr (t := k) (by omega)
  have hcop : IsCoprime (a:ℤ) (b:ℤ) := Nat.isCoprime_iff_coprime.mpr hab
  have hE : (a:ℤ) ∣ α * (T r k - T r j) - β * (T r j - T r i) := by
    apply hcop.dvd_of_dvd_mul_left
    have e : (b:ℤ) * (α * (T r k - T r j) - β * (T r j - T r i)) =
        -(α * (((r k:ℤ) - T r k * b) - ((r j:ℤ) - T r j * b))) +
          β * (((r j:ℤ) - T r j * b) - ((r i:ℤ) - T r i * b)) := by
      linear_combination α * hβ - β * hα
    rw [e]
    exact dvd_add (dvd_neg.mpr (dvd_mul_of_dvd_right (dvd_sub ck cj) _))
      (dvd_mul_of_dvd_right (dvd_sub cj ci) _)
  obtain ⟨e, he⟩ := hE
  have hG : ((r j:ℤ) - r i) * (T r k - T r j) - (T r j - T r i) * ((r k:ℤ) - r j)
      = (m:ℤ) * a * e := by
    rw [hα, hβ]; linear_combination (m:ℤ) * he
  -- bounds
  have hrh := hr.last_pos
  have hsum : ∀ s t, s ≤ h → t ≤ h → U r s + U r t < m := by
    intro s t hs ht
    have u1 := U_bound hr hs
    have u2 := U_bound hr ht
    have : (U r s + U r t) * r h < m * r h :=
      calc (U r s + U r t) * r h = U r s * r h + U r t * r h := add_mul _ _ _
        _ ≤ a + a := add_le_add u1 u2
        _ = 2 * a := by ring
        _ < m * r h := hm
    exact Nat.lt_of_mul_lt_mul_right this
  have hij' : ((U r i : ℕ) : ℤ) + U r j < m := by exact_mod_cast hsum i j (by omega) (by omega)
  have hjk' : ((U r j : ℕ) : ℤ) + U r k < m := by exact_mod_cast hsum j k (by omega) hk
  have Ti := T_abs (r := r) i
  have Tj := T_abs (r := r) j
  have Tk := T_abs (r := r) k
  have hA1 : (r j : ℤ) < r i := by exact_mod_cast santi hr hij (by omega)
  have hA2 : (r k : ℤ) < r j := by exact_mod_cast santi hr hjk hk
  have hRi : (r i : ℤ) ≤ a := by
    have := anti hr (s := 0) (t := i) (by omega) (by omega)
    rw [hr.first] at this
    exact_mod_cast this
  have hRk : (1:ℤ) ≤ r k := by exact_mod_cast rpos hr hk
  have hm1 : (1:ℤ) ≤ m := by
    have : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · rw [h0] at hm; omega
      · exact h0
    exact_mod_cast this
  have ha : (1:ℤ) ≤ a := by exact_mod_cast apos hr
  set D1 := T r j - T r i with hD1
  set D2 := T r k - T r j with hD2
  have hD1u : D1 ≤ m - 1 := by linarith
  have hD1l : -(m - 1) ≤ D1 := by linarith
  have hD2u : D2 ≤ m - 1 := by linarith
  have hD2l : -(m - 1) ≤ D2 := by linarith
  have P1 := mul_nonneg (by linarith : (0:ℤ) ≤ r i - r j) (by linarith : (0:ℤ) ≤ D2 + (m - 1))
  have P2 := mul_nonneg (by linarith : (0:ℤ) ≤ r j - r k) (by linarith : (0:ℤ) ≤ (m - 1) - D1)
  have P3 := mul_nonneg (by linarith : (0:ℤ) ≤ m - 1) (by linarith : (0:ℤ) ≤ (a - 1) - (r i - r k))
  have P1' := mul_nonneg (by linarith : (0:ℤ) ≤ r i - r j) (by linarith : (0:ℤ) ≤ (m - 1) - D2)
  have P2' := mul_nonneg (by linarith : (0:ℤ) ≤ r j - r k) (by linarith : (0:ℤ) ≤ D1 + (m - 1))
  have hup : ((r j:ℤ) - r i) * D2 - D1 * ((r k:ℤ) - r j) < (m:ℤ) * a := by nlinarith
  have hlo : -((m:ℤ) * a) < ((r j:ℤ) - r i) * D2 - D1 * ((r k:ℤ) - r j) := by nlinarith
  rw [hG] at hup hlo ⊢
  have hma : (0:ℤ) < (m:ℤ) * a := mul_pos (by linarith) (by linarith)
  have he1 : e < 1 := by
    by_contra hc
    push_neg at hc
    have := mul_le_mul_of_nonneg_left hc hma.le
    linarith
  have he2 : -1 < e := by
    by_contra hc
    push_neg at hc
    have := mul_le_mul_of_nonneg_left hc hma.le
    linarith
  have : e = 0 := by omega
  rw [this, mul_zero]

theorem noThree (hr : IsEuclideanPrefix a b h r) (hab : Nat.Coprime a b) {m : ℕ}
    (hm : 2 * a < m * r h) {i j k : ℕ} (hij : i < j) (hjk : j < k) (hk : k ≤ h)
    (h1 : (m:ℤ) ∣ (r j : ℤ) - r i) (h2 : (m:ℤ) ∣ (r k : ℤ) - r j)
    (hp1 : i % 2 = j % 2) (hp2 : j % 2 = k % 2) : False := by
  have hc := collinear hr hab hm hij hjk hk h1 h2
  have hv := convex hr hij hjk hk hp1 hp2
  rw [hc, mul_zero] at hv
  exact lt_irrefl _ hv

theorem four (hr : IsEuclideanPrefix a b h r) (hab : Nat.Coprime a b) {m : ℕ}
    (hm : 2 * a < m * r h) {x y z w : ℕ} (hxy : x < y) (hyz : y < z) (hzw : z < w)
    (hw : w ≤ h)
    (dxy : (m:ℤ) ∣ (r y : ℤ) - r x) (dyz : (m:ℤ) ∣ (r z : ℤ) - r y)
    (dzw : (m:ℤ) ∣ (r w : ℤ) - r z) (dxz : (m:ℤ) ∣ (r z : ℤ) - r x)
    (dyw : (m:ℤ) ∣ (r w : ℤ) - r y) : False := by
  have Tev : ∀ i j, i < j → j ≤ h → i % 2 = 0 → j % 2 = 0 → T r j < T r i := by
    intro i j hij hj hi hj2
    rw [T_even hi, T_even hj2]
    have h1 := U_par hr hij hj (by omega)
    have h2 : (U r i : ℤ) < U r j := by exact_mod_cast h1
    linarith
  have Tod : ∀ i j, i < j → j ≤ h → i % 2 = 1 → j % 2 = 1 → T r i < T r j := by
    intro i j hij hj hi hj2
    rw [T_odd hi, T_odd hj2]
    have h1 := U_par hr hij hj (by omega)
    exact_mod_cast h1
  have G1 := collinear hr hab hm hxy hyz (by omega) dxy dyz
  have G2 := collinear hr hab hm hyz hzw hw dyz dzw
  have R01 : (r y : ℤ) < r x := by exact_mod_cast santi hr hxy (by omega)
  have R12 : (r z : ℤ) < r y := by exact_mod_cast santi hr hyz (by omega)
  have R23 : (r w : ℤ) < r z := by exact_mod_cast santi hr hzw hw
  have s1 : 0 ≤ T r y - T r x → 0 ≤ T r z - T r y := by intro hd; nlinarith
  have s2 : 0 ≤ T r z - T r y → 0 ≤ T r w - T r z := by intro hd; nlinarith
  have s1' : T r y - T r x ≤ 0 → T r z - T r y ≤ 0 := by intro hd; nlinarith
  have s2' : T r z - T r y ≤ 0 → T r w - T r z ≤ 0 := by intro hd; nlinarith
  rcases le_total (T r x) (T r y) with hA | hA
  · have c1 := s1 (by linarith)
    have c2 := s2 c1
    rcases Nat.mod_two_eq_zero_or_one x with p0 | p0 <;>
    rcases Nat.mod_two_eq_zero_or_one y with p1 | p1 <;>
    rcases Nat.mod_two_eq_zero_or_one z with p2 | p2 <;>
    rcases Nat.mod_two_eq_zero_or_one w with p3 | p3 <;>
    first
    | linarith [Tev x y (by omega) (by omega) p0 p1]
    | linarith [Tev x z (by omega) (by omega) p0 p2]
    | linarith [Tev x w (by omega) (by omega) p0 p3]
    | linarith [Tev y z (by omega) (by omega) p1 p2]
    | linarith [Tev y w (by omega) (by omega) p1 p3]
    | linarith [Tev z w (by omega) (by omega) p2 p3]
    | exact noThree hr hab hm hxy hyz (by omega) dxy dyz (by omega) (by omega)
    | exact noThree hr hab hm hxy (by omega : y < w) hw dxy dyw (by omega) (by omega)
    | exact noThree hr hab hm (by omega : x < z) hzw hw dxz dzw (by omega) (by omega)
    | exact noThree hr hab hm hyz hzw hw dyz dzw (by omega) (by omega)
  · have c1 := s1' (by linarith)
    have c2 := s2' c1
    rcases Nat.mod_two_eq_zero_or_one x with p0 | p0 <;>
    rcases Nat.mod_two_eq_zero_or_one y with p1 | p1 <;>
    rcases Nat.mod_two_eq_zero_or_one z with p2 | p2 <;>
    rcases Nat.mod_two_eq_zero_or_one w with p3 | p3 <;>
    first
    | linarith [Tod x y (by omega) (by omega) p0 p1]
    | linarith [Tod x z (by omega) (by omega) p0 p2]
    | linarith [Tod x w (by omega) (by omega) p0 p3]
    | linarith [Tod y z (by omega) (by omega) p1 p2]
    | linarith [Tod y w (by omega) (by omega) p1 p3]
    | linarith [Tod z w (by omega) (by omega) p2 p3]
    | exact noThree hr hab hm hxy hyz (by omega) dxy dyz (by omega) (by omega)
    | exact noThree hr hab hm hxy (by omega : y < w) hw dxy dyw (by omega) (by omega)
    | exact noThree hr hab hm (by omega : x < z) hzw hw dxz dzw (by omega) (by omega)
    | exact noThree hr hab hm hyz hzw hw dyz dzw (by omega) (by omega)

end L3Aux

open L3Aux in
theorem solution {a b h : ℕ} {r : ℕ → ℕ} (hab : Nat.Coprime a b)
    (hr : IsEuclideanPrefix a b h r) (m : ℕ) (hm : 2 * (a : ℝ) / (r h : ℝ) < (m : ℝ)) :
    (∀ c : ℕ, ((Finset.range (h + 1)).filter (fun i => r i ≡ c [MOD m])).card ≤ 3) ∧
    h + 1 ≤ 3 * ((Finset.range (h + 1)).image (fun i => r i % m)).card := by
  have hrh : 0 < r h := hr.last_pos
  have hm' : 2 * a < m * r h := by
    have hrh' : (0:ℝ) < r h := by exact_mod_cast hrh
    rw [div_lt_iff₀ hrh'] at hm
    exact_mod_cast hm
  have first : ∀ c : ℕ, ((Finset.range (h + 1)).filter (fun i => r i ≡ c [MOD m])).card ≤ 3 := by
    intro c
    by_contra hcon
    push_neg at hcon
    obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq (show 4 ≤
      ((Finset.range (h + 1)).filter (fun i => r i ≡ c [MOD m])).card by omega)
    have hmem : ∀ i : Fin 4, t.orderEmbOfFin htc i ∈
        (Finset.range (h + 1)).filter (fun i => r i ≡ c [MOD m]) :=
      fun i => hts (t.orderEmbOfFin_mem htc i)
    have hlt : ∀ i j : Fin 4, i < j → t.orderEmbOfFin htc i < t.orderEmbOfFin htc j :=
      fun i j hij => (t.orderEmbOfFin htc).strictMono hij
    have hcls : ∀ i : Fin 4, t.orderEmbOfFin htc i ≤ h ∧
        r (t.orderEmbOfFin htc i) ≡ c [MOD m] := by
      intro i
      have := hmem i
      rw [Finset.mem_filter, Finset.mem_range] at this
      exact ⟨by omega, this.2⟩
    have hdvd : ∀ i j : Fin 4,
        (m:ℤ) ∣ (r (t.orderEmbOfFin htc j) : ℤ) - r (t.orderEmbOfFin htc i) := by
      intro i j
      exact (Nat.modEq_iff_dvd).mp (((hcls i).2).trans ((hcls j).2).symm)
    exact four hr hab hm' (hlt 0 1 (by decide)) (hlt 1 2 (by decide)) (hlt 2 3 (by decide))
      (hcls 3).1 (hdvd 0 1) (hdvd 1 2) (hdvd 2 3) (hdvd 0 2) (hdvd 1 3)
  refine ⟨first, ?_⟩
  have key := Finset.card_le_mul_card_image (Finset.range (h+1)) 3 (f := fun i => r i % m) ?_
  · simpa using key
  · intro v _
    calc ((Finset.range (h+1)).filter (fun i => r i % m = v)).card
        ≤ ((Finset.range (h+1)).filter (fun i => r i ≡ v [MOD m])).card := by
          apply Finset.card_le_card
          intro i hi
          simp only [Finset.mem_filter] at hi ⊢
          refine ⟨hi.1, ?_⟩
          unfold Nat.ModEq
          rw [hi.2, ← hi.2, Nat.mod_mod]
      _ ≤ 3 := first v
