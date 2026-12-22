import Definitions.Def_GerzonDimensions_Realizes
import Mathlib

open Matrix Finset

lemma sq_sum {d n : ℕ} (X : Fin n → Fin d → ℝ) (c : Fin n → ℝ) (A : Fin d → Fin d → ℝ)
    (h : ∀ k l, A k l = ∑ i, c i * (X i k * X i l)) (u : Fin d → ℝ) :
    ∑ k, ∑ l, A k l * (u k * u l) = ∑ i, c i * (X i ⬝ᵥ u) ^ 2 := by
  simp only [h, dotProduct, sq, Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_mul]
  have : ∀ k : Fin d, (∑ l, ∑ i, c i * (X i k * X i l) * (u k * u l))
      = ∑ i, ∑ l, c i * (X i k * X i l) * (u k * u l) := fun k => Finset.sum_comm
  simp only [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l _ => by ring

lemma pair {d n : ℕ} (X : Fin n → Fin d → ℝ) (a : ℝ)
    (hx : ∀ i, X i ⬝ᵥ X i = 1) (ha : ∀ i j, i ≠ j → (X i ⬝ᵥ X j) ^ 2 = a ^ 2)
    (c : Fin n → ℝ) (j : Fin n) :
    ∑ i, c i * (X i ⬝ᵥ X j) ^ 2 = (1 - a ^ 2) * c j + a ^ 2 * ∑ i, c i := by
  have : ∀ i, c i * (X i ⬝ᵥ X j) ^ 2
      = (if i = j then (1 - a ^ 2) * c i else 0) + a ^ 2 * c i := by
    intro i
    by_cases h : i = j
    · subst h; simp [hx]; ring
    · rw [ha i j h, if_neg h]; ring
  simp only [this, Finset.sum_add_distrib, Finset.mul_sum]
  simp

lemma span_sym {d n : ℕ} (hn : n = d * (d + 1) / 2) (X : Fin n → Fin d → ℝ) (a : ℝ)
    (h1 : a ^ 2 < 1)
    (hx : ∀ i, X i ⬝ᵥ X i = 1) (ha : ∀ i j, i ≠ j → (X i ⬝ᵥ X j) ^ 2 = a ^ 2)
    (A : Fin d → Fin d → ℝ) (hA : ∀ k l, A k l = A l k) :
    ∃ c : Fin n → ℝ, ∀ k l, A k l = ∑ i, c i * (X i k * X i l) := by
  let f : Fin n → Sym2 (Fin d) → ℝ := fun i =>
    Sym2.lift ⟨fun k l => X i k * X i l, fun k l => mul_comm _ _⟩
  have li : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : ∀ k l, (0:ℝ) = ∑ i, g i * (X i k * X i l) := by
      intro k l
      have := congrFun hg s(k,l)
      simpa [f, Finset.sum_apply] using this.symm
    have h2 : ∀ j, (1 - a ^ 2) * g j + a ^ 2 * ∑ i, g i = 0 := by
      intro j
      rw [← pair X a hx ha, ← sq_sum X g (fun _ _ => 0) h0]; simp
    have h3 : (1 - a ^ 2) * ∑ i, g i + n * (a ^ 2 * ∑ i, g i) = 0 := by
      have := Finset.sum_congr rfl (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) => h2 j)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum] at this
      simpa using this
    have h4 : ∑ i, g i = 0 := by
      have : (1 - a ^ 2 + n * a ^ 2) * ∑ i, g i = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · have : (0:ℝ) ≤ n * a ^ 2 := by positivity
        linarith
      · exact h
    intro i
    have := h2 i
    rw [h4, mul_zero, add_zero] at this
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact h
  have hc : Fintype.card (Fin n) = Module.finrank ℝ (Sym2 (Fin d) → ℝ) := by
    rw [Module.finrank_fintype_fun_eq_card, Sym2.card, Fintype.card_fin, Fintype.card_fin,
      Nat.choose_two_right, hn, Nat.add_sub_cancel, mul_comm]
  have hs := li.span_eq_top_of_card_eq_finrank' hc
  have hm : (Sym2.lift ⟨A, hA⟩ : Sym2 (Fin d) → ℝ) ∈ Submodule.span ℝ (Set.range f) := by
    rw [hs]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hm
  refine ⟨c, fun k l => ?_⟩
  have := congrFun hc s(k,l)
  simpa [f, Finset.sum_apply] using this.symm

lemma tight {d n : ℕ} (hd : 2 ≤ d) (hn : n = d * (d + 1) / 2) (X : Fin n → Fin d → ℝ) (a : ℝ)
    (h1 : a ^ 2 < 1)
    (hx : ∀ i, X i ⬝ᵥ X i = 1) (ha : ∀ i j, i ≠ j → (X i ⬝ᵥ X j) ^ 2 = a ^ 2) :
    a ^ 2 * (d + 2) = 1 ∧
    (∀ k l, ∑ i, X i k * X i l = if k = l then ((d:ℝ) + 1) / 2 else 0) ∧
    (∀ u : Fin d → ℝ, ∑ i, (X i ⬝ᵥ u) ^ 2 = ((d:ℝ) + 1) / 2 * (u ⬝ᵥ u)) ∧
    (∀ u : Fin d → ℝ, ∑ i, (X i ⬝ᵥ u) ^ 4 * (d + 2) = 3 * ((d:ℝ) + 1) / 2 * (u ⬝ᵥ u) ^ 2) := by
  have hn2 : (n:ℝ) * 2 = d * (d + 1) := by
    have : n * 2 = d * (d + 1) := by
      rw [hn]; exact Nat.div_mul_cancel (Nat.even_mul_succ_self d).two_dvd
    exact_mod_cast this
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have tr : ∀ (c : Fin n → ℝ) (A : Fin d → Fin d → ℝ),
      (∀ k l, A k l = ∑ i, c i * (X i k * X i l)) → ∑ k, A k k = ∑ i, c i := by
    intro c A h
    simp only [h]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum]
    have := hx i
    simp only [dotProduct] at this
    rw [this, mul_one]
  obtain ⟨c, hc⟩ := span_sym hn X a h1 hx ha (fun k l => if k = l then 1 else 0)
    (fun k l => by simp [eq_comm])
  have t1 := tr c _ hc
  simp at t1
  have c1 : ∀ j, (1 - a ^ 2) * c j + a ^ 2 * d = 1 := by
    intro j
    rw [t1, ← pair X a hx ha, ← sq_sum X c _ hc]
    simpa [dotProduct] using hx j
  have h3 : (1 - a ^ 2) * d + n * (a ^ 2 * d) = n := by
    have := Finset.sum_congr rfl (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) => c1 j)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← t1] at this
    simpa using this
  have a2 : a ^ 2 * (d + 2) = 1 := by
    have : (d:ℝ) * (d - 1) * (a ^ 2 * (d + 2) - 1) = 0 := by
      linear_combination 2 * h3 + (1 - a^2*d) * hn2
    rcases mul_eq_zero.1 this with h | h
    · rcases mul_eq_zero.1 h with h | h <;> linarith
    · linarith
  have c2 : ∀ j, c j * (d + 1) = 2 := by
    intro j
    have h := c1 j
    have : (d + 1:ℝ) * c j - 2 = 0 := by
      linear_combination (d+2:ℝ) * h + (c j - d) * a2
    linarith
  have fr : ∀ k l, ∑ i, X i k * X i l = if k = l then ((d:ℝ) + 1) / 2 else 0 := by
    intro k l
    have h := hc k l
    have e : ∀ i, X i k * X i l = (d + 1) / 2 * (c i * (X i k * X i l)) := by
      intro i; linear_combination (-(X i k * X i l) / 2) * c2 i
    rw [Finset.sum_congr rfl (fun i _ => e i), ← Finset.mul_sum, ← h]
    split_ifs <;> simp
  have s2 : ∀ u : Fin d → ℝ, ∑ i, (X i ⬝ᵥ u) ^ 2 = ((d:ℝ) + 1) / 2 * (u ⬝ᵥ u) := by
    intro u
    have := sq_sum X (fun _ => 1) (fun k l => if k = l then ((d:ℝ) + 1) / 2 else 0)
      (fun k l => by simp [fr]) u
    simp only [one_mul] at this
    rw [← this]
    simp [dotProduct, Finset.mul_sum]
  refine ⟨a2, fr, s2, fun u => ?_⟩
  obtain ⟨c, hc⟩ := span_sym hn X a h1 hx ha (fun k l => u k * u l) (fun k l => mul_comm _ _)
  have t := tr c _ hc
  have q : ∀ j, (X j ⬝ᵥ u) ^ 2 = (1 - a ^ 2) * c j + a ^ 2 * (u ⬝ᵥ u) := by
    intro j
    rw [show u ⬝ᵥ u = ∑ i, c i from t, ← pair X a hx ha, ← sq_sum X c _ hc]
    simp only [dotProduct, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have r : ∑ i, c i * (X i ⬝ᵥ u) ^ 2 = (u ⬝ᵥ u) ^ 2 := by
    rw [← sq_sum X c _ hc]
    simp only [dotProduct, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have : ∑ i, (X i ⬝ᵥ u) ^ 4
      = (1 - a ^ 2) * (u ⬝ᵥ u) ^ 2 + a ^ 2 * (u ⬝ᵥ u) * (((d:ℝ) + 1) / 2 * (u ⬝ᵥ u)) := by
    rw [← r, ← s2 u, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination (X i ⬝ᵥ u) ^ 2 * q i
  rw [← Finset.sum_mul, this]
  linear_combination ((u ⬝ᵥ u) ^ 2 * ((d + 1)/2 - 1)) * a2

lemma unpack {d n : ℕ} {a : ℝ} (h : GerzonDimensions_Realizes d n a) :
    0 ≤ a ∧ a ^ 2 < 1 ∧ ∃ X : Fin n → Fin d → ℝ, (∀ i, X i ⬝ᵥ X i = 1) ∧
      (∀ i j, i ≠ j → |X i ⬝ᵥ X j| = a) ∧ (∀ i j, i ≠ j → (X i ⬝ᵥ X j) ^ 2 = a ^ 2) := by
  obtain ⟨h0, h1, x, hx, hxy⟩ := h
  have e : ∀ i j, (fun k => x i k) ⬝ᵥ (fun k => x j k) = inner ℝ (x i) (x j) := by
    intro i j
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  have e2 : ∀ i j, i ≠ j → |(fun k => x i k) ⬝ᵥ (fun k => x j k)| = a := by
    intro i j hij
    rw [e]; exact hxy i j hij
  refine ⟨h0, by nlinarith, fun i k => x i k, fun i => ?_, e2, fun i j hij => ?_⟩
  · rw [e, real_inner_self_eq_norm_sq, hx]; norm_num
  · rw [← e2 i j hij, sq_abs]

lemma gram_sq {d n : ℕ} (X : Fin n → Fin d → ℝ)
    (fr : ∀ k l, ∑ i, X i k * X i l = if k = l then ((d:ℝ) + 1) / 2 else 0) (u v : Fin d → ℝ) :
    ∑ k, (u ⬝ᵥ X k) * (X k ⬝ᵥ v) = ((d:ℝ) + 1) / 2 * (u ⬝ᵥ v) := by
  have : ∀ k, (u ⬝ᵥ X k) * (X k ⬝ᵥ v) = ∑ a, ∑ b, u a * v b * (X k a * X k b) := by
    intro k
    simp only [dotProduct, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
  simp only [this]
  rw [Finset.sum_comm]
  simp only [dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, fr]
  simp
  ring

lemma signs {d n : ℕ} (X : Fin n → Fin d → ℝ) (a : ℝ) (ha0 : a ≠ 0)
    (hx : ∀ i, X i ⬝ᵥ X i = 1) (ha : ∀ i j, i ≠ j → |X i ⬝ᵥ X j| = a)
    (fr : ∀ k l, ∑ i, X i k * X i l = if k = l then ((d:ℝ) + 1) / 2 else 0) :
    ∃ S : Fin n → Fin n → ℤ, (∀ i, S i i = 0) ∧ (∀ i j, S i j = S j i) ∧
      (∀ i j, i ≠ j → S i j = 1 ∨ S i j = -1) ∧
      (∀ i j, X i ⬝ᵥ X j = (if i = j then 1 else 0) + a * S i j) ∧
      ∀ i j, 2 * a ^ 2 * (∑ k, (S i k : ℝ) * S k j)
        = (if i = j then (d:ℝ) - 1 else 0) + a * (d - 3) * S i j := by
  let S : Fin n → Fin n → ℤ := fun i j =>
    if i = j then 0 else if X i ⬝ᵥ X j = a then 1 else -1
  have hG : ∀ i j, X i ⬝ᵥ X j = (if i = j then 1 else 0) + a * S i j := by
    intro i j
    by_cases h : i = j
    · subst h; simp [S, hx]
    · by_cases h2 : X i ⬝ᵥ X j = a
      · simp [S, h, h2]
      · have h3 := ha i j h
        have : X i ⬝ᵥ X j = -a := by
          rcases abs_choice (X i ⬝ᵥ X j) with h4 | h4 <;> rw [h4] at h3
          · exact absurd h3 h2
          · linarith
        simp [S, h, h2, this]
  refine ⟨S, fun i => by simp [S], fun i j => ?_, fun i j h => ?_, hG, fun i j => ?_⟩
  · simp only [S, dotProduct_comm (X i) (X j), eq_comm (a := i)]
  · simp only [S, if_neg h]; split_ifs <;> simp
  · have h := gram_sq X fr (X i) (X j)
    simp only [hG] at h
    have e : ∀ k, ((if i = k then (1:ℝ) else 0) + a * S i k) * ((if k = j then (1:ℝ) else 0) + a * S k j)
       = (if i = k then (if k = j then (1:ℝ) else 0) + a * S k j else 0) +
         (if k = j then a * S i k else 0) + a ^ 2 * (S i k * S k j) := by
      intro k; split_ifs <;> ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum] at h
    simp at h
    split_ifs at h ⊢ <;> linear_combination 2 * h

open GerzonDimensions

lemma factor {n d : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (hs : ∀ i j, P i j = P j i)
    (hi : P * P = P) (ht : P.trace = d) :
    ∃ Y : Fin n → EuclideanSpace ℝ (Fin d), ∀ i j, inner ℝ (Y i) (Y j) = P i j := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let f : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := Matrix.toLin b b P
  have hf : IsIdempotentElem f := by
    change f * f = f
    rw [Module.End.mul_eq_comp, ← Matrix.toLin_mul b b b, hi]
  have hr : Module.finrank ℝ (LinearMap.range f) = d := by
    have h1 := (LinearMap.IsIdempotentElem.isProj_range f hf).trace
    have h2 : LinearMap.trace ℝ _ f = P.trace := Matrix.trace_toLin_eq P b
    rw [h2, ht] at h1
    exact_mod_cast h1.symm
  let o := (stdOrthonormalBasis ℝ (LinearMap.range f)).reindex (finCongr hr)
  refine ⟨fun i => o.repr ⟨f (b i), LinearMap.mem_range_self f _⟩, fun i j => ?_⟩
  rw [LinearIsometryEquiv.inner_map_map, Submodule.coe_inner]
  have hc : ∀ i l, (f (b i)) l = P l i := by
    intro i l
    simp only [f, Matrix.toLin_self]
    simp [b, Finset.sum_apply, Pi.single_apply]
  simp only [PiLp.inner_apply, hc]
  have := congrFun (congrFun hi i) j
  rw [Matrix.mul_apply] at this
  rw [← this]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hs i l]
  simp [mul_comm]

theorem solution (d q : ℕ) (hq : 3 ≤ q) (ho : Odd q)
    (hd : d + 2 = q ^ 2) :
    let n := d * (d + 1) / 2
    Realizes d n (1 / (q : ℝ)) ↔
      ∃ S : Fin n → Fin n → ℤ,
        (∀ i, S i i = 0) ∧
        (∀ i j, S i j = S j i) ∧
        (∀ i j, i ≠ j → S i j = 1 ∨ S i j = -1) ∧
        ∀ i j, 2 * (∑ k, S i k * S k j) =
          (q : ℤ) * ((d : ℤ) - 3) * S i j +
          (if i = j then 2 * ((n : ℤ) - 1) else 0) := by
  intro n
  have hn : n = d * (d + 1) / 2 := rfl
  clear_value n
  have hd7 : 7 ≤ d := by nlinarith
  have hq0 : (q:ℝ) ≠ 0 := by
    have : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    exact this.ne'
  have hdr : (d:ℝ) + 2 = q ^ 2 := by exact_mod_cast hd
  have hn2 : (n:ℝ) * 2 = d * (d + 1) := by
    have : n * 2 = d * (d + 1) := by
      rw [hn]; exact Nat.div_mul_cancel (Nat.even_mul_succ_self d).two_dvd
    exact_mod_cast this
  constructor
  · intro h
    obtain ⟨h0, h1, X, hx, ha, ha2⟩ := unpack h
    obtain ⟨a2, fr, -, -⟩ := tight (by omega) hn X _ h1 hx ha2
    obtain ⟨S, S0, Ssy, S1, hG, hS⟩ := signs X _ (by positivity) hx ha fr
    refine ⟨S, S0, Ssy, S1, fun i j => ?_⟩
    have h := hS i j
    have h' : (2 * ∑ k, (S i k : ℝ) * S k j)
        = q * (d - 3) * S i j + (if i = j then 2 * ((n:ℝ) - 1) else 0) := by
      field_simp at h
      split_ifs at h ⊢
      · linear_combination h - (d - 1 : ℝ) * hdr - hn2
      · linear_combination h
    have h2 : (((2 * ∑ k, S i k * S k j : ℤ)) : ℝ)
        = ((q * (d - 3) * S i j + (if i = j then 2 * ((n:ℤ) - 1) else 0) : ℤ) : ℝ) := by
      push_cast
      exact h'
    exact_mod_cast h2
  · rintro ⟨S, S0, Ssy, S1, hS⟩
    have hS' : ∀ i j, (2 * ∑ k, (S i k : ℝ) * S k j)
        = q * (d - 3) * S i j + (if i = j then 2 * ((n:ℝ) - 1) else 0) := by
      intro i j
      have := congrArg (fun z : ℤ => (z : ℝ)) (hS i j)
      push_cast at this
      exact this
    have hd1 : (d:ℝ) + 1 ≠ 0 := by positivity
    let G : Matrix (Fin n) (Fin n) ℝ := fun i j => (if i = j then 1 else 0) + 1 / q * S i j
    have hGG : ∀ i j, ∑ k, G i k * G k j = ((d:ℝ) + 1) / 2 * G i j := by
      intro i j
      have e : ∀ k, G i k * G k j
         = (if i = k then (if k = j then (1:ℝ) else 0) + 1 / (q:ℝ) * (S k j : ℝ) else (0:ℝ)) +
           (if k = j then 1 / (q:ℝ) * (S i k : ℝ) else (0:ℝ)) + (1 / (q:ℝ)) ^ 2 * (S i k * S k j) := by
        intro k; simp only [G]; split_ifs <;> ring
      simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum]
      have h := hS' i j
      have h2 : ∑ k, (S i k : ℝ) * S k j
          = (q * (d - 3) * S i j + (if i = j then 2 * ((n:ℝ) - 1) else 0)) / 2 := by linarith
      rw [h2]
      simp [G]
      split_ifs
      · field_simp
        linear_combination hn2 + (d - 1 : ℝ) * hdr
      · field_simp
        ring
    let P : Matrix (Fin n) (Fin n) ℝ := fun i j => 2 / ((d:ℝ) + 1) * G i j
    obtain ⟨Y, hY⟩ := factor (d := d) P
      (fun i j => by simp only [P, G, Ssy i j, eq_comm (a := i)])
      (by
        ext i j
        rw [Matrix.mul_apply]
        have : ∀ k, P i k * P k j = (2 / ((d:ℝ) + 1)) ^ 2 * (G i k * G k j) := by
          intro k; simp only [P]; ring
        simp only [this, ← Finset.mul_sum, hGG, P]
        field_simp)
      (by
        have hPi : ∀ i, P i i = 2 / ((d:ℝ) + 1) := by intro i; simp [P, G, S0]
        change ∑ i, P i i = d
        simp only [hPi]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
        linarith)
    have hc : Real.sqrt (((d:ℝ) + 1) / 2) * Real.sqrt (((d:ℝ) + 1) / 2) = ((d:ℝ) + 1) / 2 :=
      Real.mul_self_sqrt (by positivity)
    have hin : ∀ i j, inner ℝ (Real.sqrt (((d:ℝ) + 1) / 2) • Y i)
        (Real.sqrt (((d:ℝ) + 1) / 2) • Y j) = G i j := by
      intro i j
      rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, hc, hY]
      simp only [P]
      field_simp
    have hq3 : (3:ℝ) ≤ q := by exact_mod_cast hq
    refine ⟨by positivity, ?_, fun i => Real.sqrt (((d:ℝ) + 1) / 2) • Y i, fun i => ?_,
      fun i j hij => ?_⟩
    · rw [div_lt_one (by linarith)]; linarith
    · have h : ‖Real.sqrt (((d:ℝ) + 1) / 2) • Y i‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, hin]; simp [G, S0]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
    · rw [hin]
      rcases S1 i j hij with h | h <;> simp [G, hij, h]
