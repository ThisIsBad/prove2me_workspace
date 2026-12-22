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

theorem solution (d : ℕ) (a : ℝ) (hd : 3 < d)
    (h : Realizes d (d * (d + 1) / 2) a) :
    ∃ q : ℕ, 3 ≤ q ∧ Odd q ∧ d + 2 = q ^ 2 ∧
      a = 1 / (q : ℝ) := by
  obtain ⟨n, hn⟩ : ∃ n, n = d * (d + 1) / 2 := ⟨_, rfl⟩
  rw [← hn] at h
  obtain ⟨h0, h1, X, hx, ha, ha2⟩ := unpack h
  obtain ⟨a2, fr, -, -⟩ := tight (by omega) hn X a h1 hx ha2
  have ha0 : a ≠ 0 := by rintro rfl; simp at a2
  have hapos : 0 < a := lt_of_le_of_ne h0 (Ne.symm ha0)
  obtain ⟨S, S0, Ssy, S1, hG, hS⟩ := signs X a ha0 hx ha fr
  have hnd : d + 1 < n := by
    have : (d + 2) * 2 ≤ d * (d + 1) := by nlinarith
    omega
  have hd3 : (3:ℝ) < d := by exact_mod_cast hd
  -- 1 / a is rational
  have hsq : Real.sqrt ((d + 2 : ℕ) : ℝ) = 1 / a := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    field_simp
    push_cast
    linarith
  have hrat : ¬ Irrational (Real.sqrt ((d + 2 : ℕ) : ℝ)) := by
    rw [hsq]
    let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    have hij : i ≠ j := by simp [i, j]
    have h := hS i j
    rw [if_neg hij] at h
    have hs : (S i j : ℝ) * S i j = 1 := by
      rcases S1 i j hij with h | h <;> rw [h] <;> norm_num
    intro hirr
    apply hirr
    refine ⟨(2 * ((∑ k, S i k * S k j : ℤ) : ℚ) * S i j) / ((d:ℚ) - 3), ?_⟩
    have : (d:ℝ) - 3 ≠ 0 := by linarith
    push_cast
    rw [div_eq_div_iff this ha0]
    have h' : 2 * a * (∑ k, (S i k : ℝ) * S k j) = (d - 3) * S i j := by
      apply mul_left_cancel₀ ha0; linear_combination h
    linear_combination (S i j : ℝ) * h' + (d - 3 : ℝ) * hs
  rw [irrational_sqrt_natCast_iff, not_not] at hrat
  obtain ⟨q, hq⟩ := hrat
  have hq3 : 3 ≤ q := by
    by_contra hc
    have : q ≤ 2 := by omega
    have : q * q ≤ 2 * 2 := Nat.mul_le_mul this this
    omega
  have hqa : a * q = 1 := by
    have : Real.sqrt ((d + 2 : ℕ) : ℝ) = q := by
      rw [hq]; push_cast; exact Real.sqrt_mul_self (by positivity)
    rw [this] at hsq
    rw [hsq]; field_simp
  have hq0 : (q:ℝ) ≠ 0 := by positivity
  refine ⟨q, hq3, ?_, by rw [hq, sq], by field_simp; linarith⟩
  by_contra hodd
  rw [Nat.not_odd_iff_even] at hodd
  -- kernel vector
  let φ : (Fin n → ℝ) →ₗ[ℝ] (Fin d → ℝ) × ℝ :=
    { toFun := fun v => (fun k => ∑ i, v i * X i k, ∑ i, v i)
      map_add' := by
        intro u v; ext <;> simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro c v; ext <;> simp [Finset.mul_sum, mul_assoc] }
  have hker : LinearMap.ker φ ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp
    omega
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hker
  rw [LinearMap.mem_ker] at hv
  have hv1 : ∀ k, ∑ i, v i * X i k = 0 := fun k => congrFun (congrArg Prod.fst hv) k
  have hv2 : ∑ i, v i = 0 := congrArg Prod.snd hv
  have hGv : ∀ i, ∑ j, (X i ⬝ᵥ X j) * v j = 0 := by
    intro i
    simp only [dotProduct, Finset.sum_mul]
    rw [Finset.sum_comm]
    have : ∀ k, ∑ j, X i k * X j k * v j = X i k * ∑ j, v j * X j k := by
      intro k; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [this, hv1]; simp
  have hSv : ∀ i, ∑ j, (S i j : ℝ) * v j = - q * v i := by
    intro i
    have h := hGv i
    simp only [hG, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at h
    simp at h
    linear_combination q * h - (∑ j, (S i j : ℝ) * v j) * hqa
  let A : Matrix (Fin n) (Fin n) ℤ := fun i j => S i j + 1 + if i = j then (q:ℤ) else 0
  have hAe : ∀ (K : Type) [Ring K] (i j : Fin n), (A.map (Int.castRingHom K)) i j
      = (S i j : K) + 1 + if i = j then (q : K) else 0 := by
    intro K _ i j
    rw [Matrix.map_apply]
    change ((S i j + 1 + if i = j then (q:ℤ) else 0 : ℤ) : K) = _
    split_ifs <;> push_cast <;> rfl
  have hdet : (A.map (Int.castRingHom ℝ)).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨v, hv0, ?_⟩
    ext i
    simp only [mulVec, dotProduct, hAe ℝ, add_mul, Finset.sum_add_distrib, hSv, one_mul, hv2]
    simp
  have hdet0 : A.det = 0 := by
    have : ((A.det : ℤ) : ℝ) = 0 := by
      rw [← hdet]; exact (Int.castRingHom ℝ).map_det A
    exact_mod_cast this
  have h2 : A.map (Int.castRingHom (ZMod 2)) = 1 := by
    have hq2 : (q : ZMod 2) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]; exact hodd.two_dvd
    ext i j
    rw [hAe (ZMod 2)]
    by_cases hij : i = j
    · subst hij; rw [S0, hq2]; simp
    · rw [if_neg hij, Matrix.one_apply_ne hij]
      rcases S1 i j hij with h | h <;> rw [h]
      · decide
      · decide
  have := (Int.castRingHom (ZMod 2)).map_det A
  rw [hdet0] at this
  simp only [RingHom.mapMatrix_apply] at this
  rw [h2] at this
  simp at this
