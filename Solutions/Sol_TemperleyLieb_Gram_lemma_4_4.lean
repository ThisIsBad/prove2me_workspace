import Mathlib
import Definitions.Def_TemperleyLieb_Gram_Models

namespace TLG
open TemperleyLieb.Gram

section A
variable {S : Type*} [CommRing S] {δ : S} {n : ℕ}

theorem e_out {i : ℕ} (h : ¬ (1 ≤ i ∧ i < n)) : e S δ n i = 0 := by
  unfold e; rw [dif_neg h]

theorem e_sq (i : ℕ) : e S δ n i * e S δ n i = δ • e S δ n i := by
  by_cases h : 1 ≤ i ∧ i < n
  · unfold e; rw [dif_pos h, ← map_mul, ← map_smul]
    exact RingQuot.mkAlgHom_rel S (Rel.sq _)
  · rw [e_out h]; simp

theorem e_up (i : ℕ) (h1 : 1 ≤ i) (h2 : i + 1 < n) :
    e S δ n i * e S δ n (i+1) * e S δ n i = e S δ n i := by
  have h : 1 ≤ i ∧ i < n := by omega
  have h' : 1 ≤ i + 1 ∧ i + 1 < n := by omega
  unfold e; rw [dif_pos h, dif_pos h', ← map_mul, ← map_mul]
  exact RingQuot.mkAlgHom_rel S (Rel.up _ _ (by simp; omega))

theorem e_down (i : ℕ) (h1 : 1 ≤ i) (h2 : i + 1 < n) :
    e S δ n (i+1) * e S δ n i * e S δ n (i+1) = e S δ n (i+1) := by
  have h : 1 ≤ i ∧ i < n := by omega
  have h' : 1 ≤ i + 1 ∧ i + 1 < n := by omega
  unfold e; rw [dif_pos h, dif_pos h', ← map_mul, ← map_mul]
  exact RingQuot.mkAlgHom_rel S (Rel.down _ _ (by simp; omega))

theorem e_far (i j : ℕ) (hij : i + 2 ≤ j ∨ j + 2 ≤ i) :
    e S δ n i * e S δ n j = e S δ n j * e S δ n i := by
  by_cases h : 1 ≤ i ∧ i < n
  · by_cases h' : 1 ≤ j ∧ j < n
    · unfold e; rw [dif_pos h, dif_pos h', ← map_mul, ← map_mul]
      exact RingQuot.mkAlgHom_rel S (Rel.far _ _ (by simp; omega))
    · rw [e_out h']; simp
  · rw [e_out h]; simp

/-- induction principle -/
theorem TL_induction {C : TL S δ n → Prop} (h1 : C 1) (he : ∀ i, 1 ≤ i → i < n → C (e S δ n i))
    (hadd : ∀ a b, C a → C b → C (a + b)) (hmul : ∀ a b, C a → C b → C (a * b))
    (hsmul : ∀ (s : S) a, C a → C (s • a)) (x : TL S δ n) : C x := by
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective S (Rel S δ n) x
  induction y using FreeAlgebra.induction with
  | grade0 r => 
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]; exact hsmul _ _ h1
  | grade1 i =>
    have := he (i.1+1) (by omega) (by omega)
    unfold e at this
    rw [dif_pos (by omega)] at this
    simpa using this
  | mul a b ha hb => rw [map_mul]; exact hmul _ _ ha hb
  | add a b ha hb => rw [map_add]; exact hadd _ _ ha hb

/-! ### the anti-involution -/
noncomputable def starHom (S : Type*) [CommRing S] (δ : S) (n : ℕ) : TL S δ n →ₐ[S] (TL S δ n)ᵐᵒᵖ :=
  RingQuot.liftAlgHom S ⟨FreeAlgebra.lift S (fun i : Fin (n-1) => MulOpposite.op (e S δ n (i.1+1))), by
    intro x y h
    induction h with
    | sq i => 
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply]
      rw [← MulOpposite.op_mul, e_sq]; rfl
    | up i j h => 
      simp only [map_mul, FreeAlgebra.lift_ι_apply]
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, h, ← mul_assoc, e_up _ (by omega) (by omega)]
    | down i j h => 
      simp only [map_mul, FreeAlgebra.lift_ι_apply]
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, h, ← mul_assoc, e_down _ (by omega) (by omega)]
    | far i j h => 
      simp only [map_mul, FreeAlgebra.lift_ι_apply]
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, e_far _ _ (by omega)]⟩

noncomputable def st (S : Type*) [CommRing S] (δ : S) (n : ℕ) : TL S δ n →ₗ[S] TL S δ n :=
  (MulOpposite.opLinearEquiv S).symm.toLinearMap ∘ₗ (starHom S δ n).toLinearMap

theorem st_mul (x y : TL S δ n) : st S δ n (x * y) = st S δ n y * st S δ n x := by
  simp [st]

theorem st_one : st S δ n 1 = 1 := by simp [st]

theorem st_e (i : ℕ) : st S δ n (e S δ n i) = e S δ n i := by
  by_cases h : 1 ≤ i ∧ i < n
  · conv_lhs => unfold e
    rw [dif_pos h]
    simp only [st, starHom, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
    simp [Nat.sub_add_cancel h.1]
  · rw [e_out h]; simp

theorem st_st (x : TL S δ n) : st S δ n (st S δ n x) = x := by
  induction x using TL_induction with
  | h1 => simp [st_one]
  | he i _ _ => simp [st_e]
  | hadd a b ha hb => simp [ha, hb]
  | hmul a b ha hb => simp [st_mul, ha, hb]
  | hsmul s a ha => simp [ha]

/-! ### ascending words -/
/-- `E a b = e_a e_{a+1} ⋯ e_{b-1}` -/
noncomputable def E (S : Type*) [CommRing S] (δ : S) (n a b : ℕ) : TL S δ n :=
  ((List.range' a (b - a)).map (e S δ n)).prod

theorem E_self (a : ℕ) : E S δ n a a = 1 := by simp [E]

theorem E_succ (a b : ℕ) (h : a ≤ b) : E S δ n a (b+1) = E S δ n a b * e S δ n b := by
  unfold E
  rw [show b + 1 - a = (b - a) + 1 by omega, List.range'_concat]
  simp [show a + (b - a) = b by omega]

theorem w_eq (a b : ℕ) (h : a ≤ b) : w S δ n a b = E S δ n a b := by
  unfold w E
  rcases h.lt_or_eq with h | h
  · rw [if_pos h]
  · subst h; simp

theorem st_list_prod (l : List (TL S δ n)) :
    st S δ n l.prod = ((l.map (st S δ n)).reverse).prod := by
  induction l with
  | nil => simp [st_one]
  | cons a l ih => simp [st_mul, ih]

theorem w_star (a b : ℕ) (h : a ≤ b) : w S δ n b a = st S δ n (E S δ n a b) := by
  unfold w E
  rcases h.lt_or_eq with h | h
  · rw [if_neg (by omega), if_pos h, st_list_prod]
    simp [List.map_reverse, st_e, Function.comp_def]
  · subst h; simp [st_one]

/-- commutation of far words -/
theorem e_comm_E (i a b : ℕ) (h : i + 2 ≤ a) : Commute (e S δ n i) (E S δ n a b) := by
  unfold E
  apply Commute.list_prod_right
  intro x hx
  simp only [List.mem_map, List.mem_range'_1] at hx
  obtain ⟨j, hj, rfl⟩ := hx
  exact e_far _ _ (by omega)

/-! ### mLam -/
theorem mLam_zero : mLam S δ n 0 = 1 := by simp [mLam]
theorem mLam_succ (f : ℕ) : mLam S δ n (f+1) = mLam S δ n f * e S δ n (2*f+1) := by
  simp [mLam, List.range_succ]

theorem mLam_comm_e (f j : ℕ) (h : 2 * f + 1 ≤ j) : Commute (mLam S δ n f) (e S δ n j) := by
  unfold mLam
  apply Commute.list_prod_left
  intro x hx
  simp only [List.mem_map, List.mem_range] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  exact e_far _ _ (by omega)

theorem mLam_comm_e' (f j : ℕ) (h : j < f) : Commute (mLam S δ n f) (e S δ n (2*j+1)) := by
  unfold mLam
  apply Commute.list_prod_left
  intro x hx
  simp only [List.mem_map, List.mem_range] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  rcases lt_trichotomy i j with h' | h' | h'
  · exact e_far _ _ (by omega)
  · subst h'; exact Commute.refl _
  · exact e_far _ _ (by omega)

theorem st_mLam (f : ℕ) : st S δ n (mLam S δ n f) = mLam S δ n f := by
  induction f with
  | zero => simp [mLam_zero, st_one]
  | succ f ih => rw [mLam_succ, st_mul, ih, st_e]; exact ((mLam_comm_e f _ le_rfl).eq).symm

end A
end TLG

namespace TLG
open TemperleyLieb.Gram

section B
variable {S : Type*} [CommRing S] {δ : S} {n : ℕ}

theorem E_cons (a b : ℕ) (h : a < b) : E S δ n a b = e S δ n a * E S δ n (a+1) b := by
  unfold E
  rw [show b - a = (b - (a+1)) + 1 by omega, List.range'_succ]
  simp

/-- subalgebra generated by `e_j`, `a ≤ j < m` -/
noncomputable def Bs (S : Type*) [CommRing S] (δ : S) (n a m : ℕ) : Subalgebra S (TL S δ n) :=
  Algebra.adjoin S {x | ∃ j, a ≤ j ∧ j < m ∧ x = e S δ n j}

theorem e_mem {a m j : ℕ} (h1 : a ≤ j) (h2 : j < m) : e S δ n j ∈ Bs S δ n a m :=
  Algebra.subset_adjoin ⟨j, h1, h2, rfl⟩

theorem Bs_mono {a a' m m' : ℕ} (h1 : a' ≤ a) (h2 : m ≤ m') : Bs S δ n a m ≤ Bs S δ n a' m' := by
  apply Algebra.adjoin_mono
  rintro x ⟨j, h, h', rfl⟩
  exact ⟨j, by omega, by omega, rfl⟩

theorem E_mem {a b m : ℕ} (h2 : b ≤ m) (c : ℕ) (hc : c ≤ a) : E S δ n a b ∈ Bs S δ n c m := by
  unfold E
  apply Subalgebra.list_prod_mem
  intro x hx
  simp only [List.mem_map, List.mem_range'_1] at hx
  obtain ⟨j, hj, rfl⟩ := hx
  exact e_mem (by omega) (by omega)

theorem mLam_mem {f m : ℕ} (h : 2 * f ≤ m) : mLam S δ n f ∈ Bs S δ n 1 m := by
  unfold mLam
  apply Subalgebra.list_prod_mem
  intro x hx
  simp only [List.mem_map, List.mem_range] at hx
  obtain ⟨j, hj, rfl⟩ := hx
  exact e_mem (by omega) (by omega)

/-- a submodule containing 1-multiples and closed under right mult by generators -/
theorem Bs_right {a m : ℕ} (M : Submodule S (TL S δ n))
    (hM : ∀ x ∈ M, ∀ j, a ≤ j → j < m → x * e S δ n j ∈ M) :
    ∀ x ∈ M, ∀ b ∈ Bs S δ n a m, x * b ∈ M := by
  intro x hx b hb
  induction hb using Algebra.adjoin_induction generalizing x with
  | mem y hy => obtain ⟨j, h1, h2, rfl⟩ := hy; exact hM x hx j h1 h2
  | algebraMap r => rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]; exact M.smul_mem _ hx
  | add y z _ _ hy hz => rw [mul_add]; exact M.add_mem (hy x hx) (hz x hx)
  | mul y z _ _ hy hz => rw [← mul_assoc]; exact hz _ (hy x hx)

theorem Bs_comm_e {a m i : ℕ} (h : m + 1 ≤ i) (x : TL S δ n) (hx : x ∈ Bs S δ n a m) :
    x * e S δ n i = e S δ n i * x := by
  induction hx using Algebra.adjoin_induction with
  | mem y hy => obtain ⟨j, h1, h2, rfl⟩ := hy; exact e_far _ _ (by omega)
  | algebraMap r => exact (Algebra.commutes r _)
  | add y z _ _ hy hz => rw [add_mul, mul_add, hy, hz]
  | mul y z _ _ hy hz => rw [mul_assoc, hz, ← mul_assoc, hy, mul_assoc]

theorem Bs_comm_e' {a m i : ℕ} (h : i + 2 ≤ a) (x : TL S δ n) (hx : x ∈ Bs S δ n a m) :
    x * e S δ n i = e S δ n i * x := by
  induction hx using Algebra.adjoin_induction with
  | mem y hy => obtain ⟨j, h1, h2, rfl⟩ := hy; exact e_far _ _ (by omega)
  | algebraMap r => exact (Algebra.commutes r _)
  | add y z _ _ hy hz => rw [add_mul, mul_add, hy, hz]
  | mul y z _ _ hy hz => rw [mul_assoc, hz, ← mul_assoc, hy, mul_assoc]

noncomputable def Dsp (S : Type*) [CommRing S] (δ : S) (n a m : ℕ) : Submodule S (TL S δ n) :=
  Subalgebra.toSubmodule (Bs S δ n (a+1) m) ⊔
    Submodule.span S {x | a < m ∧ ∃ u ∈ Bs S δ n (a+1) m, ∃ v ∈ Bs S δ n (a+1) m, x = u * e S δ n a * v}

theorem D_of_C {a m : ℕ}
    (C : ∀ y ∈ Bs S δ n (a+1) m, ∃ y' ∈ Bs S δ n (a+2) m, e S δ n a * y * e S δ n a = e S δ n a * y') :
    ∀ x ∈ Bs S δ n a m, x ∈ Dsp S δ n a m := by
  intro x hx
  rw [← one_mul x]
  refine Bs_right (a := a) (m := m) _ ?_ 1 (Submodule.mem_sup_left (one_mem (Bs S δ n (a+1) m))) x hx
  intro x hx j h1 h2
  rw [Submodule.mem_sup] at hx
  obtain ⟨y, hy, z, hz, rfl⟩ := hx
  rw [add_mul]
  apply Submodule.add_mem
  · rcases h1.eq_or_lt with rfl | h1
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨h2, y, hy, 1, one_mem _, by simp⟩)
    · exact Submodule.mem_sup_left ((Bs S δ n (a+1) m).mul_mem hy (e_mem h1 h2))
  · induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨-, u, hu, v, hv, rfl⟩ := hx
      rcases h1.eq_or_lt with rfl | h1
      · obtain ⟨y', hy', h⟩ := C v hv
        refine Submodule.mem_sup_right (Submodule.subset_span ⟨h2, u, hu, y', Bs_mono (by omega) le_rfl hy', ?_⟩)
        rw [mul_assoc, mul_assoc, ← mul_assoc (e S δ n a), h, mul_assoc]
      · refine Submodule.mem_sup_right (Submodule.subset_span ⟨by omega, u, hu, v * e S δ n j, mul_mem hv (e_mem h1 h2), ?_⟩)
        rw [mul_assoc]
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx

theorem corner_C (m : ℕ) (hm : m ≤ n) : ∀ d a : ℕ, 1 ≤ a → m ≤ a + 1 + d →
    ∀ y ∈ Bs S δ n (a+1) m, ∃ y' ∈ Bs S δ n (a+2) m, e S δ n a * y * e S δ n a = e S δ n a * y' := by
  intro d
  induction d with
  | zero =>
    intro a ha h y hy
    have : Bs S δ n (a+1) m = ⊥ := by
      unfold Bs
      rw [eq_bot_iff, Algebra.adjoin_le_iff]
      rintro x ⟨j, h1, h2, -⟩; omega
    rw [this, Algebra.mem_bot] at hy
    obtain ⟨r, rfl⟩ := hy
    refine ⟨algebraMap S _ (r * δ), Subalgebra.algebraMap_mem _ _, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    simp [e_sq, smul_smul]
  | succ d ih =>
    intro a ha h y hy
    have hD := D_of_C (ih (a+1) (by omega) (by omega)) y hy
    clear hy
    rw [Dsp, Submodule.mem_sup] at hD
    obtain ⟨y, hy, z, hz, rfl⟩ := hD
    rw [Subalgebra.mem_toSubmodule] at hy
    have h1 : ∃ y' ∈ Bs S δ n (a+2) m, e S δ n a * y * e S δ n a = e S δ n a * y' := by
      refine ⟨δ • y, Subalgebra.smul_mem _ hy _, ?_⟩
      rw [mul_assoc, Bs_comm_e' le_rfl y hy, ← mul_assoc, e_sq]; simp
    have h2 : ∃ y' ∈ Bs S δ n (a+2) m, e S δ n a * z * e S δ n a = e S δ n a * y' := by
      clear h1
      induction hz using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨h', u, hu, v, hv, rfl⟩ := hx
        · refine ⟨u * v, mul_mem hu hv, ?_⟩
          have e1 := Bs_comm_e' le_rfl u hu
          have e2 := Bs_comm_e' le_rfl v hv
          calc e S δ n a * (u * e S δ n (a+1) * v) * e S δ n a
              = (e S δ n a * u) * e S δ n (a+1) * (v * e S δ n a) := by simp only [mul_assoc]
            _ = u * (e S δ n a * e S δ n (a+1) * e S δ n a) * v := by
                rw [e2, ← e1]; simp only [mul_assoc]
            _ = _ := by rw [e_up a ha (by omega), e1, mul_assoc]
      | zero => exact ⟨0, zero_mem _, by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨x', hx', ex⟩ := hx
        obtain ⟨y', hy', ey⟩ := hy
        exact ⟨x' + y', add_mem hx' hy', by rw [mul_add, add_mul, ex, ey, mul_add]⟩
      | smul r x _ hx =>
        obtain ⟨x', hx', ex⟩ := hx
        exact ⟨r • x', Subalgebra.smul_mem _ hx' _, by simp [ex]⟩
    obtain ⟨x', hx', ex⟩ := h1
    obtain ⟨y', hy', ey⟩ := h2
    exact ⟨x' + y', add_mem hx' hy', by rw [mul_add, add_mul, ex, ey, mul_add]⟩

theorem corner_e (m : ℕ) (hm : m ≤ n) (a : ℕ) (ha : 1 ≤ a) :
    ∀ x ∈ Bs S δ n a m, ∃ y' ∈ Bs S δ n (a+2) m, e S δ n a * x * e S δ n a = e S δ n a * y' := by
  intro x hx
  have C := corner_C (δ := δ) (S := S) m hm m a ha (by omega)
  have hD := D_of_C C x hx
  clear hx
  rw [Dsp, Submodule.mem_sup] at hD
  obtain ⟨y, hy, z, hz, rfl⟩ := hD
  have h2 : ∃ y' ∈ Bs S δ n (a+2) m, e S δ n a * z * e S δ n a = e S δ n a * y' := by
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨-, u, hu, v, hv, rfl⟩ := hx
      obtain ⟨u', hu', eu⟩ := C u hu
      obtain ⟨y', hy', ey⟩ := C (u' * v) (mul_mem (Bs_mono (by omega) le_rfl hu') hv)
      refine ⟨y', hy', ?_⟩
      rw [← ey]
      simp only [← mul_assoc]
      rw [eu]
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨x', hx', ex⟩ := hx
      obtain ⟨y', hy', ey⟩ := hy
      exact ⟨x' + y', add_mem hx' hy', by rw [mul_add, add_mul, ex, ey, mul_add]⟩
    | smul r x _ hx =>
      obtain ⟨x', hx', ex⟩ := hx
      exact ⟨r • x', Subalgebra.smul_mem _ hx' _, by simp [ex]⟩
  obtain ⟨x', hx', ex⟩ := C y hy
  obtain ⟨y', hy', ey⟩ := h2
  exact ⟨x' + y', add_mem hx' hy', by rw [mul_add, add_mul, ex, ey, mul_add]⟩

theorem corner_m (m : ℕ) (hm : m ≤ n) (f : ℕ) :
    ∀ x ∈ Bs S δ n 1 m, ∃ y ∈ Bs S δ n (2*f+1) m,
      mLam S δ n f * x * mLam S δ n f = mLam S δ n f * y := by
  induction f with
  | zero => intro x hx; exact ⟨x, by simpa using hx, by simp [mLam_zero]⟩
  | succ f ih =>
    intro x hx
    obtain ⟨y, hy, ey⟩ := ih x hx
    obtain ⟨z, hz, ez⟩ := corner_e m hm (2*f+1) (by omega) y hy
    refine ⟨z, by simpa [mul_add, add_assoc] using hz, ?_⟩
    have hc := (mLam_comm_e (S := S) (δ := δ) (n := n) f _ le_rfl).eq
    calc mLam S δ n (f+1) * x * mLam S δ n (f+1)
        = e S δ n (2*f+1) * (mLam S δ n f * x * mLam S δ n f) * e S δ n (2*f+1) := by
          rw [mLam_succ, hc]; simp only [mul_assoc]; rw [← hc]
      _ = _ := by rw [ey, ← mul_assoc, ← hc, mLam_succ, mul_assoc, mul_assoc, ← mul_assoc (e S δ n _) y,
                    ez, mul_assoc]

/-- the ideal at level m generated by `m_g` -/
noncomputable def J (S : Type*) [CommRing S] (δ : S) (n m g : ℕ) : Submodule S (TL S δ n) :=
  Submodule.span S {x | 2 * g ≤ m ∧ ∃ a ∈ Bs S δ n 1 m, ∃ b ∈ Bs S δ n 1 m, x = a * mLam S δ n g * b}

theorem J_mono {m m' g : ℕ} (h : m ≤ m') : J S δ n m g ≤ J S δ n m' g := by
  apply Submodule.span_mono
  rintro x ⟨h1, a, ha, b, hb, rfl⟩
  exact ⟨by omega, a, Bs_mono le_rfl h ha, b, Bs_mono le_rfl h hb, rfl⟩

theorem J_right {m g : ℕ} {x b : TL S δ n} (hx : x ∈ J S δ n m g) (hb : b ∈ Bs S δ n 1 m) :
    x * b ∈ J S δ n m g := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨h, u, hu, v, hv, rfl⟩ := hx
    exact Submodule.subset_span ⟨h, u, hu, v * b, mul_mem hv hb, by rw [mul_assoc]⟩
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx

theorem J_left {m g : ℕ} {x b : TL S δ n} (hx : x ∈ J S δ n m g) (hb : b ∈ Bs S δ n 1 m) :
    b * x ∈ J S δ n m g := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨h, u, hu, v, hv, rfl⟩ := hx
    exact Submodule.subset_span ⟨h, b * u, mul_mem hb hu, v, hv, by simp only [mul_assoc]⟩
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx

theorem mLam_e_mem_J {m f : ℕ} (hm : m ≤ n) (j : ℕ) (h1 : 2 * f + 1 ≤ j) (h2 : j < m) :
    mLam S δ n f * e S δ n j ∈ J S δ n m (f+1) := by
  induction j, h1 using Nat.le_induction with
  | base => 
    rw [← mLam_succ]
    exact Submodule.subset_span ⟨by omega, 1, one_mem _, 1, one_mem _, by simp⟩
  | succ j h1 ih =>
    have h := ih (by omega)
    have := J_left (J_right h (e_mem (j := j+1) (by omega) h2)) (e_mem (j := j+1) (by omega) h2)
    convert this using 1
    rw [← mul_assoc, ← mul_assoc, ← (mLam_comm_e f (j+1) (by omega)).eq, mul_assoc, mul_assoc,
      ← mul_assoc (e S δ n (j+1)), e_down j (by omega) (by omega)]

theorem mLam_Bs {m f : ℕ} (hm : m ≤ n) (y : TL S δ n) (hy : y ∈ Bs S δ n (2*f+1) m) :
    mLam S δ n f * y ∈ Submodule.span S {mLam S δ n f} ⊔ J S δ n m (f+1) := by
  refine Bs_right (a := 2*f+1) (m := m) _ ?_ _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) y hy
  intro x hx j h1 h2
  rw [Submodule.mem_sup] at hx
  obtain ⟨y, hy, z, hz, rfl⟩ := hx
  rw [Submodule.mem_span_singleton] at hy
  obtain ⟨r, rfl⟩ := hy
  rw [add_mul, smul_mul_assoc]
  exact Submodule.mem_sup_right (Submodule.add_mem _ (Submodule.smul_mem _ _ (mLam_e_mem_J hm j h1 h2))
    (J_right hz (e_mem (by omega) h2)))

theorem exU {m : ℕ} (hm : m ≤ n) (f : ℕ) (h : 2 * f + 1 ≤ m) :
    ∃ u ∈ Bs S δ n 1 m, mLam S δ n f * u * mLam S δ n f = mLam S δ n f := by
  induction f with
  | zero => exact ⟨1, one_mem _, by simp [mLam_zero]⟩
  | succ f ih =>
    obtain ⟨u, hu, eu⟩ := ih (by omega)
    refine ⟨u * e S δ n (2*f+1+1), mul_mem hu (e_mem (by omega) (by omega)), ?_⟩
    have hc := (mLam_comm_e (S := S) (δ := δ) (n := n) f _ le_rfl).eq
    have hc' := (mLam_comm_e (S := S) (δ := δ) (n := n) f (2*f+1+1) (by omega)).eq
    calc mLam S δ n (f+1) * (u * e S δ n (2*f+1+1)) * mLam S δ n (f+1)
        = e S δ n (2*f+1) * (mLam S δ n f * u * (e S δ n (2*f+1+1) * mLam S δ n f)) * e S δ n (2*f+1) := by
          rw [mLam_succ]; simp only [mul_assoc]
          rw [← mul_assoc (mLam S δ n f) (e S δ n (2*f+1)) (u * _), hc, mul_assoc]
      _ = e S δ n (2*f+1) * (mLam S δ n f * u * mLam S δ n f) * e S δ n (2*f+1+1) * e S δ n (2*f+1) := by
          rw [← hc']; simp only [mul_assoc]
      _ = _ := by rw [eu, ← hc, mul_assoc, mul_assoc, ← mul_assoc (e S δ n (2*f+1)),
                    e_up _ (by omega) (by omega), mLam_succ]

/-- unrolled `v`-words along up-down paths -/
inductive VP (S : Type*) [CommRing S] (δ : S) (n : ℕ) : ℕ → ℕ → TL S δ n → Prop
  | zero : VP S δ n 0 0 1
  | up {m f v} : VP S δ n m f v → VP S δ n (m+1) f v
  | cup {m f v} : VP S δ n m f v → 2 * (f + 1) ≤ m + 1 →
      VP S δ n (m+1) (f+1) (E S δ n (2*(f+1)) (m+1) * v)

theorem VP.le {m f v} (h : VP S δ n m f v) : 2 * f ≤ m := by
  induction h with
  | zero => simp
  | up _ ih => omega
  | cup _ h _ => omega

theorem VP.mem {m f v} (h : VP S δ n m f v) : v ∈ Bs S δ n 1 m := by
  induction h with
  | zero => exact one_mem _
  | up _ ih => exact Bs_mono le_rfl (by omega) ih
  | cup _ h ih => exact mul_mem (E_mem le_rfl _ (by omega)) (Bs_mono le_rfl (by omega) ih)

theorem VP_one (m f : ℕ) (h : 2 * f ≤ m) : VP S δ n m f 1 := by
  induction m generalizing f with
  | zero => obtain rfl : f = 0 := by omega
            exact VP.zero
  | succ m ih =>
    by_cases h' : 2 * f ≤ m
    · exact (ih f h').up
    · obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
      have := (ih g (by omega)).cup (by omega)
      rw [show m + 1 = 2 * (g + 1) by omega] at this ⊢
      rwa [E_self, one_mul] at this

noncomputable def N (S : Type*) [CommRing S] (δ : S) (n m f : ℕ) : Submodule S (TL S δ n) :=
  Submodule.span S {x | ∃ v, VP S δ n m f v ∧ x = mLam S δ n f * v}

theorem N_mono {m m' f : ℕ} (h : m ≤ m') : N S δ n m f ≤ N S δ n m' f := by
  induction m', h using Nat.le_induction with
  | base => exact le_rfl
  | succ m' _ ih =>
    refine ih.trans (Submodule.span_mono ?_)
    rintro x ⟨v, hv, rfl⟩
    exact ⟨v, hv.up, rfl⟩

def Step (S : Type*) [CommRing S] (δ : S) (n m : ℕ) : Prop :=
  ∀ f v, VP S δ n m f v → ∀ i, 1 ≤ i → i < m →
    mLam S δ n f * v * e S δ n i ∈ N S δ n m f ⊔ J S δ n m (f+1)

theorem Step.mul {m : ℕ} (hs : Step S δ n m) (f : ℕ) (x b : TL S δ n)
    (hx : x ∈ N S δ n m f ⊔ J S δ n m (f+1)) (hb : b ∈ Bs S δ n 1 m) :
    x * b ∈ N S δ n m f ⊔ J S δ n m (f+1) := by
  refine Bs_right _ ?_ x hx b hb
  intro x hx j h1 h2
  rw [Submodule.mem_sup] at hx
  obtain ⟨y, hy, z, hz, rfl⟩ := hx
  rw [add_mul]
  apply Submodule.add_mem
  · induction hy using Submodule.span_induction with
    | mem x hx => obtain ⟨v, hv, rfl⟩ := hx; exact hs f v hv j h1 h2
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx
  · exact Submodule.mem_sup_right (J_right hz (e_mem h1 h2))

theorem Step.base {m : ℕ} (hs : Step S δ n m) (f : ℕ) (hf : 2 * f ≤ m) (b : TL S δ n)
    (hb : b ∈ Bs S δ n 1 m) : mLam S δ n f * b ∈ N S δ n m f ⊔ J S δ n m (f+1) :=
  hs.mul f _ b (Submodule.mem_sup_left (Submodule.subset_span ⟨1, VP_one m f hf, by simp⟩)) hb

end B
end TLG

namespace TLG
open TemperleyLieb.Gram

section C
variable {S : Type*} [CommRing S] {δ : S} {n : ℕ}

theorem NJ_mono {m m' f : ℕ} (h : m ≤ m') :
    N S δ n m f ⊔ J S δ n m (f+1) ≤ N S δ n m' f ⊔ J S δ n m' (f+1) :=
  sup_le_sup (N_mono h) (J_mono h)

/-- the case `v` constant at the last step, times the new generator -/
theorem stepX {m : ℕ} (hm : m + 1 ≤ n) (h1 : 1 ≤ m) (f : ℕ) (v : TL S δ n) (hv : VP S δ n m f v) :
    mLam S δ n f * v * e S δ n m ∈ N S δ n (m+1) f ⊔ J S δ n (m+1) (f+1) := by
  cases hv with
  | zero => omega
  | @up m f v hv =>
    have h2 := hv.le
    rw [mul_assoc, Bs_comm_e le_rfl v hv.mem, ← mul_assoc]
    exact Submodule.mem_sup_right (J_right (mLam_e_mem_J hm (m+1) (by omega) (by omega))
      (Bs_mono le_rfl (by omega) hv.mem))
  | @cup m f v hv h =>
    refine Submodule.mem_sup_left (Submodule.subset_span ⟨_, hv.up.cup (by omega), ?_⟩)
    rw [mul_assoc, mul_assoc, Bs_comm_e le_rfl v hv.mem, E_succ _ (m+1) h, mul_assoc]

theorem N_mul_stepX {m : ℕ} (hm : m + 1 ≤ n) (h1 : 1 ≤ m) (f : ℕ) (x : TL S δ n)
    (hx : x ∈ N S δ n m f ⊔ J S δ n m (f+1)) :
    x * e S δ n m ∈ N S δ n (m+1) f ⊔ J S δ n (m+1) (f+1) := by
  rw [Submodule.mem_sup] at hx
  obtain ⟨y, hy, z, hz, rfl⟩ := hx
  rw [add_mul]
  apply Submodule.add_mem
  · induction hy using Submodule.span_induction with
    | mem x hx => obtain ⟨v, hv, rfl⟩ := hx; exact stepX hm h1 f v hv
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx
  · exact Submodule.mem_sup_right (J_right (J_mono (Nat.le_succ m) hz) (e_mem h1 (by omega)))

theorem step_all (m : ℕ) (hm : m ≤ n) : Step S δ n m := by
  induction m using Nat.strong_induction_on with
  | _ m IH =>
  intro f v hv i hi1 hi2
  cases hv with
  | zero => omega
  | @up m f v hv =>
    rcases (Nat.lt_succ_iff.1 hi2).lt_or_eq with hi | rfl
    · exact NJ_mono (Nat.le_succ m) (IH m (by omega) (by omega) f v hv i hi1 hi)
    · exact stepX hm hi1 f v hv
  | @cup m f v hv h =>
    rcases (Nat.lt_succ_iff.1 hi2).lt_or_eq with hi | rfl
    · -- old generator
      have hs := IH m (by omega) (by omega)
      have hx := hs f v hv i hi1 hi
      obtain ⟨u, hu, eu⟩ := exU (S := S) (δ := δ) (n := n) (m := m) (by omega) f (by omega)
      set x := mLam S δ n f * v * e S δ n i with hxd
      set E' := E S δ n (2*(f+1)) (m+1) with hE'
      have hEm : E' ∈ Bs S δ n 1 (m+1) := E_mem le_rfl _ (by omega)
      have hum : u ∈ Bs S δ n 1 (m+1) := Bs_mono le_rfl (by omega) hu
      have hc : Commute (mLam S δ n f) (E S δ n (2*f+1) (m+1)) := by
        unfold E
        apply Commute.list_prod_right
        intro x hx
        simp only [List.mem_map, List.mem_range'_1] at hx
        obtain ⟨j, hj, rfl⟩ := hx
        exact mLam_comm_e _ _ (by omega)
      have hW : mLam S δ n (f+1) * E' = E S δ n (2*f+1) (m+1) * mLam S δ n f := by
        rw [← hc.eq, E_cons (2*f+1) (m+1) (by omega), mLam_succ, mul_assoc]; rfl
      have key : mLam S δ n (f+1) * (E' * v) * e S δ n i = mLam S δ n (f+1) * (E' * u) * x := by
        calc _ = E S δ n (2*f+1) (m+1) * mLam S δ n f * v * e S δ n i := by
              rw [← hW]; simp only [mul_assoc]
          _ = E S δ n (2*f+1) (m+1) * (mLam S δ n f * u * mLam S δ n f) * v * e S δ n i := by rw [eu]
          _ = (E S δ n (2*f+1) (m+1) * mLam S δ n f) * u * x := by rw [hxd]; simp only [mul_assoc]
          _ = _ := by rw [← hW]; simp only [mul_assoc]
      rw [key]
      rw [Submodule.mem_sup] at hx
      obtain ⟨y, hy, z, hz, hyz⟩ := hx
      rw [← hyz, mul_add]
      apply Submodule.add_mem
      · clear hyz
        induction hy using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨v', hv', rfl⟩ := hx
          refine Submodule.mem_sup_left (Submodule.subset_span ⟨_, hv'.cup h, ?_⟩)
          calc _ = (mLam S δ n (f+1) * E') * u * mLam S δ n f * v' := by simp only [mul_assoc]
            _ = E S δ n (2*f+1) (m+1) * (mLam S δ n f * u * mLam S δ n f) * v' := by
              rw [hW]; simp only [mul_assoc]
            _ = _ := by rw [eu, ← hW]; simp only [mul_assoc]; rfl
        | zero => simp
        | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
        | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx
      · clear hyz
        induction hz using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨h2, a, ha, b, hb, rfl⟩ := hx
          obtain ⟨y', hy', ey⟩ := corner_m (S := S) (δ := δ) (n := n) (m+1) hm (f+1) (E' * u * a)
            (mul_mem (mul_mem hEm hum) (Bs_mono le_rfl (by omega) ha))
          have e1 : mLam S δ n (f+1) * (E' * u) * (a * mLam S δ n (f+1) * b) =
              mLam S δ n (f+1) * y' * b := by rw [← ey]; simp only [mul_assoc]
          rw [e1]
          have h3 := mLam_Bs hm y' hy'
          rw [Submodule.mem_sup] at h3
          obtain ⟨p, hp, q, hq, hpq⟩ := h3
          rw [Submodule.mem_span_singleton] at hp
          obtain ⟨r, rfl⟩ := hp
          rw [← hpq, add_mul, smul_mul_assoc]
          exact Submodule.add_mem _ (Submodule.smul_mem _ _ (NJ_mono (Nat.le_succ m) (hs.base (f+1) h2 b hb)))
            (Submodule.mem_sup_right (J_right hq (Bs_mono le_rfl (by omega) hb)))
        | zero => simp
        | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
        | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx
    · -- new generator `e_m`
      have hv0 := hv
      cases hv with
      | zero => omega
      | @up m f v hv =>
        have hcv := Bs_comm_e le_rfl v hv.mem
        have : mLam S δ n (f+1) * (E S δ n (2*(f+1)) (m+1+1) * v) * e S δ n (m+1) =
            δ • (mLam S δ n (f+1) * (E S δ n (2*(f+1)) (m+1+1) * v)) := by
          rw [mul_assoc, mul_assoc, hcv]
          rcases h.lt_or_eq with h' | h'
          · rw [E_succ _ (m+1) (by omega), mul_assoc, ← mul_assoc (e S δ n (m+1)), e_sq]
            simp [mul_assoc]
          · rw [← h', E_self, one_mul, one_mul, show m + 1 = 2 * f + 1 by omega, mLam_succ,
              ← mul_assoc, mul_assoc (mLam S δ n f), e_sq]
            simp
        rw [this]
        exact Submodule.smul_mem _ _ (Submodule.mem_sup_left (Submodule.subset_span ⟨_, hv0.cup h, rfl⟩))
      | @cup m f v hv h2 =>
        have hcv := Bs_comm_e le_rfl v hv.mem
        rcases h.lt_or_eq with h' | h'
        · have e1 : E S δ n (2*(f+1+1)) (m+1+1) * (E S δ n (2*(f+1)) (m+1) * v) * e S δ n (m+1) =
              E S δ n (2*(f+1+1)) (m+1) * E S δ n (2*(f+1)) m * v * e S δ n (m+1) := by
            have hcE := Bs_comm_e (S := S) (δ := δ) (n := n) (a := 1) (m := m) le_rfl
              (E S δ n (2*(f+1)) m) (E_mem le_rfl _ (by omega))
            calc _ = E S δ n (2*(f+1+1)) (m+1) * (e S δ n (m+1) * E S δ n (2*(f+1)) m) * e S δ n m
                      * (v * e S δ n (m+1)) := by
                  rw [E_succ (2*(f+1+1)) (m+1) (by omega), E_succ (2*(f+1)) m (by omega)]
                  simp only [mul_assoc]
              _ = E S δ n (2*(f+1+1)) (m+1) * E S δ n (2*(f+1)) m *
                    (e S δ n (m+1) * e S δ n m * e S δ n (m+1)) * v := by
                  rw [← hcE, hcv]; simp only [mul_assoc]
              _ = _ := by rw [e_down m (by omega) (by omega), mul_assoc _ v, hcv]; simp only [mul_assoc]
          rw [mul_assoc, e1, ← mul_assoc]
          apply N_mul_stepX hm (by omega)
          exact (IH (m+1) (by omega) (by omega)).base (f+1+1) (by omega) _
            (mul_mem (mul_mem (E_mem le_rfl _ (by omega)) (E_mem (by omega) _ (by omega)))
              (Bs_mono le_rfl (by omega) hv.mem))
        · obtain rfl : m = 2*f+1+1 := by omega
          have e1 : mLam S δ n (f+1+1) * (E S δ n (2*(f+1+1)) (2*f+1+1+1+1) *
              (E S δ n (2*(f+1)) (2*f+1+1+1) * v)) * e S δ n (2*f+1+1+1) =
              mLam S δ n (f+1) * v * e S δ n (2*f+1+1+1) := by
            rw [show 2*(f+1+1) = 2*f+1+1+1+1 by ring, show 2*(f+1) = 2*f+1+1 by ring, E_self,
              E_succ _ _ le_rfl, E_self, one_mul, one_mul, mLam_succ (f+1),
              show 2*(f+1)+1 = 2*f+1+1+1 by ring]
            calc _ = mLam S δ n (f+1) * (e S δ n (2*f+1+1+1) * e S δ n (2*f+1+1) *
                  (v * e S δ n (2*f+1+1+1))) := by simp only [mul_assoc]
              _ = mLam S δ n (f+1) * ((e S δ n (2*f+1+1+1) * e S δ n (2*f+1+1) *
                  e S δ n (2*f+1+1+1)) * v) := by rw [hcv]; simp only [mul_assoc]
              _ = _ := by rw [e_down _ (by omega) (by omega), ← hcv, mul_assoc]
          rw [e1]
          have h3 := (IH (2*f+1+1) (by omega) (by omega)).base (f+1) (by omega) v hv.mem
          have hJ : J S δ n (2*f+1+1) (f+1+1) = ⊥ := by
            unfold J; rw [Submodule.span_eq_bot]; rintro x ⟨h, -⟩; omega
          rw [hJ, sup_bot_eq] at h3
          apply Submodule.mem_sup_left
          generalize mLam S δ n (f+1) * v = y at h3
          induction h3 using Submodule.span_induction with
          | mem x hx =>
            obtain ⟨v', hv', rfl⟩ := hx
            refine Submodule.subset_span ⟨_, hv'.up.cup (by omega), ?_⟩
            rw [show 2*(f+1+1) = 2*f+1+1+1+1 by ring, E_self, one_mul, mul_assoc,
              Bs_comm_e le_rfl v' hv'.mem, mLam_succ (f+1), mul_assoc,
              show 2*(f+1)+1 = 2*f+1+1+1 by ring]
          | zero => simp
          | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
          | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx

/-- top-level ideals -/
theorem Bs_top : Bs S δ n 1 n = ⊤ := by
  rw [eq_top_iff]; rintro x -
  induction x using TL_induction with
  | h1 => exact one_mem _
  | he i h1 h2 => exact e_mem h1 h2
  | hadd a b ha hb => exact add_mem ha hb
  | hmul a b ha hb => exact mul_mem ha hb
  | hsmul s a ha => exact Subalgebra.smul_mem _ ha _

/-- span of the words `v_s* m_g v_t`, `g ≥ f` -/
noncomputable def HS (S : Type*) [CommRing S] (δ : S) (n f : ℕ) : Submodule S (TL S δ n) :=
  Submodule.span S {x | ∃ g, f ≤ g ∧ ∃ u v, VP S δ n n g u ∧ VP S δ n n g v ∧
    x = st S δ n u * mLam S δ n g * v}

theorem HS_anti {f g : ℕ} (h : f ≤ g) : HS S δ n g ≤ HS S δ n f := by
  apply Submodule.span_mono
  rintro x ⟨g', h', r⟩
  exact ⟨g', by omega, r⟩

theorem mLam_mul (f : ℕ) (h : 2 * f ≤ n) (b : TL S δ n) :
    mLam S δ n f * b ∈ N S δ n n f ⊔ J S δ n n (f+1) :=
  (step_all n le_rfl).base f h b (by rw [Bs_top]; trivial)

theorem J_le_HS : ∀ d f : ℕ, n < 2 * f + d → J S δ n n f ≤ HS S δ n f := by
  intro d
  induction d with
  | zero =>
    intro f h
    unfold J; rw [Submodule.span_le]; rintro x ⟨h', -⟩; omega
  | succ d ih =>
    intro f h
    have hJ : J S δ n n (f+1) ≤ HS S δ n (f+1) := ih (f+1) (by omega)
    unfold J; rw [Submodule.span_le]
    rintro x ⟨h2, a, -, b, -, rfl⟩
    -- left factor
    have ha := mLam_mul f h2 (st S δ n a)
    rw [Submodule.mem_sup] at ha
    obtain ⟨y, hy, z, hz, hyz⟩ := ha
    have ea : a * mLam S δ n f = st S δ n y + st S δ n z := by
      rw [← map_add, hyz, st_mul, st_st, st_mLam]
    have hz' : st S δ n z ∈ J S δ n n (f+1) := by
      clear hyz ea
      induction hz using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨h, a, -, b, -, rfl⟩ := hx
        exact Submodule.subset_span ⟨h, st S δ n b, by rw [Bs_top]; trivial, st S δ n a,
          by rw [Bs_top]; trivial, by rw [st_mul, st_mul, st_mLam, mul_assoc]⟩
      | zero => simp
      | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
    rw [SetLike.mem_coe, ea, add_mul]
    apply Submodule.add_mem
    · clear hyz ea
      induction hy using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨u, hu, rfl⟩ := hx
        rw [st_mul, st_mLam, mul_assoc]
        have hb := mLam_mul f h2 b
        rw [Submodule.mem_sup] at hb
        obtain ⟨y, hy, z, hz, hyz⟩ := hb
        rw [← hyz, mul_add]
        apply Submodule.add_mem
        · clear hyz
          induction hy using Submodule.span_induction with
          | mem x hx =>
            obtain ⟨v, hv, rfl⟩ := hx
            exact Submodule.subset_span ⟨f, le_rfl, u, v, hu, hv, by rw [mul_assoc]⟩
          | zero => simp
          | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
          | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx
        · exact HS_anti (Nat.le_succ f) (hJ (J_left hz (by rw [Bs_top]; trivial)))
      | zero => simp
      | add x y _ _ hx hy => rw [map_add, add_mul]; exact Submodule.add_mem _ hx hy
      | smul r x _ hx => rw [map_smul, smul_mul_assoc]; exact Submodule.smul_mem _ _ hx
    · exact HS_anti (Nat.le_succ f) (hJ (J_right hz' (by rw [Bs_top]; trivial)))

theorem J_le (f : ℕ) : J S δ n n f ≤ HS S δ n f := J_le_HS (n+1) f (by omega)

theorem HS_top : HS S δ n 0 = ⊤ := by
  rw [eq_top_iff]; rintro x -
  exact J_le 0 (Submodule.subset_span ⟨by omega, x, by rw [Bs_top]; trivial, 1, one_mem _,
    by simp [mLam_zero]⟩)

end C
end TLG

namespace TLG
open TemperleyLieb.Gram

/-! ### the polynomials in the fraction field -/
noncomputable def P (k : ℕ) : F := algebraMap R F (p k)

theorem P0 : P 0 = 0 := by simp [P, p]
theorem P1 : P 1 = 1 := by simp [P, p]
theorem Prec (k : ℕ) : P (k+2) = xF * P (k+1) - P k := by simp [P, p, xF]

theorem p_eval (k : ℕ) : (p k).eval 2 = k ∧ (p (k+1)).eval 2 = k + 1 := by
  induction k with
  | zero => simp [p]
  | succ k ih =>
    refine ⟨by simpa using ih.2, ?_⟩
    rw [p, Polynomial.eval_sub, Polynomial.eval_mul, ih.1, ih.2]
    simp; ring

theorem p_ne (k : ℕ) (h : k ≠ 0) : p k ≠ 0 := by
  intro h'
  have := (p_eval k).1
  rw [h'] at this
  simp at this; omega

theorem P_ne (k : ℕ) (h : k ≠ 0) : P k ≠ 0 := by
  unfold P
  rw [Ne, FaithfulSMul.algebraMap_eq_zero_iff]
  exact p_ne k h

theorem p_id (c d : ℕ) : p (c+1) * p (c+d) - p c * p (c+d+1) = p d := by
  induction c with
  | zero => simp [p]
  | succ c ih =>
    rw [← ih, p, show c + 1 + d + 1 = (c+d) + 2 by ring, p, show c+1+d = c+d+1 by ring]
    ring

theorem P_id (c d : ℕ) : P (c+1) * P (c+d) - P c * P (c+d+1) = P d := by
  simp only [P, ← map_mul, ← map_sub, p_id]

/-- central element eigenvalue at stage `k` with `c` cups -/
noncomputable def ze (k c : ℕ) : F := P c * P (k - c + 1)

theorem ze_rec (k c : ℕ) (h : c ≤ k) : ze (k+2) c - xF * ze (k+1) c = - ze k c := by
  unfold ze
  rw [show k + 2 - c + 1 = (k - c + 1) + 2 by omega, Prec, show k + 1 - c + 1 = k - c + 1 + 1 by omega]
  ring

/-! ### paths -/
def Good (t : ℕ → ℕ) : Prop := t 0 = 0 ∧ ∀ k, (t (k+1) = t k ∨ t (k+1) = t k + 1) ∧ 2 * t k ≤ k

/-- weights -/
noncomputable def V (h : ℕ) : F := P h / P (h+1)
noncomputable def U (h : ℕ) : F := P (h+2) / P (h+1)

theorem V0 : V 0 = 0 := by simp [V, P0]
theorem UV (h : ℕ) : U h + V h = xF := by
  have := P_ne (h+1) (by omega)
  unfold U V; field_simp; rw [Prec]; ring
theorem UV1 (h : ℕ) : U h * V (h+1) = 1 := by
  have := P_ne (h+1) (by omega)
  have := P_ne (h+2) (by omega)
  unfold U V; field_simp

theorem good_p {t : ℕ → ℕ} (h : Good t) {j : ℕ} (hj : t (j+2) = t j + 1) :
    Good (Function.update t (j+1) (t j)) := by
  refine ⟨by rw [Function.update_of_ne (by omega)]; exact h.1, fun k => ?_⟩
  have a0 := h.2 j
  have a1 := h.2 k
  have a2 := h.2 (k+1)
  simp only [Function.update_apply]
  constructor
  · split_ifs with h1 h2 h2
    · omega
    · obtain rfl : k = j := by omega
      left; rfl
    · subst h2; right; exact hj
    · exact a1.1
  · split_ifs with h1
    · omega
    · exact a1.2

theorem good_v {t : ℕ → ℕ} (h : Good t) {j : ℕ} (hj : t (j+2) = t j + 1) (h1 : 2 * t j + 1 ≤ j) :
    Good (Function.update t (j+1) (t j + 1)) := by
  refine ⟨by rw [Function.update_of_ne (by omega)]; exact h.1, fun k => ?_⟩
  have a0 := h.2 j
  have a1 := h.2 k
  have a2 := h.2 (k+1)
  simp only [Function.update_apply]
  constructor
  · split_ifs with h1 h2 h2
    · omega
    · obtain rfl : k = j := by omega
      right; rfl
    · subst h2; left; exact hj
    · exact a1.1
  · split_ifs with h1
    · omega
    · exact a1.2

noncomputable def Lw (j : ℕ) (t : ℕ → ℕ) : F := if t (j+1) = t j then U (j - 2 * t j) else 1

open Classical in
/-- the seminormal operator of the generator `e_{j+1}` -/
noncomputable def Op (j : ℕ) (φ : (ℕ → ℕ) → F) (t : ℕ → ℕ) : F :=
  if Good t ∧ t (j+2) = t j + 1 then
    Lw j t * (φ (Function.update t (j+1) (t j)) +
      V (j - 2 * t j) * φ (Function.update t (j+1) (t j + 1)))
  else 0

theorem Op_neg {j : ℕ} {φ : (ℕ → ℕ) → F} {t : ℕ → ℕ} (h : ¬ (Good t ∧ t (j+2) = t j + 1)) :
    Op j φ t = 0 := if_neg h
theorem Op_pos {j : ℕ} {φ : (ℕ → ℕ) → F} {t : ℕ → ℕ} (h : Good t) (h' : t (j+2) = t j + 1) :
    Op j φ t = Lw j t * (φ (Function.update t (j+1) (t j)) +
      V (j - 2 * t j) * φ (Function.update t (j+1) (t j + 1))) := if_pos ⟨h, h'⟩

/-- value at the "valley" path always is `V`-times consistent -/
theorem Op_v {j : ℕ} {φ : (ℕ → ℕ) → F} {t : ℕ → ℕ} (h : Good t) (h' : t (j+2) = t j + 1) :
    V (j - 2 * t j) * Op j φ (Function.update t (j+1) (t j + 1)) =
     V (j - 2 * t j) * (φ (Function.update t (j+1) (t j)) +
      V (j - 2 * t j) * φ (Function.update t (j+1) (t j + 1))) := by
  have a := (h.2 j).2
  by_cases h1 : 2 * t j + 1 ≤ j
  · have hg := good_v h h' h1
    rw [Op_pos hg (by simp [h'])]
    simp [Lw]
  · rw [show j - 2 * t j = 0 by omega, V0]; simp

theorem Op_p {j : ℕ} {φ : (ℕ → ℕ) → F} {t : ℕ → ℕ} (h : Good t) (h' : t (j+2) = t j + 1) :
    Op j φ (Function.update t (j+1) (t j)) =
     U (j - 2 * t j) * (φ (Function.update t (j+1) (t j)) +
      V (j - 2 * t j) * φ (Function.update t (j+1) (t j + 1))) := by
  rw [Op_pos (good_p h h') (by simp [h'])]
  simp [Lw]

theorem Op_sq (j : ℕ) (φ : (ℕ → ℕ) → F) : Op j (Op j φ) = xF • Op j φ := by
  funext t
  by_cases h : Good t ∧ t (j+2) = t j + 1
  · obtain ⟨h, h'⟩ := h
    rw [Pi.smul_apply, Op_pos h h', Op_v h h', Op_p h h', Op_pos h h', ← UV (j - 2 * t j), smul_eq_mul]
    ring
  · rw [Pi.smul_apply, Op_neg h, Op_neg h]; simp

theorem Op_far (i j : ℕ) (hij : i + 2 ≤ j) (φ : (ℕ → ℕ) → F) :
    Op i (Op j φ) = Op j (Op i φ) := by
  have key : ∀ (t : ℕ → ℕ) (a b : ℕ), Function.update (Function.update t (i+1) a) (j+1) b =
      Function.update (Function.update t (j+1) b) (i+1) a := fun t a b =>
    Function.update_comm (by omega) _ _ _
  funext t
  by_cases h : Good t
  swap
  · rw [Op_neg (fun h' => h h'.1), Op_neg (fun h' => h h'.1)]
  by_cases hi : t (i+2) = t i + 1
  · by_cases hj : t (j+2) = t j + 1
    · -- both windows open
      have ai := (h.2 i).2
      have aj := (h.2 j).2
      have e1 : ∀ a, Good (Function.update t (i+1) a) → Op j φ (Function.update t (i+1) a) =
          Lw j t * (φ (Function.update (Function.update t (j+1) (t j)) (i+1) a) + V (j - 2 * t j) *
            φ (Function.update (Function.update t (j+1) (t j + 1)) (i+1) a)) := by
        intro a ha
        have h1 : Function.update t (i+1) a j = t j := Function.update_of_ne (by omega) _ _
        have h2 : Function.update t (i+1) a (j+1) = t (j+1) := Function.update_of_ne (by omega) _ _
        have h3 : Function.update t (i+1) a (j+2) = t (j+2) := Function.update_of_ne (by omega) _ _
        rw [Op_pos ha (by rw [h1, h3, hj])]
        unfold Lw
        rw [h1, h2, key, key]
      have e2 : ∀ a, Good (Function.update t (j+1) a) → Op i φ (Function.update t (j+1) a) =
          Lw i t * (φ (Function.update (Function.update t (j+1) a) (i+1) (t i)) + V (i - 2 * t i) *
            φ (Function.update (Function.update t (j+1) a) (i+1) (t i + 1))) := by
        intro a ha
        have h1 : Function.update t (j+1) a i = t i := Function.update_of_ne (by omega) _ _
        have h2 : Function.update t (j+1) a (i+1) = t (i+1) := Function.update_of_ne (by omega) _ _
        have h3 : Function.update t (j+1) a (i+2) = t (i+2) := Function.update_of_ne (by omega) _ _
        rw [Op_pos ha (by rw [h1, h3, hi])]
        unfold Lw
        rw [h1, h2]
      rw [Op_pos h hi, Op_pos h hj, e1 _ (good_p h hi), e2 _ (good_p h hj)]
      have f1 : V (i - 2 * t i) * Op j φ (Function.update t (i+1) (t i + 1)) = V (i - 2 * t i) *
          (Lw j t * (φ (Function.update (Function.update t (j+1) (t j)) (i+1) (t i + 1)) + V (j - 2 * t j) *
            φ (Function.update (Function.update t (j+1) (t j + 1)) (i+1) (t i + 1)))) := by
        by_cases h1 : 2 * t i + 1 ≤ i
        · rw [e1 _ (good_v h hi h1)]
        · rw [show i - 2 * t i = 0 by omega, V0]; simp
      have f2 : V (j - 2 * t j) * Op i φ (Function.update t (j+1) (t j + 1)) = V (j - 2 * t j) *
          (Lw i t * (φ (Function.update (Function.update t (j+1) (t j + 1)) (i+1) (t i)) + V (i - 2 * t i) *
            φ (Function.update (Function.update t (j+1) (t j + 1)) (i+1) (t i + 1)))) := by
        by_cases h1 : 2 * t j + 1 ≤ j
        · rw [e2 _ (good_v h hj h1)]
        · rw [show j - 2 * t j = 0 by omega, V0]; simp
      rw [f1, f2]; ring
    · rw [Op_neg (t := t) (j := j) (fun h' => hj h'.2), Op_pos h hi]
      have : ∀ a, Op j φ (Function.update t (i+1) a) = 0 := by
        intro a
        apply Op_neg
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact fun h' => hj h'.2
      rw [this, this]; simp
  · rw [Op_neg (t := t) (j := i) (fun h' => hi h'.2)]
    by_cases hj : t (j+2) = t j + 1
    · rw [Op_pos h hj]
      have : ∀ a, Op i φ (Function.update t (j+1) a) = 0 := by
        intro a
        apply Op_neg
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact fun h' => hi h'.2
      rw [this, this]; simp
    · rw [Op_neg (fun h' => hj h'.2)]

theorem good_u {t : ℕ → ℕ} (h : Good t) (k : ℕ) : 2 * t k ≤ k := (h.2 k).2

/-- `e_j e_{j+1} e_j = e_j`, together with the version with a diagonal function of stage `j+1` inserted. -/
theorem Op_braid1 (j : ℕ) (φ : (ℕ → ℕ) → F) (g : ℕ → F) (t : ℕ → ℕ) (h : Good t) (h' : t (j+2) = t j + 1) :
    Op j (fun s => g (s (j+2)) * Op (j+1) (Op j φ) s) t = g (t (j+2)) * Op j φ t := by
  have a := h.2 j
  have a1 : (t (j+2) = t (j+1) ∨ t (j+2) = t (j+1) + 1) ∧ 2 * t (j+1) ≤ j + 1 := h.2 (j+1)
  have a2 : (t (j+3) = t (j+2) ∨ t (j+3) = t (j+2) + 1) ∧ 2 * t (j+2) ≤ j + 2 := h.2 (j+2)
  rw [Op_pos h h', Op_pos h h']
  have w1 : ∀ a, Function.update t (j+1) a (j+2) = t (j+2) := fun a => Function.update_of_ne (by omega) _ _
  have w2 : ∀ a, Function.update t (j+1) a (j+3) = t (j+3) := fun a => Function.update_of_ne (by omega) _ _
  have w3 : ∀ a, Function.update t (j+1) a (j+1) = a := fun a => Function.update_self _ _ _
  rw [w1, w1]
  rcases a2.1 with h3 | h3
  · -- third step up
    have e1 : V (j - 2 * t j) * (g (t (j+2)) * Op (j+1) (Op j φ) (Function.update t (j+1) (t j + 1))) = 0 := by
      rw [Op_neg]
      · simp
      · rintro ⟨-, h4⟩
        rw [show j + 1 + 2 = j + 3 by ring, w2, w3, h3, h'] at h4; omega
    rw [e1]
    have hg := good_p h h'
    rw [Op_pos hg (by rw [show j + 1 + 2 = j + 3 by ring, w2, w3, h3, h'])]
    rw [w3]
    have e2 : Lw (j+1) (Function.update t (j+1) (t j)) = 1 := by
      unfold Lw; rw [show j+1+1 = j+2 by ring, w1, w3, if_neg (by omega)]
    have e3 : Function.update (Function.update t (j+1) (t j)) (j+1+1) (t j + 1) = Function.update t (j+1) (t j) := by
      rw [Function.update_eq_self_iff, w1, h']
    have e4 : Op j φ (Function.update (Function.update t (j+1) (t j)) (j+1+1) (t j)) = 0 := by
      apply Op_neg
      rintro ⟨-, h4⟩
      rw [Function.update_of_ne (a := j) (by omega), Function.update_of_ne (a := j) (by omega),
        show j + 1 + 1 = j + 2 by ring, Function.update_self] at h4
      omega
    rw [e2, e3, e4, Op_p h h', show j + 1 - 2 * t j = j - 2 * t j + 1 by omega]
    have := UV1 (j - 2 * t j)
    linear_combination (g (t (j+2)) * Lw j t * (φ (Function.update t (j+1) (t j)) +
      V (j - 2 * t j) * φ (Function.update t (j+1) (t j + 1)))) * this
  · have hh : 2 * t j + 1 ≤ j := by have := good_u h (j+3); omega
    have e1 : g (t (j+2)) * Op (j+1) (Op j φ) (Function.update t (j+1) (t j)) = 0 := by
      rw [Op_neg]
      · simp
      · rintro ⟨-, h4⟩
        rw [show j + 1 + 2 = j + 3 by ring, w2, w3] at h4; omega
    rw [e1]
    have hg := good_v h h' hh
    rw [Op_pos hg (by rw [show j + 1 + 2 = j + 3 by ring, w2, w3, h3, h'])]
    rw [w3]
    have e2 : Lw (j+1) (Function.update t (j+1) (t j + 1)) = U (j - 2 * t j - 1) := by
      unfold Lw; rw [show j+1+1 = j+2 by ring, w1, w3, if_pos h']; congr 1; omega
    have e3 : Function.update (Function.update t (j+1) (t j + 1)) (j+1+1) (t j + 1) = Function.update t (j+1) (t j + 1) := by
      rw [Function.update_eq_self_iff, w1, h']
    have e4 : Op j φ (Function.update (Function.update t (j+1) (t j + 1)) (j+1+1) (t j + 1 + 1)) = 0 := by
      apply Op_neg
      rintro ⟨-, h4⟩
      rw [Function.update_of_ne (a := j) (by omega), Function.update_of_ne (a := j) (by omega),
        show j + 1 + 1 = j + 2 by ring, Function.update_self] at h4
      omega
    rw [e2, e3, e4]
    have e5 := Op_v (φ := φ) h h'
    have := UV1 (j - 2 * t j - 1)
    rw [show j - 2 * t j - 1 + 1 = j - 2 * t j by omega] at this
    linear_combination (g (t (j+2)) * Lw j t * U (j - 2 * t j - 1)) * e5 + (g (t (j+2)) * Lw j t * (φ (Function.update t (j+1) (t j)) +
      V (j - 2 * t j) * φ (Function.update t (j+1) (t j + 1)))) * this

/-- `e_{j+1} e_j e_{j+1}` with a diagonal function of stage `j+2` inserted. -/
theorem Op_braid2 (j : ℕ) (φ : (ℕ → ℕ) → F) (g : ℕ → F) (t : ℕ → ℕ) (h : Good t) (h' : t (j+3) = t (j+1) + 1) :
    Op (j+1) (fun s => g (s (j+2)) * Op j (Op (j+1) φ) s) t =
      (if t (j+1) = t j then g (t (j+1) + 1) else g (t (j+1))) * Op (j+1) φ t := by
  have a := h.2 j
  have a1 : (t (j+2) = t (j+1) ∨ t (j+2) = t (j+1) + 1) ∧ 2 * t (j+1) ≤ j + 1 := h.2 (j+1)
  have a2 : (t (j+3) = t (j+2) ∨ t (j+3) = t (j+2) + 1) ∧ 2 * t (j+2) ≤ j + 2 := h.2 (j+2)
  rw [Op_pos h h', Op_pos h h']
  have w1 : ∀ a, Function.update t (j+1+1) a (j+1) = t (j+1) := fun a => Function.update_of_ne (by omega) _ _
  have w2 : ∀ a, Function.update t (j+1+1) a j = t j := fun a => Function.update_of_ne (by omega) _ _
  have w3 : ∀ a, Function.update t (j+1+1) a (j+2) = a := fun a => Function.update_self _ _ _
  rw [w3, w3]
  rcases a.1 with h3 | h3
  · -- first step up
    rw [if_pos h3]
    have e1 : g (t (j+1)) * Op j (Op (j+1) φ) (Function.update t (j+1+1) (t (j+1))) = 0 := by
      rw [Op_neg]
      · simp
      · rintro ⟨-, h4⟩
        rw [w3, w2] at h4; omega
    rw [e1]
    have hh : 2 * t (j+1) + 1 ≤ j + 1 := by omega
    have hg := good_v h h' hh
    rw [Op_pos hg (by rw [w3, w2, h3]), w2]
    have e2 : Lw j (Function.update t (j+1+1) (t (j+1) + 1)) = U (j - 2 * t j) := by
      unfold Lw; rw [w1, w2, if_pos h3]
    have e3 : Function.update (Function.update t (j+1+1) (t (j+1) + 1)) (j+1) (t j) = Function.update t (j+1+1) (t (j+1) + 1) := by
      rw [Function.update_eq_self_iff, w1, h3]
    have e4 : Op (j+1) φ (Function.update (Function.update t (j+1+1) (t (j+1) + 1)) (j+1) (t j + 1)) = 0 := by
      apply Op_neg
      rintro ⟨-, h4⟩
      rw [Function.update_self, Function.update_of_ne (by omega), Function.update_of_ne (by omega)] at h4
      have : t (j+1+2) = t (j+1) + 1 := h'
      omega
    rw [e2, e3, e4]
    have e5 := Op_v (φ := φ) h h'
    have := UV1 (j - 2 * t j)
    rw [show j - 2 * t j + 1 = j + 1 - 2 * t (j+1) by omega] at this
    linear_combination (g (t (j+1) + 1) * Lw (j+1) t * U (j - 2 * t j)) * e5 + (g (t (j+1) + 1) * Lw (j+1) t * (φ (Function.update t (j+1+1) (t (j+1))) +
      V (j + 1 - 2 * t (j+1)) * φ (Function.update t (j+1+1) (t (j+1) + 1)))) * this
  · rw [if_neg (by omega)]
    have e1 : g (t (j+1) + 1) * Op j (Op (j+1) φ) (Function.update t (j+1+1) (t (j+1) + 1)) = 0 := by
      rw [Op_neg]
      · simp
      · rintro ⟨-, h4⟩
        rw [w3, w2] at h4; omega
    rw [e1]
    have hg := good_p h h'
    rw [Op_pos hg (by rw [w3, w2, h3]), w2]
    have e2 : Lw j (Function.update t (j+1+1) (t (j+1))) = 1 := by
      unfold Lw; rw [w1, w2, if_neg (by omega)]
    have e3 : Function.update (Function.update t (j+1+1) (t (j+1))) (j+1) (t j + 1) = Function.update t (j+1+1) (t (j+1)) := by
      rw [Function.update_eq_self_iff, w1, h3]
    have e4 : Op (j+1) φ (Function.update (Function.update t (j+1+1) (t (j+1))) (j+1) (t j)) = 0 := by
      apply Op_neg
      rintro ⟨-, h4⟩
      rw [Function.update_self, Function.update_of_ne (by omega), Function.update_of_ne (by omega)] at h4
      have : t (j+1+2) = t (j+1) + 1 := h'
      omega
    rw [e2, e3, e4, Op_p h h']
    have := UV1 (j + 1 - 2 * t (j+1))
    rw [show j + 1 - 2 * t (j+1) + 1 = j - 2 * t j by have := good_u h (j+1); omega] at this
    linear_combination (g (t (j+1)) * Lw (j+1) t * (φ (Function.update t (j+1+1) (t (j+1))) +
      V (j + 1 - 2 * t (j+1)) * φ (Function.update t (j+1+1) (t (j+1) + 1)))) * this

end TLG

namespace TLG
open TemperleyLieb.Gram

/-- the operators as linear maps -/
noncomputable def OpL (j : ℕ) : Module.End F ((ℕ → ℕ) → F) where
  toFun := Op j
  map_add' φ ψ := by
    funext t; unfold Op; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' r φ := by
    funext t; unfold Op; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

@[simp] theorem OpL_apply (j : ℕ) (φ) : OpL j φ = Op j φ := rfl

theorem Op_bad {j : ℕ} {φ : (ℕ → ℕ) → F} {t : ℕ → ℕ} (h : ¬ Good t) : Op j φ t = 0 :=
  Op_neg (fun h' => h h'.1)

theorem Op_b1 (j : ℕ) (φ : (ℕ → ℕ) → F) : Op j (Op (j+1) (Op j φ)) = Op j φ := by
  funext t
  by_cases h : Good t ∧ t (j+2) = t j + 1
  · simpa using Op_braid1 j φ (fun _ => 1) t h.1 h.2
  · rw [Op_neg h, Op_neg h]

theorem Op_b2 (j : ℕ) (φ : (ℕ → ℕ) → F) : Op (j+1) (Op j (Op (j+1) φ)) = Op (j+1) φ := by
  funext t
  by_cases h : Good t ∧ t (j+3) = t (j+1) + 1
  · simpa using Op_braid2 j φ (fun _ => 1) t h.1 h.2
  · rw [Op_neg h, Op_neg h]

noncomputable instance tabDec (n : ℕ) (f : Fin (n/2+1)) : DecidableEq (Tab n f) := Classical.decEq _

section rep
variable {S : Type*} [CommRing S] [Algebra S F] {δ : S} (hδ : algebraMap S F δ = xF) {n : ℕ}

noncomputable def rho (n : ℕ) : TL S δ n →ₐ[S] Module.End F ((ℕ → ℕ) → F) :=
  RingQuot.liftAlgHom S ⟨FreeAlgebra.lift S (fun i : Fin (n-1) => OpL i.1), by
    intro x y h
    induction h with
    | sq i =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply]
      apply LinearMap.ext; intro φ
      simp only [Module.End.mul_apply, OpL_apply, LinearMap.smul_apply]
      rw [Op_sq, ← hδ, algebraMap_smul]
    | up i j h =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply]
      apply LinearMap.ext; intro φ
      simp only [Module.End.mul_apply, OpL_apply, h]
      exact Op_b1 _ _
    | down i j h =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply]
      apply LinearMap.ext; intro φ
      simp only [Module.End.mul_apply, OpL_apply, h]
      exact Op_b2 _ _
    | far i j h =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply]
      apply LinearMap.ext; intro φ
      simp only [Module.End.mul_apply, OpL_apply]
      rcases h with h | h
      · exact Op_far _ _ h _
      · exact (Op_far _ _ h _).symm⟩

theorem rho_e (j : ℕ) (hj : j + 1 < n) (φ) : rho hδ n (e S δ n (j+1)) φ = Op j φ := by
  unfold e rho
  rw [dif_pos (by omega), RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
  simp

theorem rho_mul (a b : TL S δ n) (φ) : rho hδ n (a * b) φ = rho hδ n a (rho hδ n b φ) := by
  rw [map_mul]; rfl

/-! ### tableaux as infinite paths -/
def path {f : Fin (n/2+1)} (t : Tab n f) (k : ℕ) : ℕ := cups t (min k n)

theorem path_of_le {f : Fin (n/2+1)} (t : Tab n f) {k : ℕ} (h : k ≤ n) : path t k = cups t k := by
  unfold path; rw [min_eq_left h]

theorem path_ge {f : Fin (n/2+1)} (t : Tab n f) {k : ℕ} (h : n ≤ k) : path t k = f := by
  unfold path; rw [min_eq_right h]; unfold cups; rw [dif_pos le_rfl]
  have := t.2.2.1
  exact congrArg Fin.val this

theorem path_good {f : Fin (n/2+1)} (t : Tab n f) : Good (path t) := by
  constructor
  · rw [path_of_le t (Nat.zero_le _)]; unfold cups; rw [dif_pos (Nat.zero_le _)]
    exact congrArg Fin.val t.2.1
  · intro k
    have h0 : ∀ k : ℕ, k < n → (cups t (k+1) = cups t k ∨ cups t (k+1) = cups t k + 1) ∧ 2 * cups t (k+1) ≤ k + 1 := by
      intro k h
      have := t.2.2.2 ⟨k, h⟩
      unfold cups
      rw [dif_pos (by omega), dif_pos (by omega)]
      refine ⟨?_, this.2⟩
      rcases this.1 with h | h
      · left; exact congrArg Fin.val h
      · right; exact h
    have h00 : cups t 0 = 0 := by
      unfold cups; rw [dif_pos (Nat.zero_le _)]
      exact congrArg Fin.val t.2.1
    have h1 : ∀ k : ℕ, k ≤ n → 2 * cups t k ≤ k := by
      intro k h
      cases k with
      | zero => rw [h00]
      | succ k => exact (h0 k (by omega)).2
    constructor
    · by_cases h : k < n
      · rw [path_of_le t (by omega), path_of_le t (by omega)]; exact (h0 k h).1
      · left; rw [path_ge t (by omega), path_ge t (by omega)]
    · by_cases h : k ≤ n
      · rw [path_of_le t h]; exact h1 k h
      · rw [path_ge t (by omega)]; have := f.2; omega

theorem path_inj {f : Fin (n/2+1)} {t s : Tab n f} (h : path t = path s) : t = s := by
  apply Subtype.ext
  funext k
  have := congrFun h k.1
  rw [path_of_le t (by omega), path_of_le s (by omega)] at this
  unfold cups at this
  rw [dif_pos (by omega), dif_pos (by omega)] at this
  exact Fin.ext this

theorem path_surj {f : Fin (n/2+1)} (q : ℕ → ℕ) (h : Good q) (hc : ∀ k, n ≤ k → q k = f) :
    ∃ t : Tab n f, path t = q := by
  have hle : ∀ k, k ≤ n → q k < n/2+1 := by
    intro k hk; have := (h.2 k).2; omega
  refine ⟨⟨fun k => ⟨q k.1, hle _ (by omega)⟩, ?_, ?_, ?_⟩, ?_⟩
  · exact Fin.ext h.1
  · exact Fin.ext (hc n le_rfl)
  · intro k
    have h1 := h.2 k.1
    have h2 := h.2 (k.1+1)
    refine ⟨?_, by simpa using h2.2⟩
    rcases h1.1 with h1 | h1
    · left; exact Fin.ext (by simpa using h1)
    · right; simpa using h1
  · funext k
    unfold path cups
    rw [dif_pos (by omega)]
    by_cases hk : k ≤ n
    · simp [min_eq_left hk]
    · simp only [min_eq_right (show n ≤ k by omega)]
      rw [hc n le_rfl, hc k (by omega)]

theorem le_iff_path {f : Fin (n/2+1)} (t s : Tab n f) : t ≤ s ↔ ∀ k, path t k ≤ path s k := by
  constructor
  · intro h k
    have := h (⟨min k n, by omega⟩ : Fin (n+1))
    unfold path cups
    rw [dif_pos (by omega), dif_pos (by omega)]
    exact this
  · intro h k
    have := h k.1
    rw [path_of_le t (by omega), path_of_le s (by omega)] at this
    unfold cups at this
    rw [dif_pos (by omega), dif_pos (by omega)] at this
    exact this

open Classical in
noncomputable def ind (q : ℕ → ℕ) : (ℕ → ℕ) → F := fun u => if u = q then 1 else 0

theorem Op_local {f : Fin (n/2+1)} (j : ℕ) (hj : j + 1 < n) (φ ψ : (ℕ → ℕ) → F)
    (h : ∀ s : Tab n f, φ (path s) = ψ (path s)) (t : Tab n f) : Op j φ (path t) = Op j ψ (path t) := by
  by_cases hw : Good (path t) ∧ path t (j+2) = path t j + 1
  · obtain ⟨hg, hw⟩ := hw
    have key : ∀ a, Good (Function.update (path t) (j+1) a) →
        φ (Function.update (path t) (j+1) a) = ψ (Function.update (path t) (j+1) a) := by
      intro a ha
      obtain ⟨s, hs⟩ := path_surj (f := f) _ ha (fun k hk => by
        rw [Function.update_of_ne (by omega)]; exact path_ge t hk)
      rw [← hs]; exact h s
    rw [Op_pos hg hw, Op_pos hg hw, key _ (good_p hg hw)]
    by_cases h1 : 2 * path t j + 1 ≤ j
    · rw [key _ (good_v hg hw h1)]
    · rw [show j - 2 * path t j = 0 by omega, V0]; simp
  · rw [Op_neg hw, Op_neg hw]

theorem rho_local {f : Fin (n/2+1)} (a : TL S δ n) : ∀ (φ ψ : (ℕ → ℕ) → F)
    (_ : ∀ s : Tab n f, φ (path s) = ψ (path s)) (t : Tab n f),
    rho hδ n a φ (path t) = rho hδ n a ψ (path t) := by
  induction a using TL_induction with
  | h1 => intro φ ψ h t; simpa using h t
  | he i h1 h2 =>
    intro φ ψ h t
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i-1, by omega⟩
    rw [rho_e hδ j h2, rho_e hδ j h2]; exact Op_local j h2 φ ψ h t
  | hadd a b ha hb =>
    intro φ ψ h t
    simp only [map_add, LinearMap.add_apply, Pi.add_apply]; rw [ha φ ψ h, hb φ ψ h]
  | hmul a b ha hb =>
    intro φ ψ h t
    rw [rho_mul, rho_mul]; exact ha _ _ (fun s => hb φ ψ h s) t
  | hsmul s a ha =>
    intro φ ψ h t
    simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply]; rw [ha φ ψ h]

theorem rho_expand {f : Fin (n/2+1)} (a : TL S δ n) (φ : (ℕ → ℕ) → F) (t : Tab n f) :
    rho hδ n a φ (path t) = ∑ s : Tab n f, rho hδ n a (ind (path s)) (path t) * φ (path s) := by
  classical
  rw [rho_local hδ a φ (∑ s : Tab n f, φ (path s) • ind (path s)) _ t]
  · rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  · intro s
    rw [Finset.sum_apply, Finset.sum_eq_single s]
    · simp [ind]
    · intro b _ hb
      have : path s ≠ path b := fun h => hb (path_inj h).symm
      simp [ind, this]
    · simp

/-- the matrix representation on tableaux of shape `f` -/
noncomputable def Mr (f : Fin (n/2+1)) : TL S δ n →ₐ[S] Matrix (Tab n f) (Tab n f) F :=
  AlgHom.ofLinearMap
    { toFun := fun a => Matrix.of fun t s => rho hδ n a (ind (path s)) (path t)
      map_add' := fun a b => by ext t s; simp
      map_smul' := fun r a => by ext t s; simp }
    (by
      ext t s
      by_cases h : t = s
      · subst h; simp [ind]
      · have : path t ≠ path s := fun h' => h (path_inj h')
        simp [ind, this, h])
    (by
      intro a b
      ext t s
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Matrix.mul_apply]
      rw [rho_mul, rho_expand hδ a])

theorem Mr_apply (f : Fin (n/2+1)) (a : TL S δ n) (t s : Tab n f) :
    Mr hδ f a t s = rho hδ n a (ind (path s)) (path t) := rfl

theorem rho_Mr {f : Fin (n/2+1)} (a : TL S δ n) (φ : (ℕ → ℕ) → F) (t : Tab n f) :
    rho hδ n a φ (path t) = ∑ s : Tab n f, Mr hδ f a t s * φ (path s) := rho_expand hδ a φ t

/-- diagonal elements -/
theorem Mr_diag {f : Fin (n/2+1)} (a : TL S δ n) (c : (ℕ → ℕ) → F)
    (h : ∀ φ t, Good t → rho hδ n a φ t = c t * φ t) :
    Mr hδ f a = Matrix.diagonal (fun t => c (path t)) := by
  ext t s
  rw [Mr_apply, h _ _ (path_good t)]
  by_cases h : t = s
  · subst h; simp [ind]
  · have : path t ≠ path s := fun h' => h (path_inj h')
    simp [ind, this, h]

/-! ### weights of the invariant form -/
noncomputable def gw (t : ℕ → ℕ) (k : ℕ) : F :=
  if t (k+1) = t k + 1 then P (k - 2 * t k + 1) / P (k - 2 * t k) else 1

noncomputable def gam (n : ℕ) (t : ℕ → ℕ) : F := ∏ k ∈ Finset.range n, gw t k

theorem gw_ne {t : ℕ → ℕ} (h : Good t) (k : ℕ) : gw t k ≠ 0 := by
  unfold gw; split_ifs with h1
  · have := good_u h (k+1)
    exact div_ne_zero (P_ne _ (by omega)) (P_ne _ (by omega))
  · exact one_ne_zero

theorem gam_ne {t : ℕ → ℕ} (h : Good t) : gam n t ≠ 0 :=
  Finset.prod_ne_zero_iff.2 (fun k _ => gw_ne h k)

theorem gam_ratio {t : ℕ → ℕ} {j : ℕ} (hj : j + 1 < n) (h' : t (j+2) = t j + 1) (h1 : 2 * t j + 1 ≤ j) :
    gam n (Function.update t (j+1) (t j)) = U (j - 2 * t j) * V (j - 2 * t j) * gam n (Function.update t (j+1) (t j + 1)) := by
  unfold gam
  have hm : ∀ t : ℕ → ℕ, ∏ k ∈ Finset.range n, gw t k = gw t j * (gw t (j+1) *
      ∏ k ∈ ((Finset.range n).erase j).erase (j+1), gw t k) := by
    intro t
    rw [Finset.mul_prod_erase _ _ (by simp; omega), Finset.mul_prod_erase _ _ (by simp; omega)]
  rw [hm, hm (Function.update t (j+1) (t j + 1))]
  have e0 : ∀ a, ∏ k ∈ ((Finset.range n).erase j).erase (j+1), gw (Function.update t (j+1) a) k =
      ∏ k ∈ ((Finset.range n).erase j).erase (j+1), gw t k := by
    intro a
    refine Finset.prod_congr rfl (fun k hk => ?_)
    simp only [Finset.mem_erase] at hk
    unfold gw
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  rw [e0, e0]
  have u : ∀ a, Function.update t (j+1) a j = t j := fun a => Function.update_of_ne (by omega) _ _
  have u2 : ∀ a, Function.update t (j+1) a (j+1+1) = t j + 1 := fun a => by
    rw [Function.update_of_ne (by omega)]; exact h'
  have a1 := P_ne (j - 2 * t j) (by omega)
  have a2 := P_ne (j - 2 * t j + 1) (by omega)
  have g1 : gw (Function.update t (j+1) (t j)) j = 1 := by
    unfold gw; rw [Function.update_self, u, if_neg (by omega)]
  have g2 : gw (Function.update t (j+1) (t j)) (j+1) = P (j - 2 * t j + 2) / P (j - 2 * t j + 1) := by
    unfold gw; rw [Function.update_self, u2, if_pos rfl, show j + 1 - 2 * t j = j - 2 * t j + 1 by omega]
  have g3 : gw (Function.update t (j+1) (t j + 1)) j = P (j - 2 * t j + 1) / P (j - 2 * t j) := by
    unfold gw; rw [Function.update_self, u, if_pos rfl]
  have g4 : gw (Function.update t (j+1) (t j + 1)) (j+1) = 1 := by
    unfold gw; rw [Function.update_self, u2, if_neg (by omega)]
  rw [g1, g2, g3, g4]
  unfold U V; field_simp

theorem Mr_e {f : Fin (n/2+1)} (j : ℕ) (hj : j + 1 < n) (t s : Tab n f) :
    Mr hδ f (e S δ n (j+1)) t s = Op j (ind (path s)) (path t) := by
  rw [Mr_apply, rho_e hδ j hj]

theorem Op_ind_ne {j : ℕ} {t s : ℕ → ℕ} (h : Op j (ind s) t ≠ 0) :
    Good t ∧ t (j+2) = t j + 1 ∧
      (s = Function.update t (j+1) (t j) ∨ (s = Function.update t (j+1) (t j + 1) ∧ 2 * t j + 1 ≤ j)) := by
  by_cases hw : Good t ∧ t (j+2) = t j + 1
  · refine ⟨hw.1, hw.2, ?_⟩
    rw [Op_pos hw.1 hw.2] at h
    by_contra h'
    push Not at h'
    apply h
    have : ind s (Function.update t (j+1) (t j)) = 0 := if_neg (fun h => h'.1 h.symm)
    rw [this]
    by_cases h1 : 2 * t j + 1 ≤ j
    · have : ind s (Function.update t (j+1) (t j + 1)) = 0 :=
        if_neg (fun h => absurd (h'.2 h.symm) (by omega))
      rw [this]; simp
    · rw [show j - 2 * t j = 0 by omega, V0]; simp
  · exact absurd (Op_neg hw) h

theorem ind_self (t : ℕ → ℕ) : ind t t = 1 := if_pos rfl
theorem ind_ne {t s : ℕ → ℕ} (h : s ≠ t) : ind t s = 0 := if_neg h

/-- entries between the two members of a block -/
theorem Op_pv {j : ℕ} {t : ℕ → ℕ} (h : Good t) (h' : t (j+2) = t j + 1) :
    Op j (ind (Function.update t (j+1) (t j + 1))) (Function.update t (j+1) (t j)) = U (j - 2 * t j) * V (j - 2 * t j) := by
  rw [Op_p h h', ind_self, ind_ne]
  · ring
  · intro h; have := congrFun h (j+1); simp at this

theorem Op_vp {j : ℕ} {t : ℕ → ℕ} (h : Good t) (h' : t (j+2) = t j + 1) (h1 : 2 * t j + 1 ≤ j) :
    Op j (ind (Function.update t (j+1) (t j))) (Function.update t (j+1) (t j + 1)) = 1 := by
  rw [Op_pos (good_v h h' h1) (by simp [h'])]
  have : ind (Function.update t (j+1) (t j)) (Function.update t (j+1) (t j + 1)) = 0 := by
    apply ind_ne; intro h; have := congrFun h (j+1); simp at this
  simp [Lw, this, ind_self]

theorem Op_pp {j : ℕ} {t : ℕ → ℕ} (h : Good t) (h' : t (j+2) = t j + 1) :
    Op j (ind (Function.update t (j+1) (t j))) (Function.update t (j+1) (t j)) = U (j - 2 * t j) := by
  rw [Op_p h h', ind_self, ind_ne]
  · ring
  · intro h; have := congrFun h (j+1); simp at this

theorem Op_vv {j : ℕ} {t : ℕ → ℕ} (h : Good t) (h' : t (j+2) = t j + 1) (h1 : 2 * t j + 1 ≤ j) :
    Op j (ind (Function.update t (j+1) (t j + 1))) (Function.update t (j+1) (t j + 1)) = V (j - 2 * t j) := by
  rw [Op_pos (good_v h h' h1) (by simp [h'])]
  have : ind (Function.update t (j+1) (t j + 1)) (Function.update t (j+1) (t j)) = 0 := by
    apply ind_ne; intro h; have := congrFun h (j+1); simp at this
  simp [Lw, this, ind_self]

theorem Op_adj {j : ℕ} (hj : j + 1 < n) {t s : ℕ → ℕ} (h : Op j (ind s) t ≠ 0) :
    Op j (ind t) s * gam n t = Op j (ind s) t * gam n s := by
  obtain ⟨hg, hw, hs⟩ := Op_ind_ne h
  have ht : t = Function.update t (j+1) (t j) ∨ (t = Function.update t (j+1) (t j + 1) ∧ 2 * t j + 1 ≤ j) := by
    have a := hg.2 j
    have a2 := good_u hg (j+1)
    rcases a.1 with h | h
    · left; rw [eq_comm, Function.update_eq_self_iff]; exact h.symm
    · right; refine ⟨?_, by omega⟩; rw [eq_comm, Function.update_eq_self_iff]; exact h.symm
  rcases hs with hs | ⟨hs, h1⟩ <;> rcases ht with ht | ⟨ht, h2⟩
  · rw [hs, ← ht]
  · have r := gam_ratio hj hw h2
    have a := Op_pv hg hw
    have b := Op_vp hg hw h2
    rw [← ht] at r a b
    rw [← hs] at r a b
    rw [a, b, r]; ring
  · have r := gam_ratio hj hw h1
    have a := Op_pv hg hw
    have b := Op_vp hg hw h1
    rw [← ht] at r a b
    rw [← hs] at r a b
    rw [a, b, r]; ring
  · rw [hs, ← ht]

theorem Mr_adj {f : Fin (n/2+1)} (a : TL S δ n) : ∀ t s : Tab n f,
    Mr hδ f (st S δ n a) s t * gam n (path t) = Mr hδ f a t s * gam n (path s) := by
  classical
  induction a using TL_induction with
  | h1 =>
    intro t s; rw [st_one, map_one]
    by_cases h : t = s
    · subst h; rfl
    · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne (Ne.symm h)]; simp
  | he i h1 h2 =>
    intro t s
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i-1, by omega⟩
    rw [st_e, Mr_e hδ j h2, Mr_e hδ j h2]
    by_cases h : Op j (ind (path s)) (path t) = 0
    · by_cases h' : Op j (ind (path t)) (path s) = 0
      · rw [h, h']; simp
      · exact (Op_adj h2 h').symm
    · exact Op_adj h2 h
  | hadd a b ha hb =>
    intro t s; simp only [map_add, Matrix.add_apply, add_mul, ha t s, hb t s]
  | hmul a b ha hb =>
    intro t s
    rw [st_mul, map_mul, map_mul, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [mul_assoc, ha t u, mul_assoc, ← hb u s]; ring
  | hsmul r a ha =>
    intro t s
    rw [map_smul, map_smul, map_smul, Matrix.smul_apply, Matrix.smul_apply, smul_mul_assoc,
      smul_mul_assoc, ha t s]

end rep
end TLG

namespace TLG
open TemperleyLieb.Gram

theorem JM_zero (S : Type*) [CommRing S] (δ : S) (n : ℕ) : JM S δ n 0 = 0 := by
  unfold JM; rw [Nat.strongRecOn_eq]; simp
theorem JM_one (S : Type*) [CommRing S] (δ : S) (n : ℕ) : JM S δ n 1 = 0 := by
  unfold JM; rw [Nat.strongRecOn_eq]; simp
theorem JM_two (S : Type*) [CommRing S] (δ : S) (n : ℕ) : JM S δ n 2 = e S δ n 1 := by
  unfold JM; rw [Nat.strongRecOn_eq]; simp
theorem JM_rec (S : Type*) [CommRing S] (δ : S) (n j : ℕ) : JM S δ n (j+3) =
    -(e S δ n (j+2) * JM S δ n (j+2)) - JM S δ n (j+2) * e S δ n (j+2) +
        e S δ n (j+2) * e S δ n (j+1) * JM S δ n (j+2) * e S δ n (j+2) -
        zJM S δ n (j+1) - e S δ n (j+2) * zJM S δ n j := by
  conv_lhs => unfold JM
  rw [Nat.strongRecOn_eq, dif_neg (by omega), dif_neg (by omega)]
  rfl

theorem zJM_zero (S : Type*) [CommRing S] (δ : S) (n : ℕ) : zJM S δ n 0 = 0 := by
  simp [zJM, JM_zero]
theorem zJM_succ (S : Type*) [CommRing S] (δ : S) (n k : ℕ) :
    zJM S δ n (k+1) = JM S δ n (k+1) + δ • zJM S δ n k := by
  unfold zJM
  rw [Finset.sum_range_succ', add_comm, Finset.smul_sum]
  congr 1
  · simp
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [smul_smul, pow_succ', show k + 1 - (i+1) = k - i by omega]

theorem Op_congr {j : ℕ} {φ ψ : (ℕ → ℕ) → F} (h : ∀ s, Good s → φ s = ψ s) : Op j φ = Op j ψ := by
  funext t
  by_cases hw : Good t ∧ t (j+2) = t j + 1
  · obtain ⟨hg, hw⟩ := hw
    rw [Op_pos hg hw, Op_pos hg hw, h _ (good_p hg hw)]
    by_cases h1 : 2 * t j + 1 ≤ j
    · rw [h _ (good_v hg hw h1)]
    · rw [show j - 2 * t j = 0 by omega, V0]; simp
  · rw [Op_neg hw, Op_neg hw]

theorem Op_stage {j k : ℕ} (hk : k ≠ j + 1) (g : ℕ → F) (φ : (ℕ → ℕ) → F) :
    Op j (fun s => g (s k) * φ s) = fun t => g (t k) * Op j φ t := by
  funext t
  by_cases hw : Good t ∧ t (j+2) = t j + 1
  · rw [Op_pos hw.1 hw.2, Op_pos hw.1 hw.2, Function.update_of_ne hk, Function.update_of_ne hk]; ring
  · rw [Op_neg hw, Op_neg hw]; simp

/-- the JM content of a path -/
noncomputable def ct : ℕ → (ℕ → ℕ) → F
  | 0, _ => 0
  | k+1, t => ze (k+1) (t (k+1)) - xF * ze k (t k)

theorem ze0 : ze 0 0 = 0 := by simp [ze, P0]
theorem ze10 (k : ℕ) : ze k 0 = 0 := by simp [ze, P0]

section
variable {S : Type*} [CommRing S] [Algebra S F] {δ : S} (hδ : algebraMap S F δ = xF) {n : ℕ}

theorem zJM_of_JM (k : ℕ) (h : ∀ i ≤ k, ∀ φ t, Good t → rho hδ n (JM S δ n i) φ t = ct i t * φ t) :
    ∀ φ t, Good t → rho hδ n (zJM S δ n k) φ t = ze k (t k) * φ t := by
  induction k with
  | zero => intro φ t ht; rw [zJM_zero, ht.1, ze0]; simp
  | succ k ih =>
    intro φ t ht
    rw [zJM_succ, map_add, map_smul, LinearMap.add_apply, Pi.add_apply, h (k+1) le_rfl φ t ht,
      LinearMap.smul_apply, Pi.smul_apply, ih (fun i hi => h i (by omega)) φ t ht, Algebra.smul_def, hδ]
    simp only [ct]; ring

theorem JM_step (j : ℕ) (hj : j + 3 ≤ n)
    (h : ∀ i ≤ j+2, ∀ φ t, Good t → rho hδ n (JM S δ n i) φ t = ct i t * φ t) (φ t) (ht : Good t) :
    rho hδ n (JM S δ n (j+3)) φ t = ct (j+3) t * φ t := by
  have z1 := zJM_of_JM hδ (n := n) (j+1) (fun i hi => h i (by omega))
  have z0 := zJM_of_JM hδ (n := n) j (fun i hi => h i (by omega))
  have T := h (j+2) le_rfl
  have a0 : (t (j+1) = t j ∨ t (j+1) = t j + 1) ∧ 2 * t j ≤ j := ht.2 j
  have a1 : (t (j+2) = t (j+1) ∨ t (j+2) = t (j+1) + 1) ∧ 2 * t (j+1) ≤ j + 1 := ht.2 (j+1)
  have a2 : (t (j+3) = t (j+2) ∨ t (j+3) = t (j+2) + 1) ∧ 2 * t (j+2) ≤ j + 2 := ht.2 (j+2)
  have a3 := good_u ht (j+3)
  -- the four operator terms
  have o1 : rho hδ n (e S δ n (j+2) * JM S δ n (j+2)) φ = Op (j+1) (fun s => ct (j+2) s * φ s) := by
    rw [rho_mul, rho_e hδ (j+1) (by omega)]
    exact Op_congr (fun s hs => T φ s hs)
  have o2 : rho hδ n (JM S δ n (j+2) * e S δ n (j+2)) φ t = ct (j+2) t * Op (j+1) φ t := by
    rw [rho_mul, T _ t ht, rho_e hδ (j+1) (by omega)]
  have o4 : rho hδ n (e S δ n (j+2) * zJM S δ n j) φ t = ze j (t j) * Op (j+1) φ t := by
    rw [rho_mul, rho_e hδ (j+1) (by omega), Op_congr (fun s hs => z0 φ s hs), Op_stage (by omega) (ze j)]
  have o3 : rho hδ n (e S δ n (j+2) * e S δ n (j+1) * JM S δ n (j+2) * e S δ n (j+2)) φ =
      Op (j+1) (fun s => ze (j+2) (s (j+2)) * Op j (Op (j+1) φ) s) -
        xF • Op (j+1) (Op j (Op (j+1) (fun s => ze (j+1) (s (j+1)) * φ s))) := by
    rw [rho_mul, rho_mul, rho_mul, rho_e hδ (j+1) (by omega), rho_e hδ (j+1) (by omega), rho_e hδ j (by omega)]
    have e1 : Op j (rho hδ n (JM S δ n (j+2)) (Op (j+1) φ)) =
        (fun s => ze (j+2) (s (j+2)) * Op j (Op (j+1) φ) s) -
          xF • Op j (Op (j+1) (fun s => ze (j+1) (s (j+1)) * φ s)) := by
      rw [Op_congr (fun s hs => T (Op (j+1) φ) s hs), Op_stage (by omega) (ze (j+1))]
      have : (fun s => ct (j+2) s * Op (j+1) φ s) =
          (fun s => ze (j+2) (s (j+2)) * Op (j+1) φ s) - xF • (fun s => ze (j+1) (s (j+1)) * Op (j+1) φ s) := by
        funext s; simp only [ct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [this, ← OpL_apply, map_sub, map_smul, OpL_apply, OpL_apply, Op_stage (by omega) (ze (j+2))]
    rw [e1, ← OpL_apply (j+1), map_sub, map_smul]; rfl
  have key : rho hδ n (JM S δ n (j+3)) φ t = -Op (j+1) (fun s => ct (j+2) s * φ s) t - ct (j+2) t * Op (j+1) φ t
      + (Op (j+1) (fun s => ze (j+2) (s (j+2)) * Op j (Op (j+1) φ) s) t -
        xF * Op (j+1) (fun s => ze (j+1) (s (j+1)) * φ s) t) - ze (j+1) (t (j+1)) * φ t
      - ze j (t j) * Op (j+1) φ t := by
    rw [JM_rec, map_sub, map_sub, map_add, map_sub, map_neg]
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.neg_apply, Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
    rw [o1, o2, o3, o4, z1 φ t ht, Op_b2]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [key]
  clear key o1 o2 o3 o4 T z0 z1 h
  set c := t (j+1) with hc
  by_cases hw : t (j+3) = c + 1
  · rw [Op_braid2 j φ (ze (j+2)) t ht hw, Op_stage (by omega) (ze (j+1))]
    have hOp : ∀ ψ : (ℕ → ℕ) → F, Op (j+1) ψ t = Lw (j+1) t * (ψ (Function.update t (j+2) c) +
      V (j + 1 - 2 * c) * ψ (Function.update t (j+2) (c + 1))) := fun ψ => Op_pos ht hw
    have c1 : ct (j+2) (Function.update t (j+2) c) = ze (j+2) c - xF * ze (j+1) c := by
      simp only [ct]; rw [Function.update_self, Function.update_of_ne (by omega)]
    have c2 : ct (j+2) (Function.update t (j+2) (c+1)) = ze (j+2) (c+1) - xF * ze (j+1) c := by
      simp only [ct]; rw [Function.update_self, Function.update_of_ne (by omega)]
    have I2 : ze (j+2) (c+1) - ze (j+2) c = P (j + 1 - 2 * c + 1) := by
      have := P_id c (j + 1 - 2 * c + 1)
      rw [← this]; unfold ze
      rw [show j + 2 - (c+1) + 1 = c + (j+1-2*c+1) by omega, show j + 2 - c + 1 = c + (j+1-2*c+1) + 1 by omega]
    have I1 : (if c = t j then ze (j+2) (c+1) else ze (j+2) c) =
        ze (j+2) c + ze (j+2) (c+1) - xF * ze (j+1) c + ze j (t j) := by
      split_ifs with h0
      · have := ze_rec j c (by omega)
        rw [← h0]; linear_combination -this
      · obtain h1 : c = t j + 1 := by omega
        have hh : ze (j+2) (c+1) - xF * ze (j+1) c + ze j (t j) = 0 := by
          rw [h1]; unfold ze
          rw [show j + 2 - (t j + 1 + 1) + 1 = j - t j + 1 by omega, show j + 1 - (t j + 1) + 1 = j - t j + 1 by omega,
            show t j + 1 + 1 = t j + 2 by ring, Prec]
          ring
        linear_combination -hh
    beta_reduce
    rw [I1, hOp φ, hOp (fun s => ct (j+2) s * φ s), c1, c2]
    have hct : ct (j+3) t = ze (j+3) (c+1) - xF * ze (j+2) (t (j+2)) := by simp only [ct]; rw [hw]
    have hct2 : ct (j+2) t = ze (j+2) (t (j+2)) - xF * ze (j+1) c := by simp only [ct]; rw [← hc]
    rw [hct, hct2]
    have hU : U (j + 1 - 2 * c) * P (j + 1 - 2 * c + 1) = P (j + 1 - 2 * c + 2) := by
      have := P_ne (j + 1 - 2 * c + 1) (by omega)
      unfold U; field_simp
    have hV : V (j + 1 - 2 * c) * P (j + 1 - 2 * c + 1) = P (j + 1 - 2 * c) := by
      have := P_ne (j + 1 - 2 * c + 1) (by omega)
      unfold V; field_simp
    rcases a1.1 with h2 | h2
    · have hL : Lw (j+1) t = U (j + 1 - 2 * c) := by unfold Lw; exact if_pos h2
      have hu : Function.update t (j+2) c = t := by rw [Function.update_eq_self_iff]; exact h2.symm
      have I3 : ze (j+3) (c+1) - xF * ze (j+2) c = P (j + 1 - 2 * c + 2) - ze (j+1) c := by
        rcases Nat.eq_zero_or_pos c with h0 | h0
        · rw [h0]; simp only [ze, P0, P1, zero_add]; 
          rw [show j + 3 - 1 + 1 = j + 1 - 2 * 0 + 2 by omega]; ring
        · obtain ⟨b, hb⟩ : ∃ b, c = b + 1 := ⟨c - 1, by omega⟩
          have := P_id b (j + 1 - 2 * c + 2)
          rw [← this]; unfold ze
          rw [hb, show j + 3 - (b+1+1) + 1 = b + (j+1-2*(b+1)+2) + 1 by omega,
            show j + 2 - (b+1) + 1 = b + (j+1-2*(b+1)+2) + 1 by omega,
            show j + 1 - (b+1) + 1 = b + (j+1-2*(b+1)+2) by omega, show b + 1 + 1 = b + 2 by ring, Prec]
          ring
      rw [hL, h2, hu, I3]
      linear_combination (φ t) * hU + (U (j+1-2*c) * φ t) * I2
    · have hL : Lw (j+1) t = 1 := by unfold Lw; exact if_neg (by show ¬ t (j+2) = c; omega)
      have hu : Function.update t (j+2) (c+1) = t := by rw [Function.update_eq_self_iff]; exact h2.symm
      have I4 : ze (j+3) (c+1) - xF * ze (j+2) (c+1) = - P (j + 1 - 2 * c) - ze (j+1) c := by
        have := P_id c (j + 1 - 2 * c)
        rw [← this]; unfold ze
        rw [show j + 3 - (c+1) + 1 = c + (j+1-2*c) + 2 by omega,
            show j + 2 - (c+1) + 1 = c + (j+1-2*c) + 1 by omega,
            show j + 1 - c + 1 = c + (j+1-2*c) + 1 by omega, Prec]
        ring
      rw [hL, h2, hu, I4]
      linear_combination (-φ t) * hV - (V (j+1-2*c) * φ t) * I2
  · have hz : ∀ ψ : (ℕ → ℕ) → F, Op (j+1) ψ t = 0 := fun ψ => Op_neg (fun h => hw h.2)
    rw [hz, hz, hz, hz]
    have hct : ct (j+3) t = ze (j+3) (t (j+3)) - xF * ze (j+2) (t (j+2)) := by simp only [ct]
    have : ct (j+3) t = - ze (j+1) c := by
      rw [hct]
      rcases a2.1 with h3 | h3
      · have h2 : t (j+2) = c := by omega
        rw [h3, h2]; exact ze_rec (j+1) c (by omega)
      · have h2 : t (j+2) = c + 1 := by omega
        rw [h3, h2]; unfold ze
        rw [show j + 3 - (c+1+1) + 1 = j + 2 - c by omega, show j + 2 - (c+1) + 1 = j + 2 - c by omega,
          show j + 1 - c + 1 = j + 2 - c by omega, show c + 1 + 1 = c + 2 by ring, Prec]
        ring
    rw [this]; ring

theorem JM_diag (k : ℕ) (hk : k ≤ n) (φ t) (ht : Good t) :
    rho hδ n (JM S δ n k) φ t = ct k t * φ t := by
  induction k using Nat.strong_induction_on generalizing φ t with
  | _ k ih =>
  match k, hk, ih with
  | 0, _, _ => rw [JM_zero]; simp [ct]
  | 1, _, _ =>
    have := ht.2 0
    have h1 : t 1 = 0 := by have := good_u ht 1; omega
    rw [JM_one]; simp [ct, h1, ht.1, ze10]
  | 2, hk, _ =>
    rw [JM_two, rho_e hδ 0 (by omega)]
    have h1 : t 1 = 0 := by have := good_u ht 1; omega
    have h2 := good_u ht 2
    have hx : P 2 = xF := by rw [Prec, P1, P0]; ring
    by_cases h : t 2 = 1
    · rw [Op_pos ht (by rw [ht.1]; exact h)]
      have hu : Function.update t (0+1) (t 0) = t := by rw [Function.update_eq_self_iff, ht.1]; exact h1.symm
      have hL : Lw 0 t = xF := by
        unfold Lw; rw [if_pos (by rw [ht.1]; exact h1), ht.1]; unfold U; rw [P1, hx]; simp
      rw [hu, hL, ht.1]
      simp only [ct]
      rw [h, h1, ze10]
      simp [V0, ze, P1, hx]
    · have h : t 2 = 0 := by omega
      rw [Op_neg (by rw [ht.1]; rintro ⟨-, h'⟩; exact absurd (h.symm.trans h') (by omega))]
      simp only [ct]; rw [h, h1, ze10, ze10]; simp
  | j+3, hk, ih =>
    exact JM_step hδ j hk (fun i hi φ t ht => ih i (by omega) (by omega) φ t ht) φ t ht

theorem zJM_diag (k : ℕ) (hk : k ≤ n) (φ t) (ht : Good t) :
    rho hδ n (zJM S δ n k) φ t = ze k (t k) * φ t :=
  zJM_of_JM hδ k (fun i hi => JM_diag hδ i (by omega)) φ t ht

theorem Mr_JM {f : Fin (n/2+1)} (k : ℕ) (hk : k ≤ n) :
    Mr hδ f (JM S δ n k) = Matrix.diagonal (fun t => ct k (path t)) :=
  Mr_diag hδ _ _ (fun φ t ht => JM_diag hδ k hk φ t ht)

theorem Mr_zJM {f : Fin (n/2+1)} (k : ℕ) (hk : k ≤ n) :
    Mr hδ f (zJM S δ n k) = Matrix.diagonal (fun t => ze k (path t k)) :=
  Mr_diag hδ _ (fun t => ze k (t k)) (fun φ t ht => zJM_diag hδ k hk φ t ht)

end
end TLG

namespace TLG
open TemperleyLieb.Gram

/-- word of a path -/
noncomputable def stp (S : Type*) [CommRing S] (δ : S) (n : ℕ) (t : ℕ → ℕ) (k : ℕ) : TL S δ n :=
  if t (k+1) = t k + 1 then E S δ n (2 * t (k+1)) (k+1) else 1
noncomputable def Vs (S : Type*) [CommRing S] (δ : S) (n : ℕ) (t : ℕ → ℕ) : ℕ → TL S δ n
  | 0 => 1
  | k+1 => stp S δ n t k * Vs S δ n t k

theorem Vs_succ (S : Type*) [CommRing S] (δ : S) (n : ℕ) (t : ℕ → ℕ) (k : ℕ) :
    Vs S δ n t (k+1) = stp S δ n t k * Vs S δ n t k := rfl
theorem stp_pos {S : Type*} [CommRing S] {δ : S} {n : ℕ} {t : ℕ → ℕ} {k c : ℕ} (h : t (k+1) = c + 1) (h' : t k = c) :
    stp S δ n t k = E S δ n (2 * (c+1)) (k+1) := by
  unfold stp; rw [if_pos (by omega), h]
theorem stp_neg {S : Type*} [CommRing S] {δ : S} {n : ℕ} {t : ℕ → ℕ} {k : ℕ} (h : t (k+1) ≠ t k + 1) :
    stp S δ n t k = 1 := if_neg h

theorem good_mono {t : ℕ → ℕ} (h : Good t) {a b : ℕ} (hab : a ≤ b) : t a ≤ t b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => rcases (h.2 b).1 with h | h <;> omega

section words
variable {S : Type*} [CommRing S] {δ : S} {n : ℕ}

theorem Vs_VP {t : ℕ → ℕ} (h : Good t) (k : ℕ) : VP S δ n k (t k) (Vs S δ n t k) := by
  induction k with
  | zero => rw [h.1]; exact VP.zero
  | succ k ih =>
    unfold Vs stp
    have a := good_u h (k+1)
    rcases (h.2 k).1 with h1 | h1
    · rw [if_neg (by omega), one_mul, h1]; exact ih.up
    · rw [if_pos h1, h1]; exact ih.cup (by omega)

theorem VP_Vs {m f : ℕ} {v : TL S δ n} (h : VP S δ n m f v) :
    ∃ t, Good t ∧ (∀ k, m ≤ k → t k = f) ∧ v = Vs S δ n t m := by
  have congr : ∀ (t s : ℕ → ℕ) (m : ℕ), (∀ k ≤ m, t k = s k) → Vs S δ n t m = Vs S δ n s m := by
    intro t s m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro h
      unfold Vs stp
      rw [ih (fun k hk => h k (by omega)), h m (by omega), h (m+1) le_rfl]
  induction h with
  | zero => exact ⟨fun _ => 0, ⟨rfl, by simp⟩, by simp, rfl⟩
  | @up m f v hv ih =>
    obtain ⟨t, ht, h1, rfl⟩ := ih
    refine ⟨t, ht, fun k hk => h1 k (by omega), ?_⟩
    conv_rhs => unfold Vs stp
    rw [h1 m le_rfl, h1 (m+1) (by omega), if_neg (by omega), one_mul]
  | @cup m f v hv h2 ih =>
    obtain ⟨t, ht, h1, rfl⟩ := ih
    refine ⟨fun k => if k ≤ m then t k else f + 1, ?_, fun k hk => if_neg (by omega), ?_⟩
    · refine ⟨by simp [ht.1], fun k => ?_⟩
      have a := ht.2 k
      have b := h1 k
      dsimp only
      split_ifs with h3 h4 h4
      · exact a
      · have := b (by omega); omega
      · omega
      · omega
    · have h3 : stp S δ n (fun k => if k ≤ m then t k else f + 1) m = E S δ n (2 * (f+1)) (m+1) := by
        apply stp_pos
        · show (if m + 1 ≤ m then t (m+1) else f + 1) = f + 1
          exact if_neg (by omega)
        · show (if m ≤ m then t m else f + 1) = f
          rw [if_pos le_rfl]; exact h1 m le_rfl
      rw [Vs_succ, h3]
      congr 1
      exact congr _ _ _ (fun k hk => (if_pos hk).symm)

theorem vElt_eq {f : Fin (n/2+1)} (t : Tab n f) : vElt S δ t = Vs S δ n (path t) n := by
  unfold vElt
  have : ∀ m ≤ n, ((List.range m).reverse.map (fun j => stepW S δ t (j+1))).prod = Vs S δ n (path t) m := by
    intro m
    induction m with
    | zero => intro _; simp [Vs]
    | succ m ih =>
      intro hm
      rw [List.range_succ, List.reverse_append, List.map_append, List.prod_append, ih (by omega)]
      rw [Vs_succ]
      unfold stp stepW cupStep
      have a := good_u (path_good t) (m+1)
      rw [path_of_le t hm, path_of_le t (by omega)]
      rw [path_of_le t hm] at a
      by_cases h : cups t (m+1) = cups t m + 1
      · simp [h, w_eq _ _ (show 2 * (cups t m + 1) ≤ m + 1 by omega)]
      · simp [h]
  exact this n le_rfl

theorem vStar_eq {f : Fin (n/2+1)} (t : Tab n f) : vStar S δ t = st S δ n (vElt S δ t) := by
  unfold vElt vStar
  rw [st_list_prod, List.map_reverse, List.map_reverse, List.reverse_reverse, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j hj
  simp only [List.mem_range] at hj
  unfold stepWStar stepW
  simp only [Function.comp]
  have a := good_u (path_good t) (j+1)
  rw [path_of_le t (by omega)] at a
  split_ifs with h
  · rw [w_star _ _ a, w_eq _ _ a]
  · rw [st_one]

theorem murphy_eq (f : Fin (n/2+1)) (u v : Tab n f) :
    murphy S δ n ⟨f, (u, v)⟩ = st S δ n (vElt S δ u) * mLam S δ n f * vElt S δ v := by
  unfold murphy; rw [vStar_eq]

theorem VP_iff {f : Fin (n/2+1)} {v : TL S δ n} (h : VP S δ n n f v) : ∃ t : Tab n f, v = vElt S δ t := by
  obtain ⟨q, hq, h1, rfl⟩ := VP_Vs h
  obtain ⟨t, rfl⟩ := path_surj (f := f) q hq h1
  exact ⟨t, (vElt_eq t).symm⟩

theorem VP_vElt {f : Fin (n/2+1)} (t : Tab n f) : VP S δ n n f (vElt S δ t) := by
  have := Vs_VP (S := S) (δ := δ) (n := n) (path_good t) n
  rwa [path_ge t le_rfl, ← vElt_eq] at this

theorem HS_eq (f : ℕ) : HS S δ n f = Submodule.span S
    {x | ∃ (g : Fin (n/2+1)) (u v : Tab n g), f ≤ g ∧ x = murphy S δ n ⟨g, (u, v)⟩} := by
  unfold HS
  congr 1
  ext x
  constructor
  · rintro ⟨g, hg, u, v, hu, hv, rfl⟩
    have hle := hu.le
    let g' : Fin (n/2+1) := ⟨g, by omega⟩
    obtain ⟨u', rfl⟩ := VP_iff (f := g') hu
    obtain ⟨v', rfl⟩ := VP_iff (f := g') hv
    exact ⟨g', u', v', hg, (murphy_eq g' u' v').symm⟩
  · rintro ⟨g, u, v, hg, rfl⟩
    exact ⟨g, hg, _, _, VP_vElt u, VP_vElt v, murphy_eq g u v⟩

end words

/-! ### triangularity -/
def lamq (f : ℕ) (k : ℕ) : ℕ := min (k/2) f

theorem lamq_good (f : ℕ) : Good (lamq f) := by
  unfold lamq
  refine ⟨by simp, fun k => ⟨by dsimp only; omega, by dsimp only; omega⟩⟩

noncomputable def tl {n : ℕ} (f : Fin (n/2+1)) : Tab n f :=
  (path_surj (f := f) (lamq f) (lamq_good f) (by intro k hk; unfold lamq; have := f.2; omega)).choose

theorem path_tl {n : ℕ} (f : Fin (n/2+1)) : path (tl f) = lamq f :=
  (path_surj (f := f) (lamq f) (lamq_good f) (by intro k hk; unfold lamq; have := f.2; omega)).choose_spec

section
variable {S : Type*} [CommRing S] [Algebra S F] {δ : S} (hδ : algebraMap S F δ = xF) {n : ℕ}

/-- `m_f` acts by rank one projections -/
theorem rho_mLam (g : ℕ) (hg : 2 * g ≤ n) (φ : (ℕ → ℕ) → F) (t : ℕ → ℕ) (ht : Good t) :
    ((∀ k, k ≤ 2 * g → t k = k / 2) → rho hδ n (mLam S δ n g) φ t = xF ^ g * φ t) ∧
    (¬ (∀ k, k ≤ 2 * g → t k = k / 2) → rho hδ n (mLam S δ n g) φ t = 0) := by
  induction g generalizing φ with
  | zero =>
    refine ⟨fun _ => by simp [mLam_zero], fun h => absurd (fun k hk => ?_) h⟩
    obtain rfl : k = 0 := by omega
    simpa using ht.1
  | succ g ih =>
    rw [mLam_succ, rho_mul, rho_e hδ (2*g) (by omega)]
    have ih := ih (by omega) (Op (2*g) φ)
    constructor
    · intro h
      rw [ih.1 (fun k hk => h k (by omega))]
      have h0 : t (2*g) = g := by rw [h _ (by omega)]; omega
      have h1 : t (2*g+1) = g := by rw [h _ (by omega)]; omega
      have h2 : t (2*g+2) = g + 1 := by rw [h _ (by omega)]; omega
      rw [Op_pos ht (by rw [h0, h2])]
      have hu : Function.update t (2*g+1) (t (2*g)) = t := by
        rw [Function.update_eq_self_iff, h0, h1]
      have hL : Lw (2*g) t = xF := by
        unfold Lw; rw [if_pos (by rw [h0, h1]), h0, show 2*g - 2*g = 0 by omega]
        unfold U; rw [P1, Prec, P1, P0]; simp
      rw [hu, hL, h0, show 2*g - 2*g = 0 by omega, V0]; ring
    · intro h
      by_cases h' : ∀ k, k ≤ 2 * g → t k = k / 2
      · rw [ih.1 h', Op_neg, mul_zero]
        rintro ⟨-, hw⟩
        apply h
        intro k hk
        have h0 : t (2*g) = g := by rw [h' _ le_rfl]; omega
        have h1 := ht.2 (2*g)
        have h2 := good_u ht (2*g+1)
        by_cases hk1 : k ≤ 2 * g
        · exact h' k hk1
        · by_cases hk2 : k = 2 * g + 1
          · subst hk2; omega
          · obtain rfl : k = 2 * g + 2 := by omega
            omega
      · exact ih.2 h'

theorem Mr_mLam_ne {f : Fin (n/2+1)} (g : ℕ) (hg : 2 * g ≤ n) (h : (f:ℕ) < g) :
    Mr hδ f (mLam S δ n g) = 0 := by
  ext t s
  rw [Mr_apply, (rho_mLam hδ g hg _ _ (path_good t)).2]
  · rfl
  · intro h'
    have h1 := h' (2*g) le_rfl
    have h2 := good_mono (path_good t) hg
    rw [path_ge t le_rfl] at h2
    omega

theorem Mr_mLam {f : Fin (n/2+1)} (t s : Tab n f) :
    Mr hδ f (mLam S δ n f) t s = if t = tl f ∧ s = tl f then xF ^ (f:ℕ) else 0 := by
  have hf : 2 * (f:ℕ) ≤ n := by have := f.2; omega
  have key : (∀ k, k ≤ 2 * (f:ℕ) → path t k = k / 2) ↔ t = tl f := by
    constructor
    · intro h
      apply path_inj; rw [path_tl]; funext k
      unfold lamq
      by_cases hk : k ≤ 2 * f
      · rw [h k hk]; omega
      · have h1 := good_mono (path_good t) (show 2 * (f:ℕ) ≤ k by omega)
        have h2 := good_mono (path_good t) (show k ≤ max k n by omega)
        rw [h _ le_rfl] at h1
        rw [path_ge t (k := max k n) (by omega)] at h2
        omega
    · rintro rfl k hk; rw [path_tl]; unfold lamq; omega
  rw [Mr_apply]
  by_cases h : t = tl f
  · rw [(rho_mLam hδ f hf _ _ (path_good t)).1 (key.2 h)]
    by_cases h' : s = tl f
    · rw [if_pos ⟨h, h'⟩, h, h', ind_self, mul_one]
    · rw [if_neg (fun h => h' h.2), ind_ne, mul_zero]
      intro h1; exact h' ((path_inj h1).symm.trans h)
  · rw [(rho_mLam hδ f hf _ _ (path_good t)).2 (fun h' => h (key.1 h')), if_neg (fun h' => h h'.1)]

theorem gam_tl (f : Fin (n/2+1)) : gam n (path (tl f)) = xF ^ (f:ℕ) := by
  rw [path_tl]
  have hf : 2 * (f:ℕ) ≤ n := by have := f.2; omega
  unfold gam
  have h1 : ∀ k, 2 * (f:ℕ) ≤ k → gw (lamq f) k = 1 := by
    intro k hk; unfold gw lamq; rw [if_neg (by omega)]
  have h2 : ∀ g ≤ (f:ℕ), ∏ k ∈ Finset.range (2*g), gw (lamq f) k = xF ^ g := by
    intro g
    induction g with
    | zero => simp
    | succ g ih =>
      intro hg
      rw [show 2 * (g+1) = 2*g+1+1 by ring, Finset.prod_range_succ, Finset.prod_range_succ, ih (by omega)]
      have a : gw (lamq f) (2*g) = 1 := by unfold gw lamq; rw [if_neg (by omega)]
      have b : gw (lamq f) (2*g+1) = xF := by
        unfold gw lamq; rw [if_pos (by omega), show 2*g+1 - 2 * min ((2*g+1)/2) (f:ℕ) = 1 by omega, Prec, P1, P0]
        simp
      rw [a, b]; ring
  rw [← h2 f le_rfl]
  symm
  apply Finset.prod_subset
  · intro k; simp; omega
  · intro k _ hk; apply h1; simpa using hk

/-- the row vector of `a` at the maximal tableau is unitriangular with leading path `q` -/
def Tri (f : Fin (n/2+1)) (a : TL S δ n) (q : ℕ → ℕ) : Prop :=
  Good q ∧ (∀ k, n ≤ k → q k = f) ∧ (∀ s : Tab n f, Mr hδ f a (tl f) s ≠ 0 → ∀ k, q k ≤ path s k) ∧
    ∀ s : Tab n f, path s = q → Mr hδ f a (tl f) s = 1

theorem Tri_one (f : Fin (n/2+1)) : Tri hδ f (1 : TL S δ n) (lamq f) := by
  refine ⟨lamq_good f, fun k hk => by unfold lamq; have := f.2; omega, ?_, ?_⟩
  · intro s hs k
    rw [map_one] at hs
    by_cases h : tl f = s
    · rw [← h, path_tl]
    · exact absurd (Matrix.one_apply_ne h) hs
  · intro s hs
    have : s = tl f := path_inj (hs.trans (path_tl f).symm)
    rw [this, map_one, Matrix.one_apply_eq]

theorem Tri_e {f : Fin (n/2+1)} {a : TL S δ n} {q : ℕ → ℕ} (h : Tri hδ f a q) (j : ℕ) (hj : j + 1 < n)
    (h1 : q (j+1) = q j + 1) (h2 : q (j+2) = q (j+1)) :
    Tri hδ f (a * e S δ n (j+1)) (Function.update q (j+1) (q j)) := by
  obtain ⟨hg, hc, hle, hone⟩ := h
  have hw : q (j+2) = q j + 1 := by omega
  have hq1 := good_u hg (j+1)
  refine ⟨good_p hg hw, fun k hk => by rw [Function.update_of_ne (by omega)]; exact hc k hk, ?_, ?_⟩
  · intro s hs k
    rw [map_mul, Matrix.mul_apply] at hs
    obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    have hu1 := left_ne_zero_of_mul hu
    have hu2 := right_ne_zero_of_mul hu
    rw [Mr_e hδ j hj] at hu2
    obtain ⟨g1, g2, g3⟩ := Op_ind_ne hu2
    have hq := hle u hu1
    have hqj := hq j
    rcases g3 with g3 | ⟨g3, -⟩ <;> rw [g3] <;> simp only [Function.update_apply] <;> split_ifs
    · exact hqj
    · exact hq k
    · omega
    · exact hq k
  · intro s hs
    rw [map_mul, Matrix.mul_apply]
    obtain ⟨u, hu⟩ := path_surj (f := f) q hg hc
    rw [Finset.sum_eq_single u]
    · rw [hone u hu, one_mul, Mr_e hδ j hj, hs, hu]
      have := Op_vp hg hw (by omega)
      rwa [← h1, Function.update_eq_self] at this
    · intro b _ hb
      by_contra hne
      have hu1 := left_ne_zero_of_mul hne
      have hu2 := right_ne_zero_of_mul hne
      rw [Mr_e hδ j hj, hs] at hu2
      obtain ⟨g1, g2, g3⟩ := Op_ind_ne hu2
      have hq := hle b hu1
      apply hb
      apply path_inj; rw [hu]
      have g3 : ∃ a, Function.update q (j+1) (q j) = Function.update (path b) (j+1) a := by
        rcases g3 with g3 | ⟨g3, -⟩ <;> exact ⟨_, g3⟩
      obtain ⟨a, g3⟩ := g3
      have off : ∀ k, k ≠ j + 1 → q k = path b k := by
        intro k hk
        have := congrFun g3 k
        rwa [Function.update_of_ne hk, Function.update_of_ne hk] at this
      funext k
      by_cases hk : k = j + 1
      · subst hk
        have a1 := hq (j+1)
        have a2 := (g1.2 j).1
        have a3 := off j (by omega)
        omega
      · exact (off k hk).symm
    · simp

theorem Tri_E {f : Fin (n/2+1)} {x : TL S δ n} {q : ℕ → ℕ} (h : Tri hδ f x q) (a : ℕ) (b : ℕ) (hab : a + 1 ≤ b) (hb : b ≤ n)
    (h1 : ∀ k, a + 1 ≤ k → k ≤ b → q k = q a + 1) :
    Tri hδ f (x * E S δ n (a+1) b) (fun k => if a + 1 ≤ k ∧ k < b then q a else q k) := by
  induction b, hab using Nat.le_induction with
  | base =>
    rw [E_self, mul_one]
    convert h using 2 with k
    rw [if_neg (by omega)]
  | succ b hab ih =>
    have ih := ih (by omega) (fun k h2 h3 => h1 k h2 (by omega))
    obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b - 1, by omega⟩
    rw [E_succ _ _ hab, ← mul_assoc]
    have h2 := Tri_e hδ ih j (by omega) ?_ ?_
    · convert h2 using 1
      funext k
      simp only [Function.update_apply]
      by_cases hk : k = j + 1
      · subst hk; rw [if_pos (by omega), if_pos rfl]
        split_ifs with h3
        · rfl
        · congr 1; omega
      · rw [if_neg hk]
        congr 1
        apply propext; omega
    · show (if a+1 ≤ j+1 ∧ j+1 < j+1 then q a else q (j+1)) = (if a+1 ≤ j ∧ j < j+1 then q a else q j) + 1
      rw [if_neg (by omega), h1 (j+1) (by omega) (by omega)]
      split_ifs with h3
      · rfl
      · obtain rfl : j = a := by omega
        rfl
    · show (if a+1 ≤ j+2 ∧ j+2 < j+1 then q a else q (j+2)) = (if a+1 ≤ j+1 ∧ j+1 < j+1 then q a else q (j+1))
      rw [if_neg (by omega), if_neg (by omega), h1 (j+2) (by omega) (by omega), h1 (j+1) (by omega) (by omega)]

theorem Tri_Vs {f : Fin (n/2+1)} (t : Tab n f) (d m : ℕ) (hd : m + d = n) :
    ∃ x : TL S δ n, Vs S δ n (path t) n = x * Vs S δ n (path t) m ∧
      Tri hδ f x (fun k => if k ≤ m then min (k/2) (path t m) else path t k) := by
  induction d generalizing m with
  | zero =>
    obtain rfl : m = n := by omega
    refine ⟨1, by rw [one_mul], ?_⟩
    convert Tri_one hδ f using 2 with k
    unfold lamq
    split_ifs with h
    · rw [path_ge t le_rfl]
    · rw [path_ge t (by omega)]; have := f.2; omega
  | succ d ih =>
    obtain ⟨x, hx, hT⟩ := ih (m+1) (by omega)
    refine ⟨x * stp S δ n (path t) m, by rw [hx]; conv_lhs => rw [Vs]
                                         rw [mul_assoc], ?_⟩
    have hg := path_good t
    have a := good_u hg m
    have a1 := good_u hg (m+1)
    unfold stp
    rcases (hg.2 m).1 with h1 | h1
    · rw [if_neg (by omega), mul_one]
      convert hT using 2 with k
      by_cases hk : k ≤ m
      · rw [if_pos hk, if_pos (by omega), h1]
      · rw [if_neg hk]
        split_ifs with h2
        · obtain rfl : k = m + 1 := by omega
          rw [h1]; omega
        · rfl
    · rw [if_pos h1, h1]
      have h2 := Tri_E hδ hT (2 * path t m + 1) (m+1) (by omega) (by omega) (by
        intro k h2 h3
        rw [if_pos h3, if_pos (by omega), h1]; omega)
      rw [show 2 * path t m + 1 + 1 = 2 * (path t m + 1) by ring] at h2
      convert h2 using 2 with k
      by_cases hk : k ≤ m
      · rw [if_pos hk]
        split_ifs with h3 h4 h4 <;> omega
      · rw [if_neg hk, if_neg (by omega)]
        split_ifs with h2
        · obtain rfl : k = m + 1 := by omega
          rw [h1]; omega
        · rfl

/-- the unitriangular matrix -/
noncomputable def Bm (S : Type*) [CommRing S] [Algebra S F] {δ : S} (hδ : algebraMap S F δ = xF) (n : ℕ)
    (f : Fin (n/2+1)) : Matrix (Tab n f) (Tab n f) F :=
  Matrix.of fun t s => Mr hδ f (vElt S δ t) (tl f) s

theorem Tri_vElt {f : Fin (n/2+1)} (t : Tab n f) : Tri hδ f (vElt S δ t) (path t) := by
  obtain ⟨x, hx, hT⟩ := Tri_Vs (S := S) hδ t n 0 (by omega)
  rw [vElt_eq, hx, Vs, mul_one]
  convert hT using 2 with k
  split_ifs with h
  · obtain rfl : k = 0 := by omega
    simp [(path_good t).1]
  · rfl

theorem Bm_diag {f : Fin (n/2+1)} (t : Tab n f) : Bm S hδ n f t t = 1 := (Tri_vElt hδ t).2.2.2 t rfl
theorem Bm_tri {f : Fin (n/2+1)} (t s : Tab n f) (h : Bm S hδ n f t s ≠ 0) : t ≤ s :=
  (le_iff_path t s).2 ((Tri_vElt hδ t).2.2.1 s h)

theorem KF {f : Fin (n/2+1)} (u v t s : Tab n f) :
    Mr hδ f (murphy S δ n ⟨f, (u, v)⟩) t s = gam n (path t) * Bm S hδ n f u t * Bm S hδ n f v s := by
  have hx : xF ≠ 0 := by have := P_ne 2 (by omega); rw [Prec, P1, P0] at this; simpa using this
  rw [murphy_eq, map_mul, map_mul, Matrix.mul_apply, Finset.sum_eq_single (tl f)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (tl f)]
    · rw [Mr_mLam, if_pos ⟨rfl, rfl⟩]
      have := Mr_adj hδ (vElt S δ u) (tl f) t
      rw [gam_tl] at this
      rw [this]; unfold Bm; simp only [Matrix.of_apply]; ring
    · intro b _ hb; rw [Mr_mLam, if_neg (fun h => hb h.1), mul_zero]
    · simp
  · intro b _ hb
    rw [Matrix.mul_apply, Finset.sum_eq_zero, zero_mul]
    intro c _; rw [Mr_mLam, if_neg (fun h => hb h.2), mul_zero]
  · simp

theorem K0 {f g : Fin (n/2+1)} (h : f < g) (u v : Tab n g) :
    Mr hδ f (murphy S δ n ⟨g, (u, v)⟩) = 0 := by
  rw [murphy_eq, map_mul, map_mul, Mr_mLam_ne hδ g (by have := g.2; omega) h]; simp

end
end TLG

namespace TLG
open TemperleyLieb.Gram
open QAlgorithms.Papers.Independent.Support21.P08
open QAlgorithms.Papers.Independent.Renew46.P16 (CellIndex)

section
variable {S : Type*} [CommRing S] [Algebra S F] {δ : S} (hδ : algebraMap S F δ = xF) {n : ℕ}

theorem Bm_det (f : Fin (n/2+1)) : (Bm S hδ n f).det = 1 := by
  let _ : Fintype (LinearExtension (Tab n f)) := (inferInstance : Fintype (Tab n f))
  let M : Matrix (LinearExtension (Tab n f)) (LinearExtension (Tab n f)) F := Bm S hδ n f
  have h : M.BlockTriangular id := by
    intro i j hij
    by_contra hne
    have : @LE.le (Tab n f) _ i j := Bm_tri hδ (f := f) i j hne
    have h2 : i ≤ j := (toLinearExtension (α := Tab n f)).monotone this
    exact absurd hij (not_lt.2 h2)
  have h2 := Matrix.det_of_isUpperTriangular h
  have h3 : ∏ i, M i i = 1 := Finset.prod_eq_one (fun i _ => Bm_diag hδ (f := f) i)
  rw [h3] at h2
  refine Eq.trans ?_ h2
  exact congrArg (fun d : DecidableEq (Tab n f) => @Matrix.det (Tab n f) d _ F _ (Bm S hδ n f))
    (Subsingleton.elim _ _)

theorem Bm_unit (f : Fin (n/2+1)) : IsUnit (Bm S hδ n f).det := by rw [Bm_det]; exact isUnit_one

theorem Bm_inj {f : Fin (n/2+1)} {v w : Tab n f → F} (h : Matrix.vecMul v (Bm S hδ n f) = Matrix.vecMul w (Bm S hδ n f)) :
    v = w := by
  have := congrArg (fun z => Matrix.vecMul z (Bm S hδ n f)⁻¹) h
  simpa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (Bm_unit hδ f)] using this

theorem Bi_tri {f : Fin (n/2+1)} (t : Tab n f) : ∀ u, 
    ((Bm S hδ n f)⁻¹ t u ≠ 0 → t ≤ u) ∧ ((Bm S hδ n f)⁻¹ t t = 1) := by
  have hBC := Matrix.mul_nonsing_inv _ (Bm_unit hδ f)
  have key : ∀ t : Tab n f, (∀ u, ¬ t ≤ u → (Bm S hδ n f)⁻¹ t u = 0) := by
    intro t
    induction t using WellFoundedGT.induction with
    | _ t ih =>
      intro u hu
      have h1 := congrFun (congrFun hBC t) u
      rw [Matrix.mul_apply, Finset.sum_eq_single t, Bm_diag, one_mul,
        Matrix.one_apply_ne (fun h => hu (le_of_eq h))] at h1
      · exact h1
      · intro b _ hb
        by_cases h0 : Bm S hδ n f t b = 0
        · rw [h0, zero_mul]
        · have hlt := lt_of_le_of_ne (Bm_tri hδ t b h0) (Ne.symm hb)
          rw [ih b hlt u (fun h => hu (hlt.le.trans h)), mul_zero]
      · simp
  intro u
  refine ⟨fun h => by_contra (fun h' => h (key t u h')), ?_⟩
  have h1 := congrFun (congrFun hBC t) t
  rw [Matrix.mul_apply, Finset.sum_eq_single t, Bm_diag, one_mul, Matrix.one_apply_eq] at h1
  · exact h1
  · intro b _ hb
    by_cases h0 : Bm S hδ n f t b = 0
    · rw [h0, zero_mul]
    · have hlt := lt_of_le_of_ne (Bm_tri hδ t b h0) (Ne.symm hb)
      rw [key b t (not_le_of_gt hlt), mul_zero]
  · simp

variable (hinj : Function.Injective (algebraMap S F))
include hinj

/-- coefficients at low shapes vanish when the low matrices do -/
theorem coeff_zero (a : CellIndex (Fin (n/2+1)) (Tab n) → S) (f : Fin (n/2+1))
    (h : ∀ g ≤ f, Mr hδ g (∑ z, a z • murphy S δ n z) = 0) : ∀ z, z.1 ≤ f → a z = 0 := by
  have key : ∀ g : Fin (n/2+1), g ≤ f → ∀ p, a ⟨g, p⟩ = 0 := by
    intro g
    induction g using WellFoundedLT.induction with
    | _ g ih =>
      intro hg
      have h1 := h g hg
      let A : Matrix (Tab n g) (Tab n g) F := Matrix.of fun u v => algebraMap S F (a ⟨g, (u, v)⟩)
      have h2 : Matrix.diagonal (fun t => gam n (path t)) * ((Bm S hδ n g).transpose * A * Bm S hδ n g) = 0 := by
        rw [← h1]
        ext t s
        rw [Matrix.diagonal_mul, map_sum, Matrix.sum_apply, ← Finset.univ_sigma_univ, Finset.sum_sigma,
          Finset.sum_eq_single g]
        · rw [Fintype.sum_prod_type, Matrix.mul_apply, Finset.mul_sum, Finset.sum_comm]
          refine Finset.sum_congr rfl (fun v _ => ?_)
          rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun u _ => ?_)
          rw [map_smul, Matrix.smul_apply, KF, Algebra.smul_def]
          simp only [A, Matrix.of_apply, Matrix.transpose_apply]; ring
        · intro l _ hl
          apply Finset.sum_eq_zero
          intro p _
          rw [map_smul, Matrix.smul_apply]
          rcases lt_or_gt_of_ne hl with hl | hl
          · rw [ih l hl (hl.le.trans hg)]; simp
          · rw [K0 hδ hl]; simp
        · simp
      have hD : IsUnit (Matrix.diagonal (fun t : Tab n g => gam n (path t))).det := by
        rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
        exact Finset.prod_ne_zero_iff.2 (fun t _ => gam_ne (path_good t))
      have h3 : (Bm S hδ n g).transpose * A * Bm S hδ n g = 0 := by
        have := congrArg (fun z => (Matrix.diagonal (fun t : Tab n g => gam n (path t)))⁻¹ * z) h2
        simpa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hD] using this
      have h4 : (Bm S hδ n g).transpose * A = 0 := by
        have := congrArg (fun z => z * (Bm S hδ n g)⁻¹) h3
        simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (Bm_unit hδ g)] using this
      have hT : IsUnit (Bm S hδ n g).transpose.det := by rw [Matrix.det_transpose]; exact Bm_unit hδ g
      have h5 : A = 0 := by
        have := congrArg (fun z => (Bm S hδ n g).transpose⁻¹ * z) h4
        simpa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hT] using this
      rintro ⟨u, v⟩
      have := congrFun (congrFun h5 u) v
      apply hinj; rw [map_zero]; exact this
  rintro ⟨g, p⟩ hg
  exact key g hg p

include hδ in
theorem murphy_li : LinearIndependent S (murphy S δ n) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha z
  exact coeff_zero hδ hinj a (Fin.last _) (fun g _ => by rw [ha, map_zero]) z (Fin.le_last _)

omit [Algebra S F] hinj in
theorem murphy_span : Submodule.span S (Set.range (murphy S δ n)) = ⊤ := by
  rw [eq_top_iff, ← HS_top, HS_eq]
  apply Submodule.span_mono
  rintro x ⟨g, u, v, -, rfl⟩
  exact ⟨_, rfl⟩

omit [Algebra S F] hinj in
theorem higher_eq (l : Fin (n/2+1)) : higherSpan (R := S) (murphy S δ n) l = HS S δ n (l+1) := by
  rw [HS_eq]; unfold higherSpan
  congr 1

omit [Algebra S F] hinj in
theorem mem_N {l : Fin (n/2+1)} {y : TL S δ n} (hy : y ∈ N S δ n n l) :
    ∃ r : Tab n l → S, y = ∑ v, r v • (mLam S δ n l * vElt S δ v) := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    obtain ⟨t, rfl⟩ := VP_iff hv
    refine ⟨fun v => if v = t then 1 else 0, ?_⟩
    simp [ite_smul]
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨r, rfl⟩ := hx
    obtain ⟨r', rfl⟩ := hy
    exact ⟨r + r', by simp [add_smul, Finset.sum_add_distrib]⟩
  | smul c x _ hx =>
    obtain ⟨r, rfl⟩ := hx
    exact ⟨c • r, by simp [Finset.smul_sum, smul_smul]⟩

omit [Algebra S F] hinj in
theorem murphy_mul (l : Fin (n/2+1)) (t : Tab n l) (x : TL S δ n) : ∃ r : Tab n l → S, ∀ s : Tab n l,
    murphy S δ n ⟨l, (s, t)⟩ * x - ∑ v, r v • murphy S δ n ⟨l, (s, v)⟩ ∈
      higherSpan (R := S) (murphy S δ n) l := by
  have h := mLam_mul (S := S) (δ := δ) (n := n) l (by have := l.2; omega) (vElt S δ t * x)
  rw [Submodule.mem_sup] at h
  obtain ⟨y, hy, z, hz, hyz⟩ := h
  obtain ⟨r, rfl⟩ := mem_N hy
  refine ⟨r, fun s => ?_⟩
  have : murphy S δ n ⟨l, (s, t)⟩ * x - ∑ v, r v • murphy S δ n ⟨l, (s, v)⟩ = st S δ n (vElt S δ s) * z := by
    have h1 : murphy S δ n ⟨l, (s, t)⟩ * x = st S δ n (vElt S δ s) * (mLam S δ n l * (vElt S δ t * x)) := by
      rw [murphy_eq]; simp only [mul_assoc]
    rw [h1, ← hyz, mul_add, Finset.mul_sum]
    have h2 : ∑ v, st S δ n (vElt S δ s) * r v • (mLam S δ n l * vElt S δ v) =
        ∑ v, r v • murphy S δ n ⟨l, (s, v)⟩ :=
      Finset.sum_congr rfl (fun v _ => by rw [murphy_eq, mul_smul_comm, mul_assoc])
    rw [h2]; abel
  rw [this, higher_eq]
  exact J_le _ (J_left hz (by rw [Bs_top]; trivial))

/-- the Murphy datum -/
noncomputable def MD : CellDatum (R := S) (A := TL S δ n) (T := Tab n) where
  basis := Module.Basis.mk (murphy_li hδ hinj) (murphy_span).ge
  star := st S δ n
  star_involutive := st_st
  star_mul := st_mul
  star_basis := by
    intro l s t
    rw [Module.Basis.mk_apply, Module.Basis.mk_apply, murphy_eq, murphy_eq, st_mul, st_mul, st_st, st_mLam, mul_assoc]
  multiplication := by
    intro l t x
    obtain ⟨r, hr⟩ := murphy_mul l t x
    refine ⟨r, fun s => ?_⟩
    simpa only [Module.Basis.coe_mk, Module.Basis.mk_apply] using hr s

theorem MD_murphy : IsMurphyDatum S δ n (MD hδ hinj) := by
  intro z; exact Module.Basis.mk_apply (murphy_li hδ hinj) (murphy_span).ge z

omit [Algebra S F] hinj in
theorem basis_eq {D : CellDatum (R := S) (A := TL S δ n) (T := Tab n)} (hD : IsMurphyDatum S δ n D) :
    ⇑D.basis = murphy S δ n := funext hD

omit [Algebra S F] hinj in
theorem star_eq {D : CellDatum (R := S) (A := TL S δ n) (T := Tab n)} (hD : IsMurphyDatum S δ n D) :
    D.star = st S δ n := by
  apply D.basis.ext
  rintro ⟨l, s, t⟩
  rw [D.star_basis, hD, hD, murphy_eq, murphy_eq, st_mul, st_mul, st_st, st_mLam, mul_assoc]

theorem higher_of_Mr (x : TL S δ n) (f : Fin (n/2+1)) (h : ∀ g ≤ f, Mr hδ g x = 0) :
    x ∈ higherSpan (R := S) (murphy S δ n) f := by
  let b := (MD (n := n) hδ hinj).basis
  have hb : ∀ z, b z = murphy S δ n z := MD_murphy hδ hinj
  have hx : ∑ z, b.repr x z • murphy S δ n z = x := by
    conv_rhs => rw [← b.sum_repr x]
    exact Finset.sum_congr rfl (fun z _ => by rw [hb])
  have h0 := coeff_zero hδ hinj (fun z => b.repr x z) f (by rw [hx]; exact h)
  rw [← hx]
  apply Submodule.sum_mem
  rintro ⟨l, s, t⟩ -
  by_cases hl : l ≤ f
  · have := h0 ⟨l, s, t⟩ hl
    rw [this, zero_smul]; exact zero_mem _
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, s, t, not_le.1 hl, rfl⟩)

theorem faithful {x y : TL S δ n} (h : ∀ g, Mr hδ g x = Mr hδ g y) : x = y := by
  have h1 := higher_of_Mr hδ hinj (x - y) (Fin.last _) (fun g _ => by rw [map_sub, h, sub_self])
  have h2 : higherSpan (R := S) (murphy S δ n) (Fin.last (n/2)) = ⊥ := by
    unfold higherSpan
    rw [Submodule.span_eq_bot]
    rintro x ⟨m, s, t, hm, -⟩
    exact absurd hm (not_lt.2 (Fin.le_last _))
  rw [h2, Submodule.mem_bot] at h1
  exact sub_eq_zero.1 h1

omit hinj in
theorem Mr_higher {x : TL S δ n} {f g : Fin (n/2+1)} (hg : g ≤ f)
    (h : x ∈ higherSpan (R := S) (murphy S δ n) f) : Mr hδ g x = 0 := by
  induction h using Submodule.span_induction with
  | mem x hx => obtain ⟨m, s, t, hm, rfl⟩ := hx; exact K0 hδ (lt_of_le_of_lt hg hm) s t
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul r x _ hx => rw [map_smul, hx, smul_zero]

omit [Algebra S F] hinj in
theorem repr_higher (D : CellDatum (R := S) (A := TL S δ n) (T := Tab n)) (f : Fin (n/2+1)) (x : TL S δ n)
    (h : x ∈ higherSpan (R := S) D.basis f) (p) : D.basis.repr x ⟨f, p⟩ = 0 := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, s, t, hm, rfl⟩ := hx
    rw [Module.Basis.repr_self, Finsupp.single_apply, if_neg]
    intro h
    have := congrArg Sigma.fst h
    exact absurd this (ne_of_gt hm)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, Finsupp.add_apply, hx, hy, add_zero]
  | smul r x _ hx => rw [map_smul, Finsupp.smul_apply, hx, smul_zero]

omit hinj in
/-- the coefficients of the right action, seen through `Bm` -/
theorem row {D : CellDatum (R := S) (A := TL S δ n) (T := Tab n)} (hD : IsMurphyDatum S δ n D)
    (l : Fin (n/2+1)) (t : Tab n l) (x : TL S δ n) : ∃ r : Tab n l → S,
    (∀ s, D.basis ⟨l, (s, t)⟩ * x - ∑ v, r v • D.basis ⟨l, (s, v)⟩ ∈ higherSpan (R := S) D.basis l) ∧
    (∀ s u, D.basis.repr (D.basis ⟨l, (s, t)⟩ * x) ⟨l, (s, u)⟩ = r u) ∧
    Matrix.vecMul (fun v => algebraMap S F (r v)) (Bm S hδ n l) = Matrix.vecMul (Bm S hδ n l t) (Mr hδ l x) := by
  obtain ⟨r, hr⟩ := D.multiplication l t x
  refine ⟨r, hr, ?_, ?_⟩
  · intro s u
    have h1 := repr_higher D l _ (hr s) (s, u)
    rw [map_sub, Finsupp.sub_apply, sub_eq_zero] at h1
    rw [h1, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single u]
    · rw [map_smul, Module.Basis.repr_self]; simp
    · intro b _ hb
      rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, if_neg, smul_zero]
      intro h; apply hb; simpa using h
    · simp
  · funext s'
    have h1 := hr t
    rw [basis_eq hD] at h1
    have h2 := congrFun (congrFun (Mr_higher hδ le_rfl h1) t) s'
    rw [map_sub, map_mul, map_sum, Matrix.sub_apply, Matrix.zero_apply, sub_eq_zero, Matrix.mul_apply,
      Matrix.sum_apply] at h2
    have hg := gam_ne (n := n) (path_good t)
    have e1 : ∀ w, Mr hδ l (murphy S δ n ⟨l, (t, t)⟩) t w = gam n (path t) * Bm S hδ n l t w := by
      intro w; rw [KF, Bm_diag, mul_one]
    have e2 : ∀ v, Mr hδ l (r v • murphy S δ n ⟨l, (t, v)⟩) t s' = gam n (path t) * (algebraMap S F (r v) * Bm S hδ n l v s') := by
      intro v; rw [map_smul, Matrix.smul_apply, KF, Bm_diag, mul_one, Algebra.smul_def]; ring
    simp only [e1, e2, mul_assoc] at h2
    rw [← Finset.mul_sum, ← Finset.mul_sum] at h2
    exact (mul_left_cancel₀ hg h2).symm

omit hinj in
theorem gram_eq {D : CellDatum (R := S) (A := TL S δ n) (T := Tab n)} (hD : IsMurphyDatum S δ n D)
    (l : Fin (n/2+1)) (t u : Tab n l) : algebraMap S F (gramEntry D l t u) =
      ∑ s, Bm S hδ n l t s * gam n (path s) * Bm S hδ n l u s := by
  obtain ⟨r, -, h2, h3⟩ := row hδ hD l t (D.basis ⟨l, (u, t)⟩)
  unfold gramEntry
  rw [h2]
  have h4 : (fun v => algebraMap S F (r v)) =
      fun v => if v = t then (∑ s, Bm S hδ n l t s * gam n (path s) * Bm S hδ n l u s) else 0 := by
    apply Bm_inj hδ
    rw [h3, basis_eq hD]
    funext s'
    simp only [Matrix.vecMul, dotProduct, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [KF]; ring
  have := congrFun h4 t
  simpa using this

omit hinj in
include hδ in
theorem gramDet_eq {D : CellDatum (R := S) (A := TL S δ n) (T := Tab n)} (hD : IsMurphyDatum S δ n D)
    (l : Fin (n/2+1)) : algebraMap S F (gramDet D l) = ∏ t : Tab n l, gam n (path t) := by
  unfold gramDet
  refine (RingHom.map_det (algebraMap S F) (show Matrix (Tab n l) (Tab n l) S from gramEntry D l)).trans ?_
  have : (algebraMap S F).mapMatrix (gramEntry D l) =
      Bm S hδ n l * Matrix.diagonal (fun t => gam n (path t)) * (Bm S hδ n l).transpose := by
    ext t u
    refine (gram_eq hδ hD l t u).trans ?_
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  have h2 := congrArg Matrix.det this
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Bm_det, Matrix.det_diagonal, one_mul, mul_one] at h2
  convert h2

end

theorem hR : algebraMap R F Polynomial.X = xF := rfl
theorem hF : algebraMap F F xF = xF := rfl
theorem iR : Function.Injective (algebraMap R F) := IsFractionRing.injective R F
theorem iF : Function.Injective (algebraMap F F) := fun _ _ h => h

end TLG

namespace TLG
open TemperleyLieb.Gram
open QAlgorithms.Papers.Independent.Support21.P08
open QAlgorithms.Papers.Independent.Renew46.P16 (CellIndex)

/-! ### contents -/
theorem r_eq {n : ℕ} {f : Fin (n/2+1)} (t : Tab n f) (k : ℕ) (hk : k ≤ n) :
    algebraMap R F (r t k) = ct k (path t) := by
  have hg := path_good t
  unfold r
  by_cases h2 : k < 2
  · rw [if_pos (Or.inl h2), map_zero]
    interval_cases k
    · rfl
    · have h1 : path t 1 = 0 := by have := good_u hg 1; omega
      simp [ct, h1, hg.1, ze10]
  · rw [if_neg (by omega)]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have a := hg.2 j
    have a1 := good_u hg (j+1)
    simp only [ct]
    rw [path_of_le t hk, path_of_le t (by omega)] at *
    simp only [cupStep, Nat.add_sub_cancel]
    by_cases h : cups t (j+1) = cups t j + 1
    · simp only [h, decide_true, if_true]
      unfold ze P xF
      simp only [← map_mul, ← map_sub]
      congr 1
      rw [Nat.add_sub_cancel, show j + 1 - (cups t j + 1) + 1 = j - cups t j + 1 by omega]; ring
    · have h' : cups t (j+1) = cups t j := by omega
      simp only [h', show ¬ (cups t j = cups t j + 1) by omega, decide_false, if_false]
      unfold ze P xF
      simp only [← map_mul, ← map_sub]
      congr 1
      rw [show j + 1 - cups t j = j - cups t j + 1 by omega]
      simp; ring

theorem zt_eq {n : ℕ} {f : Fin (n/2+1)} (t : Tab n f) (k : ℕ) (hk : k ≤ n) :
    algebraMap R F (zt t k) = ze k (path t k) := by
  induction k with
  | zero =>
    unfold zt; rw [(path_good t).1, ze0]; simp [r]
  | succ k ih =>
    have h : zt t (k+1) = r t (k+1) + Polynomial.X * zt t k := by
      unfold zt
      rw [Finset.sum_range_succ', add_comm, Finset.mul_sum]
      congr 1
      · simp
      · refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [← mul_assoc, ← pow_succ', show k + 1 - (i+1) = k - i by omega]
    rw [h, map_add, map_mul, ih (by omega), r_eq t _ hk]
    simp only [ct]; unfold xF; ring

section
variable {S : Type*} [CommRing S] [Algebra S F] {δ : S} (hδ : algebraMap S F δ = xF) {n : ℕ}
variable (hinj : Function.Injective (algebraMap S F))

theorem tri_row {D : CellDatum (R := S) (A := TL S δ n) (T := Tab n)} (hD : IsMurphyDatum S δ n D)
    (l : Fin (n/2+1)) (t : Tab n l) (x : TL S δ n) (d : Tab n l → F) (hx : Mr hδ l x = Matrix.diagonal d) :
    ∃ r : Tab n l → S, (∀ v, ¬ t ≤ v → algebraMap S F (r v) = 0) ∧ algebraMap S F (r t) = d t ∧
      (∀ s, D.basis ⟨l, (s, t)⟩ * x - ∑ v, r v • D.basis ⟨l, (s, v)⟩ ∈ higherSpan (R := S) D.basis l) ∧
      Matrix.vecMul (fun v => algebraMap S F (r v)) (Bm S hδ n l) = Matrix.vecMul (Bm S hδ n l t) (Mr hδ l x) := by
  obtain ⟨r, h1, -, h3⟩ := row hδ hD l t x
  have h4 : ∀ v, algebraMap S F (r v) = ∑ w, Bm S hδ n l t w * d w * (Bm S hδ n l)⁻¹ w v := by
    intro v
    have := congrArg (fun z => Matrix.vecMul z (Bm S hδ n l)⁻¹) h3
    simp only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (Bm_unit hδ l), Matrix.vecMul_one] at this
    have := congrFun this v
    rw [this, hx, ← Matrix.vecMul_vecMul, show Matrix.vecMul (Bm S hδ n l t) (Matrix.diagonal d) =
      fun w => Bm S hδ n l t w * d w from funext (fun w => Matrix.vecMul_diagonal _ _ _)]
    rfl
  refine ⟨r, ?_, ?_, h1, h3⟩
  · intro v hv
    rw [h4]
    apply Finset.sum_eq_zero
    intro w _
    by_cases a : Bm S hδ n l t w = 0
    · rw [a]; ring
    · by_cases b : (Bm S hδ n l)⁻¹ w v = 0
      · rw [b]; ring
      · exact absurd ((Bm_tri hδ t w a).trans ((Bi_tri hδ w v).1 b)) hv
  · rw [h4, Finset.sum_eq_single t]
    · rw [Bm_diag, (Bi_tri hδ t t).2]; ring
    · intro w _ hw
      by_cases a : Bm S hδ n l t w = 0
      · rw [a]; ring
      · by_cases b : (Bm S hδ n l)⁻¹ w t = 0
        · rw [b]; ring
        · exact absurd (le_antisymm ((Bi_tri hδ w t).1 b) (Bm_tri hδ t w a)) hw
    · simp

omit [Algebra S F] in
theorem sum_split {f : Fin (n/2+1)} {M : Type*} [AddCommGroup M] [Module S M] (t : Tab n f) (r : Tab n f → S)
    (h : ∀ v, ¬ t ≤ v → r v = 0) (g : Tab n f → M) (inst : DecidablePred (fun v : Tab n f => t < v)) :
    ∑ v, r v • g v = r t • g t + ∑ v ∈ Finset.univ.filter (fun v => t < v), r v • g v := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t)]
  congr 1
  symm
  apply Finset.sum_subset
  · intro v hv
    simp only [Finset.mem_filter] at hv
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact ne_of_gt hv.2
  · intro v hv hv2
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv2
    rw [h v (fun h' => hv2 (lt_of_le_of_ne h' (Ne.symm hv))), zero_smul]

theorem st_fixed (x : TL S δ n) (d : ∀ f : Fin (n/2+1), Tab n f → F)
    (hinj : Function.Injective (algebraMap S F))
    (hx : ∀ f, Mr hδ f x = Matrix.diagonal (d f)) : st S δ n x = x := by
  apply faithful hδ hinj
  intro g
  ext s t
  have h1 := Mr_adj hδ x t s
  have hg := gam_ne (n := n) (path_good t)
  rw [hx] at h1 ⊢
  apply mul_right_cancel₀ hg
  rw [h1]
  by_cases h : s = t
  · subst h; rfl
  · rw [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (Ne.symm h)]; simp

/-- the JM family -/
noncomputable def JF {D : CellDatum (R := S) (A := TL S δ n) (T := Tab n)} (hD : IsMurphyDatum S δ n D)
    (c : CellTableau (Fin (n/2+1)) (Tab n) → Fin (n+1) → S)
    (hc : ∀ f (t : Tab n f) (k : Fin (n+1)), algebraMap S F (c ⟨f, t⟩ k) = ct k (path t)) :
    JMFamily D (n+1) where
  L := fun k => JM S δ n k
  content := c
  commuting := by
    intro i j
    apply faithful hδ hinj
    intro g
    rw [map_mul, map_mul, Mr_JM hδ _ (by omega), Mr_JM hδ _ (by omega), Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    congr 1; funext t; ring
  fixed := by
    intro i
    rw [star_eq hD]
    exact st_fixed hδ _ _ hinj (fun f => Mr_JM hδ i (by omega))
  triangular := by
    intro l t i
    obtain ⟨r, h1, h2, h3, -⟩ := tri_row hδ hD l t _ _ (Mr_JM hδ i (by omega))
    refine ⟨r, fun s => ?_⟩
    have h4 : r t = c ⟨l, t⟩ i := hinj (by rw [h2, hc])
    have h5 := h3 s
    rw [sum_split t r (fun v hv => hinj (by rw [h1 v hv, map_zero])) (fun v => D.basis ⟨l, (s, v)⟩) (Classical.decPred _), h4, ← sub_sub] at h5
    convert h5

theorem rho_faithful (hinj : Function.Injective (algebraMap S F)) {x y : TL S δ n}
    (h : ∀ φ t, Good t → rho hδ n x φ t = rho hδ n y φ t) : x = y := by
  apply faithful hδ hinj
  intro g; ext t s
  rw [Mr_apply, Mr_apply]; exact h _ _ (path_good t)

include hδ hinj in
theorem z_comm_e (k i : ℕ) (hk : k ≤ n) (hi : i ≠ k) :
    zJM S δ n k * e S δ n i = e S δ n i * zJM S δ n k := by
  by_cases h : 1 ≤ i ∧ i < n
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    apply rho_faithful hδ hinj
    intro φ t ht
    rw [rho_mul, rho_mul, zJM_diag hδ k hk _ t ht, rho_e hδ j h.2, rho_e hδ j h.2,
      Op_congr (fun s hs => zJM_diag hδ k hk φ s hs), Op_stage (Ne.symm hi) (ze k)]
  · rw [e_out h]; simp

omit [Algebra S F] in
theorem JM_eq_z (i : ℕ) (hi : 1 ≤ i) : JM S δ n i = zJM S δ n i - δ • zJM S δ n (i-1) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [zJM_succ]; simp

theorem P_id2 (a b : ℕ) : P (a+1) * P (b+1) - P a * P b = P (a+b+1) := by
  induction a generalizing b with
  | zero => rw [P0, P1]; simp
  | succ a ih =>
    have := ih (b+1)
    rw [show a + 1 + b + 1 = a + (b + 1) + 1 by ring, ← this, Prec, Prec]; ring

theorem o3 (j : ℕ) (hj : j + 3 ≤ n) (φ t) (ht : Good t) :
    rho hδ n (e S δ n (j+2) * e S δ n (j+1) * JM S δ n (j+2) * e S δ n (j+2)) φ t =
      (P (j+2) + ze j (t j) - xF * ze (j+1) (t (j+1))) * Op (j+1) φ t := by
  have T := JM_diag hδ (n := n) (j+2) (by omega)
  have o3 : rho hδ n (e S δ n (j+2) * e S δ n (j+1) * JM S δ n (j+2) * e S δ n (j+2)) φ =
      Op (j+1) (fun s => ze (j+2) (s (j+2)) * Op j (Op (j+1) φ) s) -
        xF • Op (j+1) (Op j (Op (j+1) (fun s => ze (j+1) (s (j+1)) * φ s))) := by
    rw [rho_mul, rho_mul, rho_mul, rho_e hδ (j+1) (by omega), rho_e hδ (j+1) (by omega), rho_e hδ j (by omega)]
    have e1 : Op j (rho hδ n (JM S δ n (j+2)) (Op (j+1) φ)) =
        (fun s => ze (j+2) (s (j+2)) * Op j (Op (j+1) φ) s) -
          xF • Op j (Op (j+1) (fun s => ze (j+1) (s (j+1)) * φ s)) := by
      rw [Op_congr (fun s hs => T (Op (j+1) φ) s hs), Op_stage (by omega) (ze (j+1))]
      have : (fun s => ct (j+2) s * Op (j+1) φ s) =
          (fun s => ze (j+2) (s (j+2)) * Op (j+1) φ s) - xF • (fun s => ze (j+1) (s (j+1)) * Op (j+1) φ s) := by
        funext s; simp only [ct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [this, ← OpL_apply, map_sub, map_smul, OpL_apply, OpL_apply, Op_stage (by omega) (ze (j+2))]
    rw [e1, ← OpL_apply (j+1), map_sub, map_smul]; rfl
  rw [o3, Op_b2]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [Op_stage (by omega) (ze (j+1))]
  beta_reduce
  by_cases hw : t (j+3) = t (j+1) + 1
  · rw [Op_braid2 j φ (ze (j+2)) t ht hw]
    have a0 := ht.2 j
    have a1 := good_u ht (j+1)
    have a2 := good_u ht (j+3)
    have : (if t (j+1) = t j then ze (j+2) (t (j+1) + 1) else ze (j+2) (t (j+1))) = P (j+2) + ze j (t j) := by
      split_ifs with h
      · rw [h]; unfold ze
        have := P_id2 (t j) (j - t j + 1)
        rw [show t j + (j - t j + 1) + 1 = j + 2 by omega] at this
        rw [← this, show j + 2 - (t j + 1) + 1 = j - t j + 1 + 1 by omega]; ring
      · have h1 : t (j+1) = t j + 1 := by omega
        rw [h1]; unfold ze
        have := P_id2 (t j) (j - t j + 1)
        rw [show t j + (j - t j + 1) + 1 = j + 2 by omega] at this
        rw [← this, show j + 2 - (t j + 1) + 1 = j - t j + 1 + 1 by omega]; ring
    rw [this]; ring
  · have hz : ∀ ψ : (ℕ → ℕ) → F, Op (j+1) ψ t = 0 := fun ψ => Op_neg (fun h => hw h.2)
    rw [hz, hz]; ring

end
end TLG

namespace TLG
open TemperleyLieb.Gram
theorem exists_R (n : ℕ) : ∃ D : RDatum n, IsMurphyDatum R Polynomial.X n D := ⟨_, MD_murphy hR iR⟩
end TLG

namespace TLG
open TemperleyLieb.Gram
open QAlgorithms.Papers.Independent.Support21.P08
open QAlgorithms.Papers.Independent.Renew46.P16 (CellIndex)

section
variable {n : ℕ}

/-- the unitriangular matrix over the field -/
noncomputable abbrev BF (n : ℕ) (f : Fin (n/2+1)) : Matrix (Tab n f) (Tab n f) F := Bm F hF n f
noncomputable abbrev MF (f : Fin (n/2+1)) (x : TL F xF n) : Matrix (Tab n f) (Tab n f) F := Mr hF f x

/-- cell action in the seminormal coordinates -/
theorem cellAct_B {D : FDatum n} (hD : IsMurphyDatum F xF n D) (f : Fin (n/2+1)) (v : Tab n f → F) (x : TL F xF n) :
    Matrix.vecMul (cellAct D f v x) (BF n f) = Matrix.vecMul (Matrix.vecMul v (BF n f)) (MF f x) := by
  have hne : Nonempty (Tab n f) := ⟨tl f⟩
  choose r h1 h2 h3 using fun t => row hF hD f t x
  have e : cellAct D f v x = fun u => ∑ t, v t * r t u := by
    unfold cellAct
    rw [dif_pos hne]
    funext u
    exact Finset.sum_congr rfl (fun t _ => by rw [h2])
  rw [e]
  funext s
  have h4 : ∀ t, ∑ u, r t u * BF n f u s = ∑ w, BF n f t w * MF f x w s := fun t => congrFun (h3 t) s
  simp only [Matrix.vecMul, dotProduct]
  calc ∑ u, (∑ t, v t * r t u) * BF n f u s = ∑ t, v t * ∑ u, r t u * BF n f u s := by
        simp only [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
    _ = ∑ t, v t * ∑ w, BF n f t w * MF f x w s := by simp only [h4]
    _ = _ := by
        simp only [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

theorem cellForm_B {D : FDatum n} (hD : IsMurphyDatum F xF n D) (f : Fin (n/2+1)) (v w : Tab n f → F) :
    cellForm D f v w = ∑ s, Matrix.vecMul v (BF n f) s * Matrix.vecMul w (BF n f) s * gam n (path s) := by
  have hg : ∀ t u, gramEntry D f t u = ∑ s, BF n f t s * gam n (path s) * BF n f u s := fun t u => gram_eq hF hD f t u
  unfold cellForm
  simp only [hg, Matrix.vecMul, dotProduct, Finset.sum_mul, Finset.mul_sum]
  calc _ = ∑ t, ∑ s, ∑ u, v t * w u * (BF n f t s * gam n (path s) * BF n f u s) :=
        Finset.sum_congr rfl (fun t _ => Finset.sum_comm)
    _ = ∑ s, ∑ t, ∑ u, v t * w u * (BF n f t s * gam n (path s) * BF n f u s) := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl (fun s _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun t _ => ?_))
        ring

/-- separation of the contents -/
theorem sep {f : Fin (n/2+1)} {t s : Tab n f} (h : ∀ k ≤ n, ct k (path s) = ct k (path t)) : s = t := by
  apply path_inj
  have key : ∀ k, k ≤ n → path s k = path t k := by
    intro k
    induction k with
    | zero => intro _; rw [(path_good s).1, (path_good t).1]
    | succ k ih =>
      intro hk
      have ih := ih (by omega)
      have h1 := h (k+1) hk
      simp only [ct] at h1
      rw [ih] at h1
      have h2 : ze (k+1) (path s (k+1)) = ze (k+1) (path t (k+1)) := sub_left_injective h1
      have a := (path_good s).2 k
      have b := (path_good t).2 k
      have a1 := good_u (path_good s) (k+1)
      have b1 := good_u (path_good t) (k+1)
      rw [ih] at a
      have hne : 2 * (path t k + 1) ≤ k + 1 → ze (k+1) (path t k + 1) ≠ ze (k+1) (path t k) := by
        intro hc heq
        have := P_id (path t k) (k + 1 - 2 * path t k)
        apply P_ne (k + 1 - 2 * path t k) (by omega)
        rw [← this]
        unfold ze at heq
        rw [show k + 1 - (path t k + 1) + 1 = path t k + (k + 1 - 2 * path t k) by omega,
          show k + 1 - path t k + 1 = path t k + (k + 1 - 2 * path t k) + 1 by omega] at heq
        rw [heq, sub_self]
      rcases a.1 with a2 | a2 <;> rcases b.1 with b2 | b2
      · rw [a2, b2]
      · rw [a2, b2] at h2; exact absurd h2.symm (hne (by omega))
      · rw [a2, b2] at h2; exact absurd h2 (hne (by omega))
      · rw [a2, b2]
  funext k
  by_cases hk : k ≤ n
  · exact key k hk
  · rw [path_ge s (by omega), path_ge t (by omega)]

theorem proj_diag {D : FDatum n} (J : JMFamily D (n+1)) (hJ : IsPaperJMFamily n D J) (f : Fin (n/2+1)) (t : Tab n f) :
    MF f (jmSpectralProjector J ⟨f, t⟩) = Matrix.diagonal (fun s => if s = t then 1 else 0) := by
  classical
  obtain ⟨hL, hC⟩ := hJ
  have hc : ∀ (s : Tab n f) (k : Fin (n+1)), J.content ⟨f, s⟩ k = ct k (path s) := by
    intro s k; rw [hC]; exact r_eq s k (by omega)
  -- the scalar function
  let q : Fin (n+1) → F → (Tab n f → F) := fun i c s => (ct i (path t) - c)⁻¹ * (ct i (path s) - c)
  let l : Fin (n+1) → List F := fun i => ((contents J i).erase (J.content ⟨f, t⟩ i)).toList
  have h1 : MF f (jmSpectralProjector J ⟨f, t⟩) =
      Matrix.diagonal (List.ofFn (fun i => ((l i).map (q i)).prod)).prod := by
    have hq : ∀ i c, Mr hF f ((J.content ⟨f, t⟩ i - c)⁻¹ • (J.L i - algebraMap F (TL F xF n) c)) =
        Matrix.diagonalRingHom (Tab n f) F (q i c) := by
      intro i c
      rw [map_smul, map_sub, hL, Mr_JM hF i (by omega), AlgHom.commutes, hc]
      ext a b
      rw [Matrix.smul_apply, Matrix.sub_apply, Matrix.algebraMap_matrix_apply]
      show _ = Matrix.diagonal (q i c) a b
      by_cases h : a = b
      · subst h; simp [q]
      · simp [h]
    unfold MF jmSpectralProjector
    rw [map_list_prod]
    show _ = Matrix.diagonalRingHom (Tab n f) F _
    rw [map_list_prod, List.map_ofFn, List.map_ofFn]
    congr 2
    funext i
    simp only [Function.comp]
    rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
    congr 1
    convert List.map_congr_left (fun c _ => hq i c) using 3
    · rfl
    · rfl
    · congr
      exact Subsingleton.elim _ _
  rw [h1]
  congr 1
  funext s
  have h2 : (List.ofFn (fun i => ((l i).map (q i)).prod)).prod s =
      (List.ofFn (fun i => ((l i).map (fun c => q i c s)).prod)).prod := by
    have gen : ∀ L : List (Tab n f → F), L.prod s = (L.map (fun g => g s)).prod := by
      intro L
      induction L with
      | nil => rfl
      | cons a L ih => rw [List.prod_cons, Pi.mul_apply, ih, List.map_cons, List.prod_cons]
    rw [gen, List.map_ofFn]
    congr 2
    funext i
    simp only [Function.comp]
    rw [gen, List.map_map]; rfl
  rw [h2]
  by_cases hs : s = t
  · subst hs
    rw [if_pos rfl]
    apply List.prod_eq_one
    intro x hx
    rw [List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    apply List.prod_eq_one
    intro y hy
    rw [List.mem_map] at hy
    obtain ⟨c, hc', rfl⟩ := hy
    simp only [l, Finset.mem_toList, Finset.mem_erase] at hc'
    rw [hc] at hc'
    exact inv_mul_cancel₀ (sub_ne_zero.2 (Ne.symm hc'.1))
  · rw [if_neg hs]
    have : ∃ k ≤ n, ct k (path s) ≠ ct k (path t) := by
      by_contra h
      push Not at h
      exact hs (sep h)
    obtain ⟨k, hk, hne⟩ := this
    apply List.prod_eq_zero
    rw [List.mem_ofFn]
    refine ⟨⟨k, by omega⟩, ?_⟩
    apply List.prod_eq_zero
    rw [List.mem_map]
    refine ⟨ct k (path s), ?_, by simp [q]⟩
    simp only [l, Finset.mem_toList, Finset.mem_erase]
    rw [hc]
    refine ⟨hne, ?_⟩
    unfold contents
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨⟨f, s⟩, hc s _⟩

/-- seminormal vectors are the standard vectors in the `Bm`-coordinates -/
theorem semi_B {D : FDatum n} (hD : IsMurphyDatum F xF n D) (J : JMFamily D (n+1)) (hJ : IsPaperJMFamily n D J)
    (f : Fin (n/2+1)) (t : Tab n f) :
    Matrix.vecMul (seminormalVector J f t) (BF n f) = fun s => if s = t then 1 else 0 := by
  unfold seminormalVector
  rw [cellAct_B hD, proj_diag J hJ]
  funext s
  rw [Matrix.vecMul_diagonal]
  by_cases h : s = t
  · subst h
    rw [if_pos rfl, mul_one]
    simp only [Matrix.vecMul, dotProduct, cellVector, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq' Finset.univ s]
    simp [BF, Bm_diag]
  · rw [if_neg h, mul_zero]

theorem semi_eq {D : FDatum n} (hD : IsMurphyDatum F xF n D) (J : JMFamily D (n+1)) (hJ : IsPaperJMFamily n D J)
    (f : Fin (n/2+1)) (t : Tab n f) : seminormalVector J f t = (BF n f)⁻¹ t := by
  apply Bm_inj hF
  rw [semi_B hD J hJ]
  have h := Matrix.nonsing_inv_mul _ (Bm_unit hF f)
  funext s
  have := congrFun (congrFun h t) s
  rw [Matrix.mul_apply] at this
  simp only [Matrix.vecMul, dotProduct]
  rw [this, Matrix.one_apply]
  simp only [eq_comm]

/-- the coordinates `v ↦ v B` -/
noncomputable def coordE (f : Fin (n/2+1)) : (Tab n f → F) ≃ₗ[F] (Tab n f → F) where
  toFun v := Matrix.vecMul v (BF n f)
  invFun v := Matrix.vecMul v (BF n f)⁻¹
  map_add' v w := Matrix.add_vecMul _ _ _
  map_smul' c v := Matrix.smul_vecMul _ _ _
  left_inv v := by
    dsimp only
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (Bm_unit hF f), Matrix.vecMul_one]
  right_inv v := by
    dsimp only
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (Bm_unit hF f), Matrix.vecMul_one]

theorem ex_basis {D : FDatum n} (hD : IsMurphyDatum F xF n D) (J : JMFamily D (n+1)) (hJ : IsPaperJMFamily n D J)
    (f : Fin (n/2+1)) : ∃ B : Module.Basis (Tab n f) F (Tab n f → F), (∀ t, B t = seminormalVector J f t) ∧
      ∀ v s, B.repr v s = Matrix.vecMul v (BF n f) s := by
  refine ⟨Module.Basis.ofEquivFun (coordE f), fun t => ?_, fun v s => rfl⟩
  apply (coordE f).injective
  rw [Module.Basis.coe_ofEquivFun, LinearEquiv.apply_symm_apply]
  refine Eq.trans ?_ (semi_B hD J hJ f t).symm
  funext s
  rw [Pi.single_apply]

theorem repr_B {D : FDatum n} (hD : IsMurphyDatum F xF n D) (J : JMFamily D (n+1)) (hJ : IsPaperJMFamily n D J)
    (f : Fin (n/2+1)) (B : Module.Basis (Tab n f) F (Tab n f → F)) (hB : ∀ t, B t = seminormalVector J f t) (v s) :
    B.repr v s = Matrix.vecMul v (BF n f) s := by
  obtain ⟨B', h1, h2⟩ := ex_basis hD J hJ f
  have : B = B' := Module.Basis.eq_of_apply_eq (fun t => by rw [hB, h1])
  rw [this, h2]

theorem repr_act {D : FDatum n} (hD : IsMurphyDatum F xF n D) (J : JMFamily D (n+1)) (hJ : IsPaperJMFamily n D J)
    (f : Fin (n/2+1)) (B : Module.Basis (Tab n f) F (Tab n f → F)) (hB : ∀ t, B t = seminormalVector J f t)
    (t s : Tab n f) (x : TL F xF n) :
    B.repr (cellAct D f (seminormalVector J f t) x) s = MF f x t s := by
  rw [repr_B hD J hJ f B hB, cellAct_B hD, semi_B hD J hJ]
  simp [Matrix.vecMul, dotProduct]

theorem norm_B {D : FDatum n} (hD : IsMurphyDatum F xF n D) (J : JMFamily D (n+1)) (hJ : IsPaperJMFamily n D J)
    (f : Fin (n/2+1)) (s t : Tab n f) :
    cellForm D f (seminormalVector J f s) (seminormalVector J f t) = if s = t then gam n (path t) else 0 := by
  rw [cellForm_B hD, semi_B hD J hJ, semi_B hD J hJ]
  by_cases h : s = t
  · subst h; simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro u _
    by_cases h1 : u = s
    · subst h1; simp [h]
    · simp [h1]

theorem ex_F (n : ℕ) : ∃ D : FDatum n, IsMurphyDatum F xF n D ∧ ∃ J : JMFamily D (n+1), IsPaperJMFamily n D J := by
  refine ⟨_, MD_murphy hF iF, JF hF iF (MD_murphy hF iF) (fun x k => rF x.2 k)
    (fun f t k => r_eq t k (by omega)), fun k => rfl, fun f t k => rfl⟩

/-- shape of a pair with nonzero off-diagonal coefficient -/
theorem pair {f : Fin (n/2+1)} {j : ℕ} (hj : j + 1 < n) {s t : Tab n f} (hst : s < t)
    (h : MF f (e F xF n (j+1)) t s ≠ 0) :
    Good (path t) ∧ path t (j+2) = path t j + 1 ∧ 2 * path t j + 1 ≤ j ∧
      path t = Function.update (path t) (j+1) (path t j + 1) ∧ path s = Function.update (path t) (j+1) (path t j) ∧
      cups t (j+1) = path t j + 1 := by
  rw [show MF f (e F xF n (j+1)) t s = _ from Mr_e hF j hj t s] at h
  obtain ⟨hg, hw, hs⟩ := Op_ind_ne h
  have a := (hg.2 j).1
  have hle := (le_iff_path s t).1 hst.le
  have hne : path s ≠ path t := fun h => (ne_of_lt hst) (path_inj h)
  have a1 := good_u hg (j+1)
  have hv : path t (j+1) = path t j + 1 := by
    rcases a with a | a
    · exfalso
      rcases hs with hs | ⟨hs, -⟩
      · apply hne; rw [hs, Function.update_eq_self_iff]; exact a.symm
      · have := hle (j+1); rw [hs, Function.update_self] at this; omega
    · exact a
  refine ⟨hg, hw, by omega, ?_, ?_, ?_⟩
  · rw [eq_comm, Function.update_eq_self_iff]; exact hv.symm
  · rcases hs with hs | ⟨hs, -⟩
    · exact hs
    · exfalso; apply hne; rw [hs, Function.update_eq_self_iff]; exact hv.symm
  · rw [← path_of_le t (by omega)]; exact hv

end
end TLG

open TemperleyLieb.Gram

open QAlgorithms.Papers.Independent.Support21.P08
open scoped BigOperators
attribute [local instance] Classical.propDecidable Classical.decEq

theorem solution (n : ℕ) (hn : 1 ≤ n) :
    ∃ D : FDatum n, IsMurphyDatum F xF n D ∧
      ∃ J : JMFamily D (n + 1), IsPaperJMFamily n D J ∧
        ∀ f : Fin (n / 2 + 1),
          (∀ t : Tab n f, ∃ a : Tab n f → F,
            seminormalVector J f t = cellVector f t +
              ∑ u ∈ Finset.univ.filter (fun u : Tab n f => t < u),
                a u • cellVector f u) ∧
          (∃ B : Module.Basis (Tab n f) F (Tab n f → F),
            ∀ t, B t = seminormalVector J f t) ∧
          (∀ s t : Tab n f, s ≠ t →
            cellForm D f (seminormalVector J f s) (seminormalVector J f t) = 0) ∧
          (∀ (t : Tab n f) (k : Fin (n + 1)),
            cellAct D f (seminormalVector J f t) (JM F xF n k) =
              rF t k • seminormalVector J f t ∧
            cellAct D f (seminormalVector J f t) (zJM F xF n k) =
              ztF t k • seminormalVector J f t) := by 
  obtain ⟨D, hD, J, hJ⟩ := TLG.ex_F n
  refine ⟨D, hD, J, hJ, fun f => ⟨?_, ?_, ?_, ?_⟩⟩
  · intro t
    refine ⟨(TLG.BF n f)⁻¹ t, ?_⟩
    have hB := TLG.Bi_tri (S := F) (n := n) TLG.hF t
    have h := TLG.sum_split (S := F) t ((TLG.BF n f)⁻¹ t) (fun v hv => by
      by_contra h; exact hv ((hB v).1 h)) (fun v => cellVector (K := F) f v) (fun _ => Classical.propDecidable _)
    rw [show (TLG.BF n f)⁻¹ t t = 1 from (hB t).2, one_smul] at h
    rw [TLG.semi_eq hD J hJ, ← h]
    funext u
    rw [Finset.sum_apply, Finset.sum_eq_single u]
    · simp [cellVector]
    · intro b _ hb; simp [cellVector, Ne.symm hb]
    · simp
  · obtain ⟨B, hB, -⟩ := TLG.ex_basis hD J hJ f
    exact ⟨B, hB⟩
  · intro s t hst
    rw [TLG.norm_B hD J hJ, if_neg hst]
  · intro t k
    constructor
    · apply TLG.Bm_inj TLG.hF
      rw [show Matrix.vecMul (cellAct D f (seminormalVector J f t) (JM F xF n k)) (TLG.Bm F TLG.hF n f) = _ from
        TLG.cellAct_B hD f _ _, Matrix.smul_vecMul, TLG.semi_B hD J hJ, show TLG.MF f (JM F xF n k) = _ from
        TLG.Mr_JM TLG.hF (k:ℕ) (by omega)]
      funext s
      rw [Matrix.vecMul_diagonal, Pi.smul_apply, show rF t (k:ℕ) = _ from TLG.r_eq t k (by omega)]
      by_cases h : s = t
      · subst h; simp
      · simp [h]
    · apply TLG.Bm_inj TLG.hF
      rw [show Matrix.vecMul (cellAct D f (seminormalVector J f t) (zJM F xF n k)) (TLG.Bm F TLG.hF n f) = _ from
        TLG.cellAct_B hD f _ _, Matrix.smul_vecMul, TLG.semi_B hD J hJ, show TLG.MF f (zJM F xF n k) = _ from
        TLG.Mr_zJM TLG.hF (k:ℕ) (by omega)]
      funext s
      rw [Matrix.vecMul_diagonal, Pi.smul_apply, show ztF t (k:ℕ) = _ from TLG.zt_eq t k (by omega)]
      by_cases h : s = t
      · subst h; simp
      · simp [h]
