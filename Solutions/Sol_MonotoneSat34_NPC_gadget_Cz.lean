import Definitions.Def_MonotoneSat34_NPC_Languages
import Definitions.Def_MonotoneSat34_NPC_GadgetCz

open MonotoneSat34.NPC CookLevin

set_option maxHeartbeats 0 in
theorem key_aux (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 : Bool)
 (h :   (x0 = true ∨ x1 = true ∨ x2 = true) ∧
    (x0 = true ∨ x3 = true ∨ x2 = true) ∧
      (x1 = false ∨ x3 = false ∨ x4 = false) ∧
        (x1 = false ∨ x3 = false ∨ x5 = false) ∧
          (x1 = false ∨ x3 = false ∨ x6 = false) ∧
            (x4 = true ∨ x5 = true ∨ x6 = true) ∧
              (x7 = false ∨ x8 = false ∨ x4 = false) ∧
                (x7 = false ∨ x8 = false ∨ x5 = false) ∧
                  (x7 = false ∨ x8 = false ∨ x6 = false) ∧
                    (x7 = true ∨ x9 = true ∨ x10 = true) ∧
                      (x8 = true ∨ x9 = true ∨ x10 = true) ∧
                        (x0 = false ∨ x9 = false ∨ x11 = false) ∧
                          (x0 = false ∨ x10 = false ∨ x11 = false) ∧
                            (x11 = true ∨ x2 = true ∨ x12 = true) ∧
                              (x13 = false ∨ x14 = false ∨ x9 = false) ∧
                                (x13 = false ∨ x14 = false ∨ x10 = false) ∧
                                  (x15 = true ∨ x16 = true ∨ x13 = true) ∧
                                    (x15 = true ∨ x16 = true ∨ x14 = true) ∧
                                      (x12 = false ∨ x15 = false ∨ x17 = false) ∧
                                        (x12 = false ∨ x16 = false ∨ x17 = false) ∧
                                          (x11 = true ∨ x17 = true ∨ x18 = true) ∧
                                            (x18 = false ∨ x15 = false ∨ x19 = false) ∧
                                              (x18 = false ∨ x16 = false ∨ x19 = false) ∧
                                                (x19 = true ∨ x17 = true ∨ x20 = true) ∧
                                                  (x20 = false ∨ x18 = false ∨ x12 = false)) :
    x2 = true := by
    cases x2 with
    | true => rfl
    | false =>
      simp at h
      cases x0 <;> (try simp at h) <;> cases x11 <;> (try simp at h) <;> cases x12 <;> (try simp at h) <;>
      cases x9 <;> (try simp at h) <;> cases x10 <;> (try simp at h) <;> cases x1 <;> (try simp at h) <;> cases x3 <;> (try simp at h) <;>
      cases x15 <;> (try simp at h) <;> cases x16 <;> (try simp at h) <;> cases x17 <;> (try simp at h) <;>
      cases x18 <;> (try simp at h) <;> cases x19 <;> (try simp at h) <;> cases x20 <;> (try simp at h) <;>
      cases x4 <;> (try simp at h) <;> cases x5 <;> (try simp at h) <;> cases x6 <;> (try simp at h) <;>
      cases x7 <;> (try simp at h) <;> cases x8 <;> (try simp at h) <;> cases x13 <;> (try simp at h) <;> cases x14 <;> (try simp at h)

theorem force_pos (α : Assignment) (h : Satisfies α gadgetCz) : α CzVar.z = true := by
  simp only [Satisfies, gadgetCz, satisfiesClause_iff, List.mem_cons, forall_eq_or_imp,
    List.not_mem_nil, satisfiesLiteral, CzVar.u, CzVar.w, CzVar.z, CzVar.v, CzVar.g, CzVar.h,
    CzVar.i, CzVar.m, CzVar.n, CzVar.a, CzVar.b, CzVar.r, CzVar.f, CzVar.d, CzVar.e, CzVar.p,
    CzVar.q, CzVar.c, CzVar.j, CzVar.k, CzVar.ℓ] at h
  simp at h
  exact key_aux _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h

theorem neg_sat_iff (α : Assignment) (φ : Formula) :
    Satisfies α (negateFormula φ) ↔ Satisfies (fun n => !α n) φ := by
  unfold Satisfies negateFormula
  constructor
  · intro h c hc
    have := h (c.map Literal.negate) (List.mem_map.2 ⟨c, hc, rfl⟩)
    rw [satisfiesClause_iff] at this ⊢
    obtain ⟨x, hx, hs⟩ := this
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    refine ⟨y, hy, ?_⟩
    cases y <;> simpa [Literal.negate, satisfiesLiteral] using hs
  · intro h c hc
    obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
    have := h c' hc'
    rw [satisfiesClause_iff] at this ⊢
    obtain ⟨y, hy, hs⟩ := this
    refine ⟨y.negate, List.mem_map.2 ⟨y, hy, rfl⟩, ?_⟩
    cases y <;> simpa [Literal.negate, satisfiesLiteral] using hs

theorem sum_zero_aux (L : List Nat) (h : ∀ n ∈ L, n = 0) : L.sum = 0 := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    rw [List.sum_cons, h a (by simp), ih (fun n hn => h n (by simp [hn]))]

theorem occ_big (x : Nat) (hx : 21 ≤ x) : occurrences gadgetCz x = 0 := by
  have hv : ∀ c ∈ gadgetCz, ∀ l ∈ c, l.var < 21 := by decide
  unfold occurrences
  apply sum_zero_aux
  intro n hn
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hn
  rw [List.countP_eq_zero]
  intro l hl
  have := hv c hc l hl
  simp
  omega

theorem solution :
    (∀ c ∈ gadgetCz, IsKClause 3 c ∧ IsMonotoneClause c) ∧
    occurrences gadgetCz CzVar.z = 3 ∧
    (∀ x : Nat, x ≠ CzVar.z → occurrences gadgetCz x ≤ 4) ∧
    (∃ α : CookLevin.Assignment, CookLevin.Satisfies α gadgetCz ∧ α CzVar.z = true) ∧
    (∀ α : CookLevin.Assignment, CookLevin.Satisfies α gadgetCz → α CzVar.z = true) ∧
    (∃ α : CookLevin.Assignment,
      CookLevin.Satisfies α (negateFormula gadgetCz) ∧ α CzVar.z = false) ∧
    (∀ α : CookLevin.Assignment,
      CookLevin.Satisfies α (negateFormula gadgetCz) → α CzVar.z = false) := by
  refine ⟨?_, by decide, ?_, ?_, force_pos, ?_, ?_⟩
  · intro c hc
    simp only [gadgetCz, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [IsKClause, IsMonotoneClause, isPositive, Literal.var, CzVar.u, CzVar.w, CzVar.z,
        CzVar.v, CzVar.g, CzVar.h, CzVar.i, CzVar.m, CzVar.n, CzVar.a, CzVar.b, CzVar.r, CzVar.f,
        CzVar.d, CzVar.e, CzVar.p, CzVar.q, CzVar.c, CzVar.j, CzVar.k, CzVar.ℓ]
  · intro x hx
    by_cases h : x < 21
    · have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨
        x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 ∨ x = 15 ∨ x = 16 ∨ x = 17 ∨ x = 18 ∨
        x = 19 ∨ x = 20 := by omega
      have h2 : x ≠ 2 := hx
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl h2 | decide
    · rw [occ_big x (by omega)]; omega
  · exact ⟨fun n => (164372 >>> n) % 2 == 1, by decide, by decide⟩
  · exact ⟨fun n => (274563 >>> n) % 2 == 1, by decide, by decide⟩
  · intro α h
    rw [neg_sat_iff] at h
    have := force_pos _ h
    simpa using this
