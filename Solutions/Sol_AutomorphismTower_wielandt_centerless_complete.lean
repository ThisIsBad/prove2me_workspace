import Mathlib

namespace WTower
open Subgroup
open scoped commutatorElement


def O (p : ℕ) (G : Type*) [Group G] : Subgroup G := sSup {H | H.Normal ∧ IsPGroup p H}

lemma O_pgroup (p : ℕ) [Fact p.Prime] (G : Type*) [Group G] [Finite G] : IsPGroup p (O p G) :=
  Sylow.sSup_of_normal _ (fun _ h => h.2) (fun _ h => h.1)

lemma le_O {p : ℕ} {G : Type*} [Group G] {H : Subgroup G} (h : H.Normal) (h' : IsPGroup p H) :
    H ≤ O p G := le_sSup ⟨h, h'⟩

instance O_char (p : ℕ) (G : Type*) [Group G] : (O p G).Characteristic := by
  refine characteristic_iff_map_le.2 fun f => ?_
  rw [map_le_iff_le_comap]
  refine sSup_le fun H hH => ?_
  rw [← map_le_iff_le_comap]
  exact le_O (hH.1.map _ f.surjective) (hH.2.map _)

instance O_normal (p : ℕ) (G : Type*) [Group G] : (O p G).Normal := inferInstance

/-- Fitting subgroup -/
def F (G : Type*) [Group G] : Subgroup G := ⨆ p : ℕ, ⨆ _ : p.Prime, O p G

instance F_char (G : Type*) [Group G] : (F G).Characteristic := by
  refine characteristic_iff_map_le.2 fun f => ?_
  rw [F, Subgroup.map_iSup]
  refine iSup_le fun p => ?_
  rw [Subgroup.map_iSup]
  refine iSup_le fun hp => ?_
  refine (characteristic_iff_map_le.1 (O_char p G) f).trans ?_
  exact le_iSup_of_le p (le_iSup_of_le hp le_rfl)

lemma mem_of_pparts {G : Type*} [Group G] (K : Subgroup G) (x : G) (hx : 0 < orderOf x)
    (h : ∀ p : ℕ, p.Prime → x ^ (ordCompl[p] (orderOf x)) ∈ K) : x ∈ K := by
  classical
  have gcdm : ∀ a b : ℕ, x ^ a ∈ K → x ^ b ∈ K → x ^ (a.gcd b) ∈ K := by
    intro a b ha hb
    have : x ^ (a.gcd b) = (x ^ a) ^ (a.gcdA b) * (x ^ b) ^ (a.gcdB b) := by
      rw [← zpow_natCast, Nat.gcd_eq_gcd_ab, zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
    rw [this]; exact K.mul_mem (K.zpow_mem ha _) (K.zpow_mem hb _)
  have hex : ∃ d, 0 < d ∧ x ^ d ∈ K := ⟨orderOf x, hx, by rw [pow_orderOf_eq_one]; exact K.one_mem⟩
  obtain ⟨hd0, hdK⟩ := Nat.find_spec hex
  set d := Nat.find hex
  have hdvd : ∀ a, x ^ a ∈ K → d ∣ a := by
    intro a ha
    have h1 := gcdm d a hdK ha
    have h2 : d ≤ d.gcd a := Nat.find_min' hex ⟨Nat.gcd_pos_of_pos_left _ hd0, h1⟩
    have h3 : d.gcd a = d := le_antisymm (Nat.le_of_dvd hd0 (Nat.gcd_dvd_left _ _)) h2
    rw [← h3]; exact Nat.gcd_dvd_right _ _
  by_cases h1 : d = 1
  · rw [h1] at hdK; simpa using hdK
  · exfalso
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd h1
    exact Nat.not_dvd_ordCompl hq hx.ne' (hqd.trans (hdvd _ (h q hq)))

lemma le_F_of_normal {G : Type*} [Group G] [Finite G] (E : Subgroup G) [hE : E.Normal]
    [Group.IsNilpotent E] : E ≤ F G := by
  intro x hx
  refine mem_of_pparts _ x (orderOf_pos x) fun p hp => ?_
  have : Fact p.Prime := ⟨hp⟩
  set y := x ^ (ordCompl[p] (orderOf x))
  have hy : y ∈ E := E.pow_mem hx _
  have hp1 : IsPGroup p (zpowers (⟨y, hy⟩ : E)) := by
    refine IsPGroup.of_card_dvd_pow (n := (orderOf x).factorization p) ?_
    rw [Nat.card_zpowers]
    refine orderOf_dvd_of_pow_eq_one (Subtype.ext ?_)
    change y ^ _ = 1
    rw [← pow_mul, mul_comm, Nat.ordProj_mul_ordCompl_eq_self, pow_orderOf_eq_one]
  obtain ⟨P, hP⟩ := hp1.exists_le_sylow
  have hPn : P.Normal := inferInstance
  have := P.characteristic_of_normal hPn
  have h2 : (P.1.map E.subtype).Normal := inferInstance
  have h3 : P.1.map E.subtype ≤ O p G := le_O h2 (P.2.map _)
  refine (le_iSup_of_le p (le_iSup_of_le hp le_rfl) : O p G ≤ F G) (h3 ?_)
  exact ⟨⟨y, hy⟩, hP (mem_zpowers _), rfl⟩

lemma map_F_le {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal] : (F N).map N.subtype ≤ F G := by
  rw [F, Subgroup.map_iSup]
  refine iSup_le fun p => ?_
  rw [Subgroup.map_iSup]
  refine iSup_le fun hp => ?_
  have : Fact p.Prime := ⟨hp⟩
  have h1 : (O p N).map N.subtype ≤ O p G :=
    le_O (ConjAct.normal_of_characteristic_of_normal) ((O_pgroup p N).map _)
  exact h1.trans (le_iSup_of_le p (le_iSup_of_le hp le_rfl))

lemma le_F {G : Type*} [Group G] [Finite G] (N E : Subgroup G) [N.Normal] (hEN : E ≤ N)
    (hn : ∀ n ∈ N, ∀ e ∈ E, n * e * n⁻¹ ∈ E) (hnil : ⁅⁅E, E⁆, E⁆ = ⊥) : E ≤ F G := by
  have h1 : (E.subgroupOf N).Normal := ⟨fun e he n => by
    simp only [mem_subgroupOf] at he ⊢; exact hn n n.2 e he⟩
  have h2 : Group.IsNilpotent (E.subgroupOf N) := by
    have : Group.IsNilpotent E := isNilpotent_of_lowerCentralSeries_eq_bot (n := 2) (by
      simpa [Subgroup.lowerCentralSeries_succ] using hnil)
    exact Group.nilpotent_of_mulEquiv (subgroupOfEquivOfLe hEN).symm
  have := (map_mono (le_F_of_normal (E.subgroupOf N))).trans (map_F_le N)
  rwa [map_subgroupOf_eq_of_le hEN] at this

lemma card_sup_le {G : Type*} [Group G] [Finite G] (H K : Subgroup G) [K.Normal] :
    Nat.card (H ⊔ K : Subgroup G) ≤ Nat.card H * Nat.card K := by
  have := mul_normal H K
  change Nat.card ((H ⊔ K : Subgroup G) : Set G) ≤ _
  rw [this]
  exact Set.natCard_mul_le

lemma card_F {G : Type*} [Group G] [Finite G] (b : ℕ) (hb : 1 ≤ b)
    (h : ∀ p : ℕ, p.Prime → Nat.card (O p G) ≤ b) : Nat.card (F G) ≤ b ^ (b + 1) := by
  classical
  let f : ℕ → Subgroup G := fun p => ⨆ _ : p.Prime, O p G
  have fn : ∀ p, (f p).Normal := fun p => by
    by_cases hp : p.Prime <;> simp only [f, hp, iSup_pos, iSup_false, not_false_eq_true, iSup_neg] <;> infer_instance
  have fc : ∀ p, Nat.card (f p) ≤ b := fun p => by
    by_cases hp : p.Prime
    · simpa [f, hp] using h p hp
    · simpa [f, hp] using hb
  have hs : ∀ n, ∃ T : Subgroup G, (∀ p < n, f p ≤ T) ∧ Nat.card T ≤ b ^ n := by
    intro n
    induction n with
    | zero => exact ⟨⊥, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨T, h1, h2⟩ := ih
      refine ⟨T ⊔ f n, fun p hp => ?_, (card_sup_le _ _).trans ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hp with h | rfl
        · exact (h1 p h).trans le_sup_left
        · exact le_sup_right
      · rw [pow_succ]; exact Nat.mul_le_mul h2 (fc n)
  obtain ⟨T, h1, h2⟩ := hs (b + 1)
  refine le_trans (Nat.card_le_card_of_injective _ (inclusion_injective (?_ : F G ≤ T))) h2
  refine iSup_le fun p => ?_
  by_cases hp : p < b + 1
  · exact h1 p hp
  · refine iSup_le fun hpr => ?_
    have : Fact p.Prime := ⟨hpr⟩
    rcases (O_pgroup p G).card_eq_or_dvd with h3 | h3
    · rw [(card_eq_one).1 h3]; exact bot_le
    · have := Nat.le_of_dvd Nat.card_pos h3
      have := h p hpr
      omega




/-- counting lemma -/
lemma card_le_conj {G : Type*} [Group G] [Finite G] (H X Z : Subgroup G)
    (hn : ∀ h ∈ H, ∀ x ∈ X, h * x * h⁻¹ ∈ X)
    (hk : ∀ h ∈ H, (∀ x ∈ X, h * x * h⁻¹ = x) → h ∈ Z) :
    Nat.card H ≤ Nat.card Z * (Nat.card X) ^ (Nat.card X) := by
  classical
  let f : H → (X → X) := fun h x => ⟨h * x * (h : G)⁻¹, hn h h.2 x x.2⟩
  let g : (X → X) → H := Function.invFun f
  have hg : ∀ h, f (g (f h)) = f h := fun h => Function.invFun_eq ⟨h, rfl⟩
  have key : ∀ h : H, ((g (f h) : G))⁻¹ * h ∈ Z := by
    intro h
    refine hk _ (H.mul_mem (H.inv_mem (g (f h)).2) h.2) fun x hx => ?_
    have := congrArg Subtype.val (congrFun (hg h) ⟨x, hx⟩)
    simp only [f] at this
    have h2 : (h : G) * x * (h : G)⁻¹ = (g (f h) : G) * x * (g (f h) : G)⁻¹ := this.symm
    calc _ = (g (f h) : G)⁻¹ * ((h : G) * x * (h : G)⁻¹) * (g (f h) : G) := by group
      _ = x := by rw [h2]; group
  have inj : Function.Injective (fun h : H => ((⟨_, key h⟩ : Z), f h)) := by
    intro a b hab
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at hab
    obtain ⟨h1, h2⟩ := hab
    rw [h2] at h1
    exact Subtype.ext (mul_left_cancel h1)
  have := Nat.card_le_card_of_injective _ inj
  rwa [Nat.card_prod, Nat.card_fun] at this

/-- p'-elements close to a subnormal subgroup lie in it -/
lemma mem_of_subnormal {G : Type*} [Group G] {p : ℕ} {H : Subgroup G} (hH : H.IsSubnormal) :
    ∀ u y s : G, s ∈ H → y = u * s → (∃ k, u ^ p ^ k = 1) → (∃ n, y ^ n = 1 ∧ n.Coprime p) → y ∈ H := by
  induction hH with
  | top => intros; trivial
  | step H K hle _ hN ih =>
    intro u y s hs hy hu hyo
    have hyK := ih u y s (hle hs) hy hu hyo
    have huK : u ∈ K := by
      have : u = y * s⁻¹ := by rw [hy]; group
      rw [this]; exact K.mul_mem hyK (K.inv_mem (hle hs))
    obtain ⟨k, hk⟩ := hu
    obtain ⟨n, hn, hc⟩ := hyo
    have e : ((⟨y, hyK⟩ : K) : K ⧸ H.subgroupOf K) = ((⟨u, huK⟩ : K) : K ⧸ H.subgroupOf K) := by
      rw [QuotientGroup.eq]
      have : ((⟨y, hyK⟩ : K)⁻¹ * ⟨u, huK⟩ : K) = ⟨s, hle hs⟩⁻¹ := by
        ext; simp [hy]
      rw [this]
      exact inv_mem (by simpa [mem_subgroupOf] using hs)
    set z := ((⟨y, hyK⟩ : K) : K ⧸ H.subgroupOf K)
    have h1 : z ^ n = 1 := by
      have : (⟨y, hyK⟩ : K) ^ n = 1 := by ext; simpa using hn
      rw [← QuotientGroup.mk_pow, this]; rfl
    have h2 : z ^ p ^ k = 1 := by
      have : (⟨u, huK⟩ : K) ^ p ^ k = 1 := by ext; simpa using hk
      rw [e, ← QuotientGroup.mk_pow, this]; rfl
    have h3 : z = 1 := by
      have a := orderOf_dvd_of_pow_eq_one h1
      have b := orderOf_dvd_of_pow_eq_one h2
      have := Nat.eq_one_of_dvd_coprimes (Nat.Coprime.pow_right k hc) a b
      exact orderOf_eq_one_iff.mp this
    have := (QuotientGroup.eq_one_iff _).mp h3
    simpa [mem_subgroupOf] using this

lemma card_O (p : ℕ) [Fact p.Prime] {G : Type*} [Group G] [Finite G] (S : Subgroup G)
    (hS : S.IsSubnormal) (hc : ∀ x, (∀ s ∈ S, x * s = s * x) → x = 1) :
    Nat.card (O p G) ≤ (Nat.card S) ^ (Nat.card S) := by
  let A : Set G := {s | s ∈ S ∧ ∃ n, s ^ n = 1 ∧ n.Coprime p}
  let K := closure A
  have hKS : K ≤ S := (closure_le _).2 fun x hx => hx.1
  have conjK : ∀ g : G, (∀ a ∈ A, g * a * g⁻¹ ∈ S) → ∀ x ∈ K, g * x * g⁻¹ ∈ K := by
    intro g hg x hx
    have : K ≤ K.comap (MulAut.conj g).toMonoidHom := by
      refine (closure_le _).2 fun a ha => ?_
      refine subset_closure ⟨by simpa using hg a ha, ?_⟩
      obtain ⟨n, h1, h2⟩ := ha.2
      exact ⟨n, by simp [conj_pow, h1], h2⟩
    simpa using this hx
  have hPK : ∀ g ∈ O p G, ∀ x ∈ K, g * x * g⁻¹ ∈ K := by
    intro g hg
    refine conjK g fun a ha => ?_
    refine mem_of_subnormal (p := p) hS (g * a * g⁻¹ * a⁻¹) _ a ha.1 (by group) ?_ ?_
    · have : g * a * g⁻¹ * a⁻¹ ∈ O p G := by
        have := (O p G).mul_mem hg ((O_normal p G).conj_mem _ ((O p G).inv_mem hg) a)
        simpa [mul_assoc] using this
      obtain ⟨k, hk⟩ := O_pgroup p G ⟨_, this⟩
      exact ⟨k, by simpa using congrArg Subtype.val hk⟩
    · obtain ⟨n, h1, h2⟩ := ha.2
      exact ⟨n, by simp [conj_pow, h1], h2⟩
  have hSK : ∀ g ∈ S, ∀ x ∈ K, g * x * g⁻¹ ∈ K := fun g hg =>
    conjK g fun a ha => S.mul_mem (S.mul_mem hg ha.1) (S.inv_mem hg)
  let Q : Subgroup G := O p G ⊓ centralizer (K : Set G)
  have hQK : ∀ q ∈ Q, ∀ k ∈ K, k * q = q * k := fun q hq k hk => mem_centralizer_iff.1 hq.2 k hk
  have hSQ : ∀ s ∈ S, ∀ q ∈ Q, s * q * s⁻¹ ∈ Q := by
    intro s hs q hq
    refine ⟨(O_normal p G).conj_mem _ hq.1 s, mem_centralizer_iff.2 fun k hk => ?_⟩
    have h1 := hQK q hq _ (by simpa using hSK s⁻¹ (S.inv_mem hs) k hk : s⁻¹ * k * s ∈ K)
    calc k * (s * q * s⁻¹) = s * ((s⁻¹ * k * s) * q) * s⁻¹ := by group
      _ = _ := by rw [h1]; group
  let act : MulAction S Q :=
    { smul := fun s q => ⟨s * q * (s : G)⁻¹, hSQ s s.2 q q.2⟩
      one_smul := fun q => Subtype.ext (by change (1 : G) * q * (1 : G)⁻¹ = q; simp)
      mul_smul := fun a b q => Subtype.ext (by
        change (a * b : G) * q * (a * b : G)⁻¹ = a * (b * q * (b : G)⁻¹) * (a : G)⁻¹; group) }
  have act_def : ∀ (s : S) (q : Q), ((s • q : Q) : G) = s * q * (s : G)⁻¹ := fun _ _ => rfl
  let φ := MulAction.toPermHom S Q
  have hR : IsPGroup p φ.range := by
    rintro ⟨_, s, rfl⟩
    refine ⟨(orderOf s).factorization p, Subtype.ext ?_⟩
    change φ s ^ _ = 1
    rw [← map_pow]
    ext q
    change ((s ^ p ^ _ • q : Q) : G) = q
    rw [act_def]
    have hsK : ((s ^ p ^ (orderOf s).factorization p : S) : G) ∈ K := by
      refine subset_closure ⟨Subtype.mem _, ordCompl[p] (orderOf s), ?_, ?_⟩
      · rw [← SubgroupClass.coe_pow, ← pow_mul, Nat.ordProj_mul_ordCompl_eq_self, pow_orderOf_eq_one]
        rfl
      · exact (Nat.coprime_ordCompl Fact.out (orderOf_pos s).ne').symm
    rw [hQK q q.2 _ hsK]; group
  have hQ1 : ∀ q ∈ Q, q = 1 := by
    by_contra hne
    push Not at hne
    obtain ⟨q, hq, hq1⟩ := hne
    have hQp : IsPGroup p Q := (O_pgroup p G).to_le inf_le_left
    have hd : p ∣ Nat.card Q := by
      rcases hQp.card_eq_or_dvd with h | h
      · have := (Nat.card_eq_one_iff_unique.1 h).1
        exact absurd (congrArg Subtype.val (Subsingleton.elim (⟨q, hq⟩ : Q) 1)) hq1
      · exact h
    have h1 : (1 : Q) ∈ MulAction.fixedPoints φ.range Q := by
      rintro ⟨_, s, rfl⟩
      ext
      change ((s • (1 : Q) : Q) : G) = _
      rw [act_def]; simp
    obtain ⟨b, hb, hb1⟩ := hR.exists_fixed_point_of_prime_dvd_card_of_fixed_point Q hd h1
    apply hb1
    ext
    refine (hc _ fun s hs => ?_).symm
    have := congrArg Subtype.val (hb ⟨_, ⟨s, hs⟩, rfl⟩)
    change (((⟨s, hs⟩ : S) • b : Q) : G) = b at this
    rw [act_def] at this
    change s * b * s⁻¹ = b at this
    nth_rw 1 [← this]; group
  have := card_le_conj (O p G) K ⊥ hPK fun h hh hx => by
    refine mem_bot.2 (hQ1 h ⟨hh, mem_centralizer_iff.2 fun k hk => ?_⟩)
    nth_rw 1 [← hx k hk]; group
  rw [Subgroup.card_bot, one_mul] at this
  have hc : Nat.card K ≤ Nat.card S := Nat.card_le_card_of_injective _ (inclusion_injective hKS)
  exact this.trans ((Nat.pow_le_pow_left hc _).trans (Nat.pow_le_pow_right Nat.card_pos hc))




def MinN {G : Type*} [Group G] (M : Subgroup G) : Prop :=
  M.Normal ∧ M ≠ ⊥ ∧ ∀ N : Subgroup G, N.Normal → N ≤ M → N ≠ ⊥ → N = M

lemma exists_minN {G : Type*} [Group G] [Finite G] (N : Subgroup G) (hN : N.Normal) (h : N ≠ ⊥) :
    ∃ M, MinN M ∧ M ≤ N := by
  obtain ⟨M, ⟨h1, h2, h3⟩, h4⟩ := (wellFounded_lt (α := Subgroup G)).has_min
    {M | M.Normal ∧ M ≠ ⊥ ∧ M ≤ N} ⟨N, hN, h, le_rfl⟩
  refine ⟨M, ⟨h1, h2, fun K hK hKM hK0 => ?_⟩, h3⟩
  by_contra hne
  exact h4 K ⟨hK, hK0, hKM.trans h3⟩ (lt_of_le_of_ne hKM hne)

lemma MinN.map {G : Type*} [Group G] {M : Subgroup G} (h : MinN M) (f : G ≃* G) :
    MinN (M.map f.toMonoidHom) := by
  refine ⟨h.1.map _ f.surjective, ?_, fun N hN hNM hN0 => ?_⟩
  · rw [Ne, map_eq_bot_iff_of_injective _ f.injective]; exact h.2.1
  · have h1 : N.comap f.toMonoidHom = M := by
      refine h.2.2 _ (hN.comap _) ?_ ?_
      · intro x hx
        obtain ⟨y, hy, hxy⟩ := hNM hx
        rwa [← f.injective hxy]
      · intro h0
        apply hN0
        rw [← map_comap_eq_self_of_surjective (f := f.toMonoidHom) f.surjective N, h0, Subgroup.map_bot]
    rw [← h1, map_comap_eq_self_of_surjective f.surjective]

/-- Wielandt: minimal normal subgroups normalise subnormal subgroups. -/
lemma minN_le_normalizer (n : ℕ) : ∀ (G : Type) [Group G] [Finite G], Nat.card G ≤ n →
    ∀ M S : Subgroup G, MinN M → S.IsSubnormal → M ≤ normalizer (S : Set G) := by
  induction n with
  | zero => intro G _ _ h; exact absurd h (by have := Nat.card_pos (α := G); omega)
  | succ n ih =>
    intro G _ _ hG M S hM hS
    rcases hS.lt_normal with rfl | ⟨H, hH, hSH, hHt⟩
    · intro x _; rw [mem_normalizer_iff]; intro h; simp
    have := hH
    have := hM.1
    by_cases h0 : M ⊓ H = ⊥
    · intro m hm
      have hc := commute_of_normal_of_disjoint M H hM.1 hH (disjoint_iff.2 h0) m
      rw [mem_normalizer_iff]
      have key : ∀ m ∈ M, ∀ h ∈ S, m * h * m⁻¹ = h := fun m hm h hh => by
        rw [(commute_of_normal_of_disjoint M H hM.1 hH (disjoint_iff.2 h0) m h hm (hSH hh)).eq]
        group
      intro h
      constructor
      · intro hh; rw [key m hm h hh]; exact hh
      · intro hh
        have := key m⁻¹ (M.inv_mem hm) _ hh
        have e : m⁻¹ * (m * h * m⁻¹) * m⁻¹⁻¹ = h := by group
        rw [e] at this; rwa [this]
    · have hMH : M ≤ H := by
        rw [← hM.2.2 (M ⊓ H) inferInstance inf_le_left h0]; exact inf_le_right
      have hcard : Nat.card H ≤ n := by
        have h1 := Subgroup.card_le_card_group H
        have h2 : Nat.card H ≠ Nat.card G := fun e => hHt.ne (eq_top_of_card_eq _ e)
        omega
      let M' := M.subgroupOf H
      let X : Subgroup H := ⨆ L : {L : Subgroup H // MinN L ∧ L ≤ M'}, L.1
      have hX1 : X ≤ normalizer (S.subgroupOf H : Set H) :=
        iSup_le fun L => ih H hcard _ _ L.2.1 (hS.comap _)
      have hXn : (X.map H.subtype).Normal := by
        refine ⟨fun x hx g => ?_⟩
        obtain ⟨y, hy, rfl⟩ := hx
        have h1 : X ≤ X.comap (MulAut.conjNormal g : MulAut H).toMonoidHom := by
          refine iSup_le fun L => ?_
          rw [← map_le_iff_le_comap]
          refine le_iSup_of_le ⟨L.1.map (MulAut.conjNormal g : MulAut H).toMonoidHom, L.2.1.map _, ?_⟩ le_rfl
          rintro _ ⟨z, hz, rfl⟩
          have := L.2.2 hz
          simp only [M', mem_subgroupOf] at this ⊢
          have := hM.1.conj_mem _ this g
          simpa using this
        refine ⟨_, h1 hy, ?_⟩
        simp
      have hXM : X.map H.subtype ≤ M := by
        rw [map_le_iff_le_comap]
        exact iSup_le fun L => L.2.2
      have hX0 : X.map H.subtype ≠ ⊥ := by
        have hM'0 : M' ≠ ⊥ := by
          intro h
          apply hM.2.1
          rw [← map_subgroupOf_eq_of_le hMH]
          change M'.map _ = _
          rw [h, Subgroup.map_bot]
        obtain ⟨L, hL, hLM⟩ := exists_minN M' inferInstance hM'0
        rw [Ne, map_eq_bot_iff_of_injective _ H.subtype_injective]
        intro h
        apply hL.2.1
        rw [eq_bot_iff, ← h]
        exact le_iSup_of_le (⟨L, hL, hLM⟩ : {L : Subgroup H // MinN L ∧ L ≤ M'}) le_rfl
      rw [← hM.2.2 _ hXn hXM hX0]
      rintro _ ⟨x, hx, rfl⟩
      have := mem_normalizer_iff.1 (hX1 hx)
      rw [mem_normalizer_iff]
      intro h
      constructor
      · intro hh
        have := (this ⟨h, hSH hh⟩).1 (by simpa [mem_subgroupOf] using hh)
        simpa [mem_subgroupOf] using this
      · intro hh
        have h2 : h ∈ H := by
          have := H.mul_mem (H.mul_mem (H.inv_mem x.2) (hSH hh)) x.2
          simpa [mul_assoc] using this
        have := (this ⟨h, h2⟩).2 (by simpa [mem_subgroupOf] using hh)
        simpa [mem_subgroupOf] using this

/-- commutator trick -/
lemma comm_trick {G : Type*} [Group G] (D : Subgroup G) (s : G)
    (h1 : ∀ d ∈ D, ∀ e ∈ D, Commute e (d * s * d⁻¹ * s⁻¹))
    (h2 : ∀ d ∈ D, ∀ e ∈ D, Commute (e * s * e⁻¹ * s⁻¹) (d * s * d⁻¹ * s⁻¹)) :
    ∀ d ∈ ⁅D, D⁆, d * s = s * d := by
  have hm : ∀ d ∈ D, ∀ e ∈ D, (d * e) * s * (d * e)⁻¹ * s⁻¹ =
      (d * s * d⁻¹ * s⁻¹) * (e * s * e⁻¹ * s⁻¹) := by
    intro d hd e he
    calc _ = (d * (e * s * e⁻¹ * s⁻¹)) * d⁻¹ * (d * s * d⁻¹ * s⁻¹) := by group
      _ = (e * s * e⁻¹ * s⁻¹) * (d * s * d⁻¹ * s⁻¹) := by rw [(h1 e he d hd).eq]; group
      _ = _ := (h2 d hd e he).eq
  have : ⁅D, D⁆ ≤ centralizer {s} := by
    rw [commutator_le]
    intro a ha b hb
    have hab : ⁅a, b⁆ ∈ D := by
      rw [commutatorElement_def]
      exact D.mul_mem (D.mul_mem (D.mul_mem ha hb) (D.inv_mem ha)) (D.inv_mem hb)
    have e1 := hm _ hab _ (D.mul_mem hb ha)
    have e0 : ⁅a, b⁆ * (b * a) = a * b := by rw [commutatorElement_def]; group
    rw [e0, hm a ha b hb, hm b hb a ha, (h2 b hb a ha).eq] at e1
    have e2 : ⁅a, b⁆ * s * ⁅a, b⁆⁻¹ * s⁻¹ = 1 := by
      have := mul_eq_right.1 e1.symm
      exact this
    rw [mem_centralizer_singleton_iff]
    have := mul_inv_eq_one.1 e2
    exact mul_inv_eq_iff_eq_mul.1 this
  intro d hd
  exact mem_centralizer_singleton_iff.1 (this hd)


lemma pp {a b : ℕ} (ha : 0 < a) (h : a ≤ b) : a ^ a ≤ b ^ b :=
  (Nat.pow_le_pow_left h _).trans (Nat.pow_le_pow_right (ha.trans_le h) h)

lemma card_mono {G : Type*} [Group G] [Finite G] {H K : Subgroup G} (h : H ≤ K) :
    Nat.card H ≤ Nat.card K := Nat.card_le_card_of_injective _ (inclusion_injective h)

lemma core {G : Type} [Group G] [Finite G] (S : Subgroup G) (hS : S.IsSubnormal)
    (hc : ∀ x, (∀ s ∈ S, x * s = s * x) → x = 1) (s f : ℕ) (hs : Nat.card S ≤ s)
    (hf : Nat.card (F G) ≤ f) :
    Nat.card G ≤ (f * (f * (s * f) ^ (s * f)) ^ (f * (s * f) ^ (s * f))) * f ^ f := by
  have Fn : (F G).Normal := inferInstance
  let C : Subgroup G := centralizer (F G : Set G)
  have Cn : C.Normal := inferInstance
  let Z : Subgroup G := F G ⊓ C
  have Zn : Z.Normal := inferInstance
  have hCF : ∀ c ∈ C, ∀ x ∈ F G, x * c = c * x := fun c hc x hx => mem_centralizer_iff.1 hc x hx
  have hZC : ∀ z ∈ Z, ∀ c ∈ C, z * c = c * z := fun z hz c hc => hCF c hc z hz.1
  let q := QuotientGroup.mk' Z
  have hqs : Function.Surjective q := QuotientGroup.mk'_surjective Z
  have hq : ∀ x, q x = 1 ↔ x ∈ Z := fun x => QuotientGroup.eq_one_iff x
  have hqc : ∀ a b, q a * q b = q b * q a ↔ a * b * a⁻¹ * b⁻¹ ∈ Z := by
    intro a b
    rw [← hq, map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
  -- nilpotent criterion
  have nil : ∀ D : Subgroup G, D ≤ C → ⁅D, D⁆ ≤ Z → ⁅⁅D, D⁆, D⁆ = ⊥ := by
    intro D h1 h2
    rw [eq_bot_iff, commutator_le]
    intro a ha b hb
    rw [mem_bot, commutatorElement_eq_one_iff_mul_comm]
    exact hZC a (h2 ha) b (h1 hb)
  let T := (normalizer ((S.map q : Subgroup (G ⧸ Z)) : Set (G ⧸ Z))).normalCore
  let N : Subgroup G := C ⊓ T.comap q
  have Nn : N.Normal := inferInstance
  have hNS : ∀ n ∈ N, ∀ x ∈ S ⊔ Z, n * x * n⁻¹ ∈ S ⊔ Z := by
    intro n hn x hx
    have e : S ⊔ Z = (S.map q).comap q := by
      rw [comap_map_eq, QuotientGroup.ker_mk']
    have h1 := mem_normalizer_iff.1 (normalCore_le _ hn.2 : q n ∈ normalizer _)
    rw [e, mem_comap] at hx ⊢
    rw [map_mul, map_mul, map_inv]
    exact (h1 _).1 hx
  let S1 : Subgroup G := (S ⊔ Z) ⊓ N
  have hNS1 : ∀ n ∈ N, ∀ x ∈ S1, n * x * n⁻¹ ∈ S1 := fun n hn x hx =>
    ⟨hNS n hn x hx.1, Nn.conj_mem _ hx.2 n⟩
  have hSS1 : ∀ n ∈ S, ∀ x ∈ S1, n * x * n⁻¹ ∈ S1 := fun n hn x hx =>
    ⟨(S ⊔ Z).mul_mem ((S ⊔ Z).mul_mem (le_sup_left (a := S) hn) hx.1)
      ((S ⊔ Z).inv_mem (le_sup_left (a := S) hn)), Nn.conj_mem _ hx.2 n⟩
  let D : Subgroup G := N ⊓ (centralizer (S1.map q : Set (G ⧸ Z))).comap q
  have hD : ∀ d ∈ D, ∀ x ∈ S1, q x * q d = q d * q x := fun d hd x hx =>
    mem_centralizer_iff.1 hd.2 _ ⟨x, hx, rfl⟩
  have hconjD : ∀ g : G, (∀ x ∈ S1, g⁻¹ * x * g⁻¹⁻¹ ∈ S1) → ∀ d ∈ D, g * d * g⁻¹ ∈ D := by
    intro g hg d hd
    refine ⟨Nn.conj_mem _ hd.1 g, ?_⟩
    refine mem_centralizer_iff.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    have h1 := hD d hd _ (hg x hx)
    simp only [map_mul, map_inv, inv_inv] at h1 ⊢
    calc q x * (q g * q d * (q g)⁻¹) = q g * (((q g)⁻¹ * q x * q g) * q d) * (q g)⁻¹ := by group
      _ = _ := by rw [h1]; group
  have hND : ∀ n ∈ N, ∀ d ∈ D, n * d * n⁻¹ ∈ D := fun n hn =>
    hconjD n fun x hx => hNS1 _ (N.inv_mem hn) x hx
  have hSD : ∀ n ∈ S, ∀ d ∈ D, n * d * n⁻¹ ∈ D := fun n hn =>
    hconjD n fun x hx => hSS1 _ (S.inv_mem hn) x hx
  have hDS : ∀ d ∈ D, ∀ t ∈ S, d * t * d⁻¹ * t⁻¹ ∈ D ∧ d * t * d⁻¹ * t⁻¹ ∈ S1 := by
    intro d hd t ht
    have h1 : d * t * d⁻¹ * t⁻¹ ∈ D := by
      have := D.mul_mem hd (hSD t ht _ (D.inv_mem hd))
      simpa [mul_assoc] using this
    have ht' : t ∈ S ⊔ Z := le_sup_left (a := S) ht
    exact ⟨h1, (S ⊔ Z).mul_mem (hNS d hd.1 t ht') ((S ⊔ Z).inv_mem ht'), h1.1⟩
  have hDC : D ≤ C := fun d hd => hd.1.1
  -- first use of the trick, in the quotient
  let D' : Subgroup G := ⁅D, D⁆
  have hD'D : D' ≤ D := commutator_le.2 fun a ha b hb => by
    rw [commutatorElement_def]
    exact D.mul_mem (D.mul_mem (D.mul_mem ha hb) (D.inv_mem ha)) (D.inv_mem hb)
  have h1 : ∀ d ∈ D', ∀ t ∈ S, d * t * d⁻¹ * t⁻¹ ∈ Z := by
    intro d hd t ht
    rw [← hqc]
    refine comm_trick (D.map q) (q t) ?_ ?_ (q d) ?_
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      have := hD b hb _ (hDS a ha t ht).2
      simp only [map_mul, map_inv] at this
      exact this.symm
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      have := hD _ (hDS b hb t ht).1 _ (hDS a ha t ht).2
      simp only [map_mul, map_inv] at this
      exact this.symm
    · rw [← map_commutator]; exact mem_map_of_mem q hd
  have h2 : ⁅D', D'⁆ = ⊥ := by
    rw [eq_bot_iff]
    intro d hd
    rw [mem_bot]
    refine hc d fun t ht => ?_
    refine comm_trick D' t ?_ ?_ d hd
    · intro a ha b hb
      exact (hZC _ (h1 a ha t ht) b (hDC (hD'D hb))).symm
    · intro a ha b hb
      exact hZC _ (h1 b hb t ht) _ (h1 a ha t ht).2
  have hD'F : D' ≤ Z := by
    refine le_inf (le_F N D' (hD'D.trans inf_le_left) ?_ ?_) (hD'D.trans hDC)
    · intro n hn e he
      have : D' ≤ D'.comap (MulAut.conj n).toMonoidHom := by
        rw [← map_le_iff_le_comap, map_commutator]
        have : D.map (MulAut.conj n).toMonoidHom ≤ D := by
          rintro _ ⟨x, hx, rfl⟩
          simpa using hND n hn x hx
        exact commutator_mono this this
      simpa using this he
    · rw [h2, commutator_bot_left]
  have hDZ : D ≤ Z := le_inf (le_F N D inf_le_left hND (nil D hDC hD'F)) hDC
  have zf : Nat.card Z ≤ f := (card_mono inf_le_left).trans hf
  have cS1 : Nat.card S1 ≤ s * f :=
    (card_mono inf_le_left).trans ((card_sup_le S Z).trans (Nat.mul_le_mul hs zf))
  have cN : Nat.card N ≤ f * (s * f) ^ (s * f) := by
    refine (card_le_conj N S1 Z hNS1 fun n hn h => hDZ ⟨hn, ?_⟩).trans
      (Nat.mul_le_mul zf (pp Nat.card_pos cS1))
    refine mem_centralizer_iff.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    have := h x hx
    rw [← map_mul, ← map_mul]
    nth_rw 1 [← this]; congr 1; group
  let E : Subgroup G := C ⊓ (centralizer (N.map q : Set (G ⧸ Z))).comap q
  have Nqn : (N.map q).Normal := Nn.map q hqs
  have En : E.Normal := inferInstance
  have hE : ∀ d ∈ E, ∀ x ∈ N, q x * q d = q d * q x := fun d hd x hx =>
    mem_centralizer_iff.1 hd.2 _ ⟨x, hx, rfl⟩
  have hEN : E ⊓ N ≤ Z := by
    refine le_inf (le_F (E ⊓ N) (E ⊓ N) le_rfl ?_ (nil _ (inf_le_left.trans inf_le_left) ?_))
      (inf_le_left.trans inf_le_left)
    · intro n hn e he
      exact (E ⊓ N).mul_mem ((E ⊓ N).mul_mem hn he) ((E ⊓ N).inv_mem hn)
    · rw [commutator_le]
      intro a ha b hb
      rw [commutatorElement_def, ← hqc]
      exact hE b hb.1 a ha.2
  have hEZ : E ≤ Z := by
    by_contra hne
    have h0 : E.map q ≠ ⊥ := by
      intro h
      apply hne
      intro e he
      rw [← hq]
      have : q e ∈ E.map q := mem_map_of_mem q he
      rwa [h, mem_bot] at this
    obtain ⟨M, hM, hME⟩ := exists_minN (E.map q) (En.map q hqs) h0
    have hMT : M ≤ T := by
      have := hM.1
      exact normal_le_normalCore.2 (minN_le_normalizer _ _ le_rfl M _ hM (hS.map hqs))
    apply hM.2.1
    rw [eq_bot_iff]
    intro m hm
    obtain ⟨e, he, rfl⟩ := hME hm
    rw [mem_bot, hq]
    exact hEN ⟨he, he.1, hMT hm⟩
  have cC : Nat.card C ≤ f * (f * (s * f) ^ (s * f)) ^ (f * (s * f) ^ (s * f)) := by
    refine (card_le_conj C N Z (fun c _ x hx => Nn.conj_mem _ hx c)
      fun n hn h => hEZ ⟨hn, ?_⟩).trans (Nat.mul_le_mul zf (pp Nat.card_pos cN))
    refine mem_centralizer_iff.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    have := h x hx
    rw [← map_mul, ← map_mul]
    nth_rw 1 [← this]; congr 1; group
  have := card_le_conj (⊤ : Subgroup G) (F G) C (fun c _ x hx => Fn.conj_mem _ hx c)
    fun n _ h => mem_centralizer_iff.2 fun x hx => by
      nth_rw 1 [← h x hx]; group
  rw [Subgroup.card_top] at this
  exact this.trans (Nat.mul_le_mul cC (pp Nat.card_pos hf))

theorem bound (s : ℕ) : ∃ B : ℕ, ∀ (G : Type) [Group G] [Finite G] (S : Subgroup G),
    S.IsSubnormal → (∀ x, (∀ s ∈ S, x * s = s * x) → x = 1) → Nat.card S ≤ s →
    Nat.card G ≤ B := by
  refine ⟨_, fun G _ _ S hS hc hs => core S hS hc s ((s ^ s) ^ (s ^ s + 1)) hs ?_⟩
  have h0 : 0 < s := Nat.card_pos.trans_le hs
  refine card_F _ (Nat.pos_of_ne_zero (by positivity)) fun p hp => ?_
  have : Fact p.Prime := ⟨hp⟩
  exact (card_O p S hS hc).trans (pp Nat.card_pos hs)

/-! ### the tower -/

lemma centralizer_push {G G' : Type*} [Group G] [Group G'] (f : G →* G')
    (hf : Function.Injective f)
    (hr : f.range.Normal) (hcr : ∀ x : G', (∀ g : G, x * f g = f g * x) → x = 1)
    {S : Subgroup G} (hS : S.IsSubnormal) :
    (∀ x, (∀ s ∈ S, x * s = s * x) → x = 1) →
    ∀ x : G', (∀ s ∈ S, x * f s = f s * x) → x = 1 := by
  induction hS with
  | top => intro _ x hx; exact hcr x fun g => hx g trivial
  | step H K hle _ hN ih =>
    intro hc x hx
    refine ih (fun y hy => hc y fun s hs => hy s (hle hs)) x fun g hg => ?_
    have hgr : f g ∈ f.range := ⟨g, rfl⟩
    obtain ⟨y, hy⟩ : x * f g * x⁻¹ * (f g)⁻¹ ∈ f.range :=
      f.range.mul_mem (hr.conj_mem _ hgr x) (f.range.inv_mem hgr)
    have hy1 : y = 1 := hc y fun h hh => by
      apply hf
      rw [map_mul, map_mul, hy]
      have hh' : g⁻¹ * h * g ∈ H := by
        have := hN.conj_mem ⟨h, hle hh⟩ (by simpa [mem_subgroupOf] using hh) ⟨g⁻¹, K.inv_mem hg⟩
        simpa [mem_subgroupOf] using this
      have e1 := hx _ hh'
      have e2 := hx _ hh
      simp only [map_mul, map_inv] at e1
      calc x * f g * x⁻¹ * (f g)⁻¹ * f h
          = x * f g * (x⁻¹ * ((f g)⁻¹ * f h * f g * x) * x⁻¹) * (f g)⁻¹ := by group
        _ = (x * f h) * f g * x⁻¹ * (f g)⁻¹ := by rw [← e1]; group
        _ = f h * (x * f g * x⁻¹ * (f g)⁻¹) := by rw [e2]; group
    rw [hy1, map_one] at hy
    exact mul_inv_eq_iff_eq_mul.1 (mul_inv_eq_one.1 hy.symm)

lemma conj_inj {G : Type*} [Group G] (hZ : ∀ z : G, (∀ x, z * x = x * z) → z = 1) :
    Function.Injective (MulAut.conj : G →* MulAut G) := by
  rw [injective_iff_map_eq_one]
  intro a ha
  refine hZ a fun x => ?_
  have := DFunLike.congr_fun ha x
  simp only [MulAut.conj_apply, MulAut.one_apply] at this
  exact mul_inv_eq_iff_eq_mul.1 this

lemma conj_conj {G : Type*} [Group G] (φ : MulAut G) (g : G) :
    φ * MulAut.conj g * φ⁻¹ = MulAut.conj (φ g) := by
  ext x
  simp [MulAut.mul_apply]

lemma conj_cent {G : Type*} [Group G] (hZ : ∀ z : G, (∀ x, z * x = x * z) → z = 1)
    (φ : MulAut G) (h : ∀ g : G, φ * MulAut.conj g = MulAut.conj g * φ) : φ = 1 := by
  ext g
  apply conj_inj hZ
  rw [← conj_conj, h g]; simp

def tow (G : Type) [Group G] : ℕ → GrpCat.{0}
  | 0 => GrpCat.of G
  | n + 1 => GrpCat.of (MulAut (tow G n))

lemma tow_prop (G : Type) [Group G] [Finite G] (hZ : ∀ z : G, (∀ x, z * x = x * z) → z = 1) :
    ∀ n, Finite (tow G n) ∧ (∀ z : tow G n, (∀ x, z * x = x * z) → z = 1) ∧
      ∃ S : Subgroup (tow G n), S.IsSubnormal ∧ (∀ x, (∀ s ∈ S, x * s = s * x) → x = 1) ∧
        Nat.card S ≤ Nat.card G := by
  intro n
  induction n with
  | zero =>
    refine ⟨‹Finite G›, hZ, ⊤, IsSubnormal.top, fun x hx => hZ x fun y => hx y trivial, ?_⟩
    rw [Subgroup.card_top]; exact le_rfl
  | succ n ih =>
    obtain ⟨h1, h2, S, h3, h4, h5⟩ := ih
    have := h1
    let f : tow G n →* MulAut (tow G n) := MulAut.conj
    have hfi : Function.Injective f := conj_inj h2
    have hr : f.range.Normal := ⟨by
      rintro _ ⟨g, rfl⟩ φ
      exact ⟨φ g, (conj_conj φ g).symm⟩⟩
    have hp := centralizer_push f hfi hr (conj_cent h2) h3 h4
    have hp' : ∀ x : MulAut (tow G n), (∀ s ∈ S.map f, x * s = s * x) → x = 1 := fun x hx =>
      hp x fun s hs => hx _ (mem_map_of_mem f hs)
    refine ⟨(Finite.of_injective _ DFunLike.coe_injective : Finite (MulAut (tow G n))), ?_,
      S.map f, ?_, hp', ?_⟩
    · exact fun z hz => hp' z fun s _ => hz s
    · have a := (h3.map f.rangeRestrict_surjective).trans' hr.isSubnormal
      rw [map_map] at a
      exact a
    · exact (Nat.card_congr (S.equivMapOfInjective f hfi).toEquiv).symm.le.trans h5

theorem final (G : Type) [Group G] [Finite G]
    (hZ : ∀ z : G, (∀ x, z * x = x * z) → z = 1) :
    ∃ n : ℕ, ∃ (H : ℕ → Type) (_ : ∀ m, Group (H m)),
      Nonempty (H 0 ≃* G) ∧
      (∀ m, Nonempty (H (m + 1) ≃* MulAut (H m))) ∧
      (∀ z : H n, (∀ x, z * x = x * z) → z = 1) ∧
      (∀ φ : MulAut (H n), ∃ g : H n, ∀ x, φ x = g * x * g⁻¹) := by
  obtain ⟨B, hB⟩ := bound (Nat.card G)
  have hp := tow_prop G hZ
  have hb : ∀ n, Nat.card (tow G n) ≤ B := fun n => by
    obtain ⟨h1, _, S, h3, h4, h5⟩ := hp n
    have := h1
    exact hB _ S h3 h4 h5
  obtain ⟨n, hn⟩ : ∃ n, Nat.card (tow G (n + 1)) ≤ Nat.card (tow G n) := by
    by_contra h
    push Not at h
    have : ∀ n, n ≤ Nat.card (tow G n) := fun n => by
      induction n with
      | zero => exact Nat.zero_le _
      | succ n ih => exact ih.trans_lt (h n)
    exact absurd (this (B + 1)) (by have := hb (B + 1); omega)
  refine ⟨n, fun m => tow G m, fun m => inferInstance, ⟨MulEquiv.refl _⟩,
    fun m => ⟨MulEquiv.refl _⟩, (hp n).2.1, fun φ => ?_⟩
  have := (hp n).1
  have : Finite (MulAut (tow G n)) := (hp (n + 1)).1
  have hbij := (conj_inj (hp n).2.1).bijective_of_nat_card_le hn
  obtain ⟨g, hg⟩ := hbij.2 φ
  exact ⟨g, fun x => by rw [← hg]; rfl⟩



end WTower

theorem solution (G : Type) [Group G] [Finite G]
    (hZ : ∀ z : G, (∀ x, z * x = x * z) → z = 1) :
    ∃ n : ℕ, ∃ (H : ℕ → Type) (_ : ∀ m, Group (H m)),
      Nonempty (H 0 ≃* G) ∧
      (∀ m, Nonempty (H (m + 1) ≃* MulAut (H m))) ∧
      (∀ z : H n, (∀ x, z * x = x * z) → z = 1) ∧
      (∀ φ : MulAut (H n), ∃ g : H n, ∀ x, φ x = g * x * g⁻¹) :=
  WTower.final G hZ
