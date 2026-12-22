import Mathlib
import Definitions.Def_ScottishBook166_Defs

open Set Topology
set_option linter.all false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SB166
section Rubin
variable {G : Type*} [Group G] {X : Type*} [TopologicalSpace X] [T2Space X]

def spt (ρ : G →* (X ≃ₜ X)) (f : G) : Set X := {x | ρ f x ≠ x}
def rsp (ρ : G →* (X ≃ₜ X)) (f : G) : Set X := interior (closure (spt ρ f))

structure Flex (ρ : G →* (X ≃ₜ X)) : Prop where
  inj : Function.Injective ρ
  trans : ∀ U : Set X, IsOpen U → ∀ p ∈ U, ∃ V : Set X, IsOpen V ∧ p ∈ V ∧
    ∀ q ∈ V, ∃ g : G, spt ρ g ⊆ U ∧ ρ g p = q
  exp : ∀ U : Set X, IsOpen U → U.Nonempty → ∃ g : G, spt ρ g ⊆ U ∧ g ^ 12 ≠ 1

variable {ρ : G →* (X ≃ₜ X)}

omit [T2Space X] in
theorem rmul (f g : G) (x : X) : ρ (f * g) x = ρ f (ρ g x) := by rw [map_mul]; rfl
omit [T2Space X] in
theorem rone (x : X) : ρ 1 x = x := by rw [map_one]; rfl
omit [T2Space X] in
theorem rinv (f : G) (x : X) : ρ f⁻¹ (ρ f x) = x := by rw [← rmul]; simp [rone]
omit [T2Space X] in
theorem rinv' (f : G) (x : X) : ρ f (ρ f⁻¹ x) = x := by rw [← rmul]; simp [rone]
omit [T2Space X] in
theorem fix_of {U : Set X} {f : G} (h : spt ρ f ⊆ U) {x : X} (hx : x ∉ U) : ρ f x = x := by
  by_contra h'; exact hx (h h')
omit [T2Space X] in
theorem fix_inv {f : G} {x : X} (h : ρ f x = x) : ρ f⁻¹ x = x := by
  conv_lhs => rw [← h]
  exact rinv f x

theorem spt_open (f : G) : IsOpen (spt ρ f) :=
  isOpen_ne_fun (ρ f).continuous continuous_id

theorem spt_sub_rsp (f : G) : spt ρ f ⊆ rsp ρ f :=
  interior_maximal subset_closure (spt_open f)

omit [T2Space X] in
theorem rsp_open (f : G) : IsOpen (rsp ρ f) := isOpen_interior

omit [T2Space X] in
theorem spt_map {f : G} {x : X} (h : x ∈ spt ρ f) : ρ f x ∈ spt ρ f := by
  intro h'; exact h ((ρ f).injective h')

omit [T2Space X] in
theorem spt_inv (f : G) : spt ρ f⁻¹ = spt ρ f := by
  ext x; simp only [spt, mem_ofPred_eq, not_iff_not]
  exact ⟨fun h => by simpa using fix_inv h, fix_inv⟩

omit [T2Space X] in
theorem spt_mul (f g : G) : spt ρ (f * g) ⊆ spt ρ f ∪ spt ρ g := by
  intro x hx
  by_contra h
  simp only [spt, mem_union, mem_ofPred_eq, not_or, not_not] at h
  exact hx (by rw [rmul, h.2, h.1])

omit [T2Space X] in
theorem spt_pow {f : G} {U : Set X} (h : spt ρ f ⊆ U) (n : ℕ) : spt ρ (f ^ n) ⊆ U := by
  induction n with
  | zero => intro x hx; exact absurd (by simp [rone]) hx
  | succ n ih => rw [pow_succ]; exact (spt_mul _ _).trans (union_subset ih h)

omit [T2Space X] in
theorem spt_conj (g f : G) : spt ρ (g * f * g⁻¹) = ρ g '' spt ρ f := by
  ext x; constructor
  · intro hx
    refine ⟨ρ g⁻¹ x, ?_, rinv' g x⟩
    intro h; apply hx; rw [rmul, rmul, h, rinv']
  · rintro ⟨y, hy, rfl⟩ h
    apply hy; rw [rmul, rmul, rinv] at h; exact (ρ g).injective h

omit [T2Space X] in
theorem rsp_conj (g f : G) : rsp ρ (g * f * g⁻¹) = ρ g '' rsp ρ f := by
  rw [rsp, spt_conj, rsp, (ρ g).image_interior, (ρ g).image_closure]

omit [T2Space X] in
theorem comm_of_disj (hi : Function.Injective ρ) {f g : G} (h : Disjoint (spt ρ f) (spt ρ g)) :
    Commute f g := by
  apply hi
  ext x
  rw [rmul, rmul]
  by_cases hf : x ∈ spt ρ f
  · have h1 : ρ g x = x := by by_contra h'; exact disjoint_left.1 h hf h'
    have h2 : ρ g (ρ f x) = ρ f x := by
      by_contra h'; exact disjoint_left.1 h (spt_map hf) h'
    rw [h1, h2]
  · have hf' : ρ f x = x := by simpa [spt] using hf
    by_cases hg : x ∈ spt ρ g
    · have : ρ f (ρ g x) = ρ g x := by
        by_contra h'; exact disjoint_left.1 h h' (spt_map hg)
      rw [this, hf']
    · have hg' : ρ g x = x := by simpa [spt] using hg
      rw [hg', hf', hg']

omit [T2Space X] in
theorem exists_moved (hi : Function.Injective ρ) {f : G} (h : f ≠ 1) : ∃ x, ρ f x ≠ x := by
  by_contra h'
  push Not at h'
  exact h (hi (by ext x; rw [h', rone]))

omit [T2Space X] in
theorem ne_one_of_moved {f : G} {x : X} (h : ρ f x ≠ x) : f ≠ 1 := by
  rintro rfl; exact h (rone x)

/-- small neighbourhood moved off itself -/
theorem exists_off {f : G} {x : X} (h : ρ f x ≠ x) {U : Set X} (hU : IsOpen U) (hx : x ∈ U) :
    ∃ W, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ ∀ y ∈ W, ρ f y ∉ W := by
  obtain ⟨A, B, hA, hB, hxA, hxB, hAB⟩ := t2_separation h
  refine ⟨B ∩ ρ f ⁻¹' A ∩ U, ((hB.inter (hA.preimage (ρ f).continuous)).inter hU), ⟨⟨hxB, hxA⟩, hx⟩,
    inter_subset_right, ?_⟩
  rintro y ⟨⟨_, h1⟩, _⟩ ⟨⟨h2, _⟩, _⟩
  exact disjoint_left.1 hAB h1 h2

omit [T2Space X] in
theorem not_comm {f k : G} {W : Set X} (hk : spt ρ k ⊆ W) (hk1 : ∃ y, ρ k y ≠ y)
    (hW : ∀ y ∈ W, ρ f y ∉ W) : ¬ Commute f k := by
  intro hc
  obtain ⟨y, hy⟩ := hk1
  have h1 : ρ (f * k) y = ρ (k * f) y := by rw [hc.eq]
  rw [rmul, rmul, fix_of hk (hW y (hk hy))] at h1
  exact hy ((ρ f).injective h1)

omit [T2Space X] in
theorem Flex.nontriv (H : Flex ρ) {U : Set X} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ g : G, spt ρ g ⊆ U ∧ ∃ y, ρ g y ≠ y := by
  obtain ⟨g, hg, h⟩ := H.exp U hU hne
  refine ⟨g, hg, exists_moved H.inj ?_⟩
  rintro rfl; simp at h

theorem Flex.noncomm (H : Flex ρ) {U : Set X} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ f g : G, spt ρ f ⊆ U ∧ spt ρ g ⊆ U ∧ ¬ Commute f g := by
  obtain ⟨g, hg, x, hx⟩ := H.nontriv hU hne
  obtain ⟨W, hW, hxW, hWU, hoff⟩ := exists_off hx hU (hg hx)
  obtain ⟨k, hk, hk'⟩ := H.nontriv hW ⟨x, hxW⟩
  exact ⟨g, k, hg, hk.trans hWU, not_comm hk hk' hoff⟩

def cm (a b : G) : G := a * b * a⁻¹ * b⁻¹

def AD (f g : G) : Prop := ∀ h : G, ¬ Commute f h → ∃ f1 f2 : G, Commute f1 g ∧ Commute f2 g ∧
  (cm f1 (cm f2 h)) ≠ 1 ∧ Commute (cm f1 (cm f2 h)) g

theorem ad_of_disj (H : Flex ρ) {f g : G} (hd : Disjoint (spt ρ f) (spt ρ g)) : AD f g := by
  intro h hh
  have : ∃ x ∈ spt ρ f, ρ h x ≠ x := by
    by_contra h'
    push Not at h'
    exact hh (comm_of_disj H.inj (disjoint_left.2 fun x hx hx' => hx' (h' x hx)))
  obtain ⟨x, hxf, hx⟩ := this
  obtain ⟨U, hU, hxU, hUf, hoff⟩ := exists_off hx (spt_open f) hxf
  obtain ⟨f1, f2, h1, h2, h12⟩ := H.noncomm hU ⟨x, hxU⟩
  have c1 : Commute f1 g := comm_of_disj H.inj (hd.mono_left (h1.trans hUf))
  have c2 : Commute f2 g := comm_of_disj H.inj (hd.mono_left (h2.trans hUf))
  have hc : Commute f1 (h * f2⁻¹ * h⁻¹) := by
    apply comm_of_disj H.inj
    rw [spt_conj, spt_inv, disjoint_left]
    rintro _ hy ⟨y, hy2, rfl⟩
    exact hoff y (h2 hy2) (h1 hy)
  have key : (cm f1 (cm f2 h)) = cm f1 f2 := by
    have e1 : cm f2 h = f2 * (h * f2⁻¹ * h⁻¹) := by simp [cm, mul_assoc]
    rw [e1, cm, cm]
    have := hc.inv_left.eq
    generalize h * f2⁻¹ * h⁻¹ = c at this
    calc f1 * (f2 * c) * f1⁻¹ * (f2 * c)⁻¹ = f1 * f2 * (c * f1⁻¹) * c⁻¹ * f2⁻¹ := by group
      _ = _ := by rw [← this]; group
  refine ⟨f1, f2, c1, c2, ?_, ?_⟩
  · rw [key]
    intro h'
    apply h12
    unfold cm at h'
    rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h'
    exact h'
  · rw [key, cm]
    exact ((c1.mul_left c2).mul_left c1.inv_left).mul_left c2.inv_left

omit [T2Space X] in
theorem comm_spt {k φ : G} (hc : Commute k φ) {z : X} (hz : ρ k z ≠ z) : ρ k (ρ φ z) ≠ ρ φ z := by
  intro h
  rw [← rmul, hc.eq, rmul] at h
  exact hz ((ρ φ).injective h)

theorem disj_of_ad (H : Flex ρ) {f g : G} (ha : AD f g) :
    Disjoint (spt ρ f) (spt ρ (g ^ 12)) := by
  rw [disjoint_left]
  intro x hxf hxg
  have hd : ∀ d, d ∣ 12 → ρ (g ^ d) x ≠ x := by
    rintro d ⟨e, he⟩ h
    apply hxg
    rw [he, pow_mul]
    clear he
    induction e with
    | zero => simp [rone]
    | succ n ih => rw [pow_succ, rmul, h, ih]
  obtain ⟨U1, hU1, hx1, -, o1⟩ := exists_off (hd 1 (by norm_num)) isOpen_univ (mem_univ x)
  obtain ⟨U2, hU2, hx2, s2, o2⟩ := exists_off (hd 2 (by norm_num)) hU1 hx1
  obtain ⟨U3, hU3, hx3, s3, o3⟩ := exists_off (hd 3 (by norm_num)) hU2 hx2
  obtain ⟨U4, hU4, hx4, s4, o4⟩ := exists_off (hd 4 (by norm_num)) hU3 hx3
  obtain ⟨U, hU, hxU, s5, o5⟩ := exists_off hxf hU4 hx4
  have o : ∀ d, 1 ≤ d → d ≤ 4 → ∀ y ∈ U, ρ (g ^ d) y ∉ U := by
    intro d h1 h4 y hy hy'
    have y4 := s5 hy
    have y4' := s5 hy'
    interval_cases d
    · exact o1 y (s2 (s3 (s4 y4))) (s2 (s3 (s4 y4')))
    · exact o2 y (s3 (s4 y4)) (s3 (s4 y4'))
    · exact o3 y (s4 y4) (s4 y4')
    · exact o4 y y4 y4'
  obtain ⟨h, hh, hh'⟩ := H.nontriv hU ⟨x, hxU⟩
  obtain ⟨f1, f2, c1, c2, hk, hkg⟩ := ha h (not_comm hh hh' o5)
  obtain ⟨y, hy⟩ := exists_moved H.inj hk
  have hhi : ∀ z, z ∉ U → ρ h⁻¹ z = z := fun z hz => fix_inv (fix_of hh hz)
  have hcov : ∀ z, ρ (cm f1 (cm f2 h)) z ≠ z → ∃ i : Fin 4,
      ρ ((![1, f1, f2, f1 * f2] i)⁻¹) z ∈ U := by
    intro z hz
    by_contra hcon
    push Not at hcon
    have a0 : z ∉ U := by simpa [rone] using hcon 0
    have a1 : ρ f1⁻¹ z ∉ U := by simpa using hcon 1
    have a2 : ρ f2⁻¹ z ∉ U := by simpa using hcon 2
    have a3 : ρ f2⁻¹ (ρ f1⁻¹ z) ∉ U := by
      have := hcon 3
      simpa [mul_inv_rev, rmul] using this
    apply hz
    have e : (cm f1 (cm f2 h)) = f1 * (f2 * (h * (f2⁻¹ * (h⁻¹ * (f1⁻¹ * (h * (f2 * (h⁻¹ * f2⁻¹)))))))) := by
      simp [cm, mul_assoc]
    rw [e]
    simp only [rmul]
    rw [hhi _ a2, rinv', fix_of hh a0, hhi _ a1, fix_of hh a3, rinv', rinv']
  have hmv : ∀ i : ℕ, ρ (cm f1 (cm f2 h)) (ρ (g ^ i) y) ≠ ρ (g ^ i) y := fun i =>
    comm_spt (hkg.pow_right i) hy
  choose φ hφ using fun i : Fin 5 => hcov _ (hmv i)
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt φ (by simp)
  have hcg : ∀ i : Fin 4, Commute (![1, f1, f2, f1 * f2] i)⁻¹ g := by
    intro i
    apply Commute.inv_left
    fin_cases i
    · exact Commute.one_left g
    · exact c1
    · exact c2
    · exact c1.mul_left c2
  have main : ∀ i j : Fin 5, i < j → φ i = φ j → False := by
    intro i j hij he
    have hi := hφ i
    have hj := hφ j
    rw [← he] at hj
    have hij' : (i : ℕ) < j := hij
    have hj5 := j.isLt
    refine o (j - i) (by omega) (by omega) _ hi ?_
    rw [← rmul, ((hcg (φ i)).pow_right _).symm.eq, rmul, ← rmul (g ^ _) (g ^ _), ← pow_add,
      Nat.sub_add_cancel hij'.le]
    exact hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact main i j h he
  · exact main j i h he.symm

def InR (h f : G) : Prop := ∀ g : G, AD f g → Commute h (g ^ 12)

theorem inR_iff (H : Flex ρ) (h f : G) : InR h f ↔ spt ρ h ⊆ rsp ρ f := by
  constructor
  · intro hi
    by_contra hcon
    have : ¬ spt ρ h ⊆ closure (spt ρ f) := fun h' => hcon (interior_maximal h' (spt_open h))
    obtain ⟨x, hx, hxf⟩ := not_subset.1 this
    obtain ⟨U, hU, hxU, hUf, hoff⟩ := exists_off hx isClosed_closure.isOpen_compl hxf
    obtain ⟨g, hg, hg12⟩ := H.exp U hU ⟨x, hxU⟩
    have hAD : AD f g := ad_of_disj H (disjoint_left.2 fun y h1 h2 => hUf (hg h2) (subset_closure h1))
    exact not_comm (spt_pow hg 12) (exists_moved H.inj hg12) hoff (hi g hAD)
  · intro hs g hg
    apply comm_of_disj H.inj
    have := disj_of_ad H hg
    have h2 := (this.closure_left (spt_open _))
    exact h2.mono_left (hs.trans interior_subset)

theorem rsp_sub_iff (H : Flex ρ) (f k : G) : rsp ρ f ⊆ rsp ρ k ↔ ∀ h, InR h f → InR h k := by
  constructor
  · intro h g hg; rw [inR_iff H] at *; exact hg.trans h
  · intro h
    apply interior_maximal _ isOpen_interior
    by_contra hcon
    obtain ⟨x, hx, hxk⟩ := not_subset.1 hcon
    obtain ⟨g, hg, y, hy⟩ := H.nontriv ((rsp_open f).inter isClosed_closure.isOpen_compl) ⟨x, hx, hxk⟩
    have := h g ((inR_iff H _ _).2 (hg.trans inter_subset_left))
    rw [inR_iff H] at this
    exact (hg hy).2 (interior_subset (this hy))

theorem rsp_disj_iff (H : Flex ρ) (f k : G) :
    Disjoint (rsp ρ f) (rsp ρ k) ↔ ∀ h, InR h f → InR h k → h = 1 := by
  constructor
  · intro hd h h1 h2
    rw [inR_iff H] at h1 h2
    by_contra hne
    obtain ⟨x, hx⟩ := exists_moved H.inj hne
    exact disjoint_left.1 hd (h1 hx) (h2 hx)
  · intro h
    by_contra hcon
    obtain ⟨x, h1, h2⟩ := not_disjoint_iff.1 hcon
    obtain ⟨g, hg, y, hy⟩ := H.nontriv ((rsp_open f).inter (rsp_open k)) ⟨x, h1, h2⟩
    exact ne_one_of_moved hy (h g ((inR_iff H _ _).2 (hg.trans inter_subset_left))
      ((inR_iff H _ _).2 (hg.trans inter_subset_right)))

omit [T2Space X] in
theorem Flex.exists_ne (H : Flex ρ) {V : Set X} (hV : IsOpen V) (hne : V.Nonempty) (x : X) :
    ∃ q ∈ V, q ≠ x := by
  obtain ⟨g, hg, y, hy⟩ := H.nontriv hV hne
  by_cases h : y = x
  · exact ⟨_, hg (spt_map hy), h ▸ hy⟩
  · exact ⟨y, hg hy, h⟩

theorem basis [LocallyCompactSpace X] (H : Flex ρ) {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U) :
    ∃ f, x ∈ rsp ρ f ∧ closure (rsp ρ f) ⊆ U ∧ IsCompact (closure (rsp ρ f)) := by
  obtain ⟨K, hK, hxK, hKU⟩ := exists_compact_subset hU hx
  obtain ⟨V, hV, hxV, h⟩ := H.trans (interior K) isOpen_interior x hxK
  obtain ⟨q, hq, hqx⟩ := H.exists_ne hV ⟨x, hxV⟩ x
  obtain ⟨g, hg, hgx⟩ := h q hq
  have hc : closure (rsp ρ g) ⊆ K := by
    apply closure_minimal _ hK.isClosed
    exact interior_subset.trans (closure_minimal (hg.trans interior_subset) hK.isClosed)
  exact ⟨g, spt_sub_rsp g (by change ρ g x ≠ x; rw [hgx]; exact hqx), hc.trans hKU,
    hK.of_isClosed_subset isClosed_closure hc⟩

theorem rsp_nonempty (H : Flex ρ) (f : G) : (rsp ρ f).Nonempty ↔ f ≠ 1 := by
  constructor
  · rintro ⟨x, hx⟩ rfl
    have : spt ρ (1 : G) = ∅ := by ext x; simp [spt, rone]
    simp [rsp, this] at hx
  · intro h; obtain ⟨x, hx⟩ := exists_moved H.inj h; exact ⟨x, spt_sub_rsp f hx⟩

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] {σ : G →* (Y ≃ₜ Y)}

def Rel (ρ : G →* (X ≃ₜ X)) (σ : G →* (Y ≃ₜ Y)) (x : X) (y : Y) : Prop :=
  ∀ f, x ∈ rsp ρ f → y ∈ closure (rsp σ f)

theorem rel_symm [LocallyCompactSpace X] (H : Flex ρ) (K : Flex σ) {x : X} {y : Y}
    (h : Rel ρ σ x y) : Rel σ ρ y x := by
  intro k hk
  by_contra hx
  obtain ⟨f, hxf, hf, -⟩ := basis H isClosed_closure.isOpen_compl hx
  have hd : Disjoint (rsp ρ f) (rsp ρ k) :=
    disjoint_left.2 fun z h1 h2 => hf (subset_closure h1) (subset_closure h2)
  have hd' : Disjoint (rsp σ f) (rsp σ k) := by rwa [rsp_disj_iff K, ← rsp_disj_iff H]
  exact disjoint_left.1 (hd'.closure_left (rsp_open k)) (h f hxf) hk

omit [T2Space X] [T2Space Y] in
theorem rel_equiv {x : X} {y : Y} (h : Rel ρ σ x y) (g : G) : Rel ρ σ (ρ g x) (σ g y) := by
  intro f hf
  have : x ∈ rsp ρ (g⁻¹ * f * g⁻¹⁻¹) := by
    rw [rsp_conj]; exact ⟨_, hf, rinv g x⟩
  have := h _ this
  rw [rsp_conj, ← (σ g⁻¹).image_closure] at this
  obtain ⟨z, hz, hz'⟩ := this
  rw [← hz', rinv']; exact hz

theorem rel_up [LocallyCompactSpace X] [LocallyCompactSpace Y] (H : Flex ρ) (K : Flex σ) {x : X} {y : Y}
    (h : Rel ρ σ x y) {j : G} (hj : y ∈ rsp σ j) : x ∈ rsp ρ j := by
  by_contra hx
  obtain ⟨V, hV, hyV, hVt⟩ := K.trans _ (rsp_open j) y hj
  have h1 : ∀ y1 ∈ V, Rel ρ σ x y1 := by
    intro y1 hy1
    obtain ⟨g, hg, hgy⟩ := hVt y1 hy1
    have hg' : spt ρ g ⊆ rsp ρ j := by rwa [← inR_iff H, inR_iff K]
    have := rel_equiv h g
    rwa [fix_of hg' hx, hgy] at this
  obtain ⟨l, hyl, hlV, -⟩ := basis K hV hyV
  have h2 : ∀ f, x ∈ rsp ρ f → rsp ρ l ⊆ rsp ρ f := by
    intro f hf
    rw [rsp_sub_iff H, ← rsp_sub_iff K]
    have h3 : rsp σ l ⊆ closure (rsp σ f) := fun y1 hy1 => h1 y1 (hlV (subset_closure hy1)) f hf
    have h4 : closure (rsp σ f) ⊆ closure (spt σ f) :=
      closure_minimal interior_subset isClosed_closure
    exact interior_maximal (h3.trans h4) (rsp_open l)
  have hne : (rsp ρ l).Nonempty := by
    rw [rsp_nonempty H, ← rsp_nonempty K]; exact ⟨y, hyl⟩
  obtain ⟨z, hz, hzx⟩ := H.exists_ne (rsp_open l) hne x
  obtain ⟨f, hxf, hf, -⟩ := basis H (isOpen_compl_singleton (x := z)) (Ne.symm hzx)
  exact hf (subset_closure (h2 f hxf hz)) rfl

theorem rel_exists [LocallyCompactSpace X] [LocallyCompactSpace Y] (H : Flex ρ) (K : Flex σ) (x : X) :
    ∃ y, Rel ρ σ x y := by
  obtain ⟨V, hV, hxV, hVt⟩ := H.trans univ isOpen_univ x (mem_univ x)
  obtain ⟨f0, hx0, hf0, -⟩ := basis H hV hxV
  have hne : (rsp σ f0).Nonempty := by
    rw [rsp_nonempty K, ← rsp_nonempty H]; exact ⟨x, hx0⟩
  obtain ⟨y0, hy0⟩ := hne
  obtain ⟨k, hyk, hk, hkc⟩ := basis K (rsp_open f0) hy0
  have hk' : rsp ρ k ⊆ rsp ρ f0 := by
    rw [rsp_sub_iff H, ← rsp_sub_iff K]; exact subset_closure.trans hk
  have hne : (rsp ρ k).Nonempty := by
    rw [rsp_nonempty H, ← rsp_nonempty K]; exact ⟨y0, hyk⟩
  obtain ⟨q, hq⟩ := hne
  obtain ⟨g, -, hg⟩ := hVt q (hf0 (subset_closure (hk' hq)))
  have hx1 : x ∈ rsp ρ (g⁻¹ * k * g⁻¹⁻¹) := by
    rw [rsp_conj]; exact ⟨q, hq, by rw [← hg, rinv]⟩
  have hc1 : IsCompact (closure (rsp σ (g⁻¹ * k * g⁻¹⁻¹))) := by
    rw [rsp_conj, ← (σ g⁻¹).image_closure]; exact hkc.image (σ g⁻¹).continuous
  generalize g⁻¹ * k * g⁻¹⁻¹ = f1 at hx1 hc1
  obtain ⟨y, -, hy⟩ := hc1.inter_iInter_nonempty (fun f : {f // x ∈ rsp ρ f} => closure (rsp σ f.1))
    (fun _ => isClosed_closure) (by
      intro u
      have ho : IsOpen (rsp ρ f1 ∩ ⋂ i ∈ u, rsp ρ i.1) :=
        (rsp_open f1).inter (isOpen_biInter_finset fun i _ => rsp_open i.1)
      obtain ⟨f, hxf, hf, -⟩ := basis H ho ⟨hx1, mem_iInter₂.2 fun i _ => i.2⟩
      have hne : (rsp σ f).Nonempty := by
        rw [rsp_nonempty K, ← rsp_nonempty H]; exact ⟨x, hxf⟩
      obtain ⟨y, hy⟩ := hne
      have hs : ∀ k, rsp ρ f ⊆ rsp ρ k → y ∈ closure (rsp σ k) := by
        intro k hk; rw [rsp_sub_iff H, ← rsp_sub_iff K] at hk; exact subset_closure (hk hy)
      have hf' := subset_closure.trans hf
      exact ⟨y, hs _ (hf'.trans inter_subset_left), mem_iInter₂.2 fun i hi =>
        hs _ (hf'.trans (inter_subset_right.trans (iInter₂_subset i hi)))⟩)
  exact ⟨y, fun f hf => mem_iInter.1 hy ⟨f, hf⟩⟩

theorem rel_unique [LocallyCompactSpace X] [LocallyCompactSpace Y] (H : Flex ρ) (K : Flex σ) {x : X} {y y' : Y}
    (h : Rel ρ σ x y) (h' : Rel ρ σ x y') : y = y' := by
  by_contra hne
  obtain ⟨l, hyl, hl, -⟩ := basis K (isOpen_compl_singleton (x := y')) hne
  exact hl (subset_closure (rel_up K H (rel_symm H K h') (rel_up H K h hyl))) rfl

theorem rubin_abstract [LocallyCompactSpace X] [LocallyCompactSpace Y] (H : Flex ρ) (K : Flex σ) :
    ∃ Ψ : X ≃ₜ Y, ∀ g x, Ψ (ρ g x) = σ g (Ψ x) := by
  choose F hF using rel_exists H K
  choose F' hF' using rel_exists K H
  have hc : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [ContinuousAt, (nhds_basis_opens (F x)).tendsto_right_iff]
    rintro U ⟨hU1, hU2⟩
    obtain ⟨l, hyl, hl, -⟩ := basis K hU2 hU1
    filter_upwards [(rsp_open l).mem_nhds (rel_up H K (hF x) hyl)] with z hz
    exact hl (subset_closure (rel_up K H (rel_symm H K (hF z)) hz))
  have hc' : Continuous F' := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [ContinuousAt, (nhds_basis_opens (F' x)).tendsto_right_iff]
    rintro U ⟨hU1, hU2⟩
    obtain ⟨l, hyl, hl, -⟩ := basis H hU2 hU1
    filter_upwards [(rsp_open l).mem_nhds (rel_up K H (hF' x) hyl)] with z hz
    exact hl (subset_closure (rel_up H K (rel_symm K H (hF' z)) hz))
  refine ⟨⟨⟨F, F', fun x => ?_, fun y => ?_⟩, hc, hc'⟩, fun g x => ?_⟩
  · exact rel_unique K H (hF' (F x)) (rel_symm H K (hF x))
  · exact rel_unique H K (hF (F' y)) (rel_symm K H (hF' y))
  · exact rel_unique H K (hF _) (rel_equiv (hF x) g)

end Rubin
end SB166

open Set Topology
set_option linter.all false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SB166
section Push

/-- homeomorphisms supported in `C` -/
def SG {X : Type*} [TopologicalSpace X] (C : Set X) : Subgroup (X ≃ₜ X) where
  carrier := {h | ∀ x ∉ C, h x = x}
  mul_mem' {a b} ha hb x hx := by
    change a (b x) = x; rw [hb x hx, ha x hx]
  one_mem' _ _ := rfl
  inv_mem' {a} ha x hx := by
    change a.symm x = x; rw [Homeomorph.symm_apply_eq, ha x hx]

theorem SG_maps {X : Type*} [TopologicalSpace X] {C : Set X} {h : X ≃ₜ X} (hh : h ∈ SG C) {x : X}
    (hx : x ∈ C) : h x ∈ C := by
  by_contra h'
  have := hh _ h'
  exact h' (by rw [h.injective this]; exact hx)

variable {X : Type*} [TopologicalSpace X] [T2Space X] {E : Type*} [TopologicalSpace E]

open Classical in
noncomputable def extF (e : OpenPartialHomeomorph X E) (h : E ≃ₜ E) (x : X) : X :=
  if x ∈ e.source then e.symm (h (e x)) else x

theorem extF_mem (e : OpenPartialHomeomorph X E) {C : Set E} (hC : C ⊆ e.target)
    {h : E ≃ₜ E} (hh : h ∈ SG C) {x : X} (hx : x ∈ e.source) : h (e x) ∈ e.target := by
  by_cases hc : e x ∈ C
  · exact hC (SG_maps hh hc)
  · rw [hh _ hc]; exact e.map_source hx

theorem extF_cont (e : OpenPartialHomeomorph X E) {C : Set E} (hC : C ⊆ e.target) (hc : IsCompact C)
    {h : E ≃ₜ E} (hh : h ∈ SG C) : Continuous (extF e h) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ e.source
  · have h1 : ContinuousAt (fun x => e.symm (h (e x))) x := by
      have h2 := e.continuousAt_symm (extF_mem e hC hh hx)
      exact ContinuousAt.comp (f := fun x => h (e x)) h2
        (h.continuous.continuousAt.comp (e.continuousAt hx))
    refine h1.congr ?_
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    simp [extF, hy]
  · have hK : IsClosed (e.symm '' C) :=
      (hc.image_of_continuousOn (e.continuousOn_symm.mono hC)).isClosed
    have hxK : x ∈ (e.symm '' C)ᶜ := by
      rintro ⟨y, hy, rfl⟩; exact hx (e.map_target (hC hy))
    refine continuousAt_id.congr ?_
    filter_upwards [hK.isOpen_compl.mem_nhds hxK] with y hy
    by_cases hys : y ∈ e.source
    · have : e y ∉ C := fun h' => hy ⟨_, h', e.left_inv hys⟩
      simp [extF, hys, hh _ this]
    · simp [extF, hys]

theorem extF_comp (e : OpenPartialHomeomorph X E) {C : Set E} (hC : C ⊆ e.target)
    {h k : E ≃ₜ E} (hk : k ∈ SG C) (x : X) :
    extF e (h * k) x = extF e h (extF e k x) := by
  by_cases hx : x ∈ e.source
  · have h1 := extF_mem e hC hk hx
    simp only [extF, hx, if_true, e.map_target h1, e.right_inv h1]
    rfl
  · simp [extF, hx]

theorem extF_one (e : OpenPartialHomeomorph X E) (x : X) : extF e 1 x = x := by
  by_cases hx : x ∈ e.source
  · simp only [extF, hx, if_true]; exact e.left_inv hx
  · simp [extF, hx]

noncomputable def ext (e : OpenPartialHomeomorph X E) {C : Set E} (hC : C ⊆ e.target)
    (hc : IsCompact C) : SG C →* (X ≃ₜ X) where
  toFun h :=
    { toFun := extF e h.1
      invFun := extF e (h⁻¹).1
      left_inv := fun x => by
        rw [← extF_comp e hC h.2, ← Subgroup.coe_mul, inv_mul_cancel, Subgroup.coe_one, extF_one]
      right_inv := fun x => by
        rw [← extF_comp e hC (h⁻¹).2, ← Subgroup.coe_mul, mul_inv_cancel, Subgroup.coe_one, extF_one]
      continuous_toFun := extF_cont e hC hc h.2
      continuous_invFun := extF_cont e hC hc (h⁻¹).2 }
  map_one' := by ext x; exact extF_one e x
  map_mul' h k := by ext x; exact extF_comp e hC k.2 x

theorem ext_apply (e : OpenPartialHomeomorph X E) {C : Set E} (hC : C ⊆ e.target)
    (hc : IsCompact C) (h : SG C) {x : X} (hx : x ∈ e.source) :
    ext e hC hc h x = e.symm (h.1 (e x)) := by
  change extF e h.1 x = _; simp [extF, hx]

theorem ext_fix (e : OpenPartialHomeomorph X E) {C : Set E} (hC : C ⊆ e.target)
    (hc : IsCompact C) (h : SG C) {x : X} (hx : x ∉ e.symm '' C) :
    ext e hC hc h x = x := by
  change extF e h.1 x = _
  by_cases hs : x ∈ e.source
  · have : e x ∉ C := fun h' => hx ⟨_, h', e.left_inv hs⟩
    simp [extF, hs, h.2 _ this]
  · simp [extF, hs]
end Push

section Lin
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem perturb {φ : E → E} {K : NNReal} (hK : K < 1) (hφ : LipschitzWith K φ) :
    ∃ h : E ≃ₜ E, ∀ x, h x = x + φ x := by
  have ha : ApproximatesLinearOn (fun x => x + φ x)
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) univ K := by
    intro x _ y _
    have : x + φ x - (y + φ y) - ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) (x - y)
        = φ x - φ y := by simp; abel
    rw [this]; exact hφ.norm_sub_le x y
  have hc : Subsingleton E ∨ K < ‖((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E).symm : E →L[ℝ] E)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial E with h | h
    · exact Or.inl h
    · right
      have : ‖((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E).symm : E →L[ℝ] E)‖₊ = 1 := by
        ext; exact ContinuousLinearMap.norm_id
      rw [this]; simpa using hK
  exact ⟨ha.toHomeomorph _ hc, fun x => rfl⟩

theorem bump (c : E) (r : ℝ) {v : E} (hv : ‖v‖ < 1) :
    ∃ h : E ≃ₜ E, ∀ x, h x = x + (max 0 (r - ‖x - c‖)) • v := by
  refine perturb (K := ‖v‖₊) (by exact_mod_cast hv) (φ := fun x => (max 0 (r - ‖x - c‖)) • v) ?_
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, ← sub_smul, norm_smul, mul_comm, coe_nnnorm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [Real.norm_eq_abs, dist_eq_norm]
  have h1 : |max 0 (r - ‖x - c‖) - max 0 (r - ‖y - c‖)| ≤ |(r - ‖x - c‖) - (r - ‖y - c‖)| := by
    simpa [max_comm] using abs_max_sub_max_le_abs (r - ‖x - c‖) (r - ‖y - c‖) 0
  refine h1.trans ?_
  have h2 : (r - ‖x - c‖) - (r - ‖y - c‖) = ‖y - c‖ - ‖x - c‖ := by ring
  rw [h2]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [sub_sub_sub_cancel_right, norm_sub_rev]
end Lin

section Mfd
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]

omit [T2Space M] [Nontrivial E] in
theorem chart_ball {U : Set M} (hU : IsOpen U) {p : M} (hp : p ∈ U) :
    ∃ r > 0, Metric.closedBall (chartAt E p p) r ⊆ (chartAt E p).target ∩ (chartAt E p).symm ⁻¹' U := by
  have h1 : IsOpen ((chartAt E p).target ∩ (chartAt E p).symm ⁻¹' U) :=
    (chartAt E p).isOpen_inter_preimage_symm hU
  exact Metric.nhds_basis_closedBall.mem_iff.1 (h1.mem_nhds ⟨mem_chart_target E p, by
    simpa [(chartAt E p).left_inv (mem_chart_source E p)] using hp⟩)

variable (E) in
include E in
omit [Nontrivial E] in
theorem push {U : Set M} (hU : IsOpen U) {p : M} (hp : p ∈ U) : ∃ V : Set M, IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧
    ∀ q ∈ V, ∃ H : M ≃ₜ M, (∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ x ∉ K, H x = x) ∧ H p = q := by
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨r, hr, hb⟩ := chart_ball (E := E) hU hp
  have ht := hb.trans inter_subset_left
  have hs := mem_chart_source E p
  refine ⟨(chartAt E p).source ∩ chartAt E p ⁻¹' Metric.ball (chartAt E p p) r,
    (chartAt E p).isOpen_inter_preimage Metric.isOpen_ball, ⟨hs, Metric.mem_ball_self hr⟩, ?_, ?_⟩
  · rintro x ⟨hx1, hx2⟩
    have := (hb (Metric.ball_subset_closedBall hx2)).2
    simpa [(chartAt E p).left_inv hx1] using this
  · rintro q ⟨hq1, hq2⟩
    have hv : ‖(1 / r) • (chartAt E p q - chartAt E p p)‖ < 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_lt_iff₀ hr, mul_one,
        ← dist_eq_norm]
      exact hq2
    obtain ⟨h, hh⟩ := bump (chartAt E p p) r hv
    have hm : h ∈ SG (Metric.closedBall (chartAt E p p) r) := by
      intro x hx
      rw [hh, max_eq_left, zero_smul, add_zero]
      rw [Metric.mem_closedBall, dist_eq_norm] at hx; linarith
    refine ⟨ext (chartAt E p) ht (isCompact_closedBall _ _) ⟨h, hm⟩, ⟨_,
      (isCompact_closedBall _ _).image_of_continuousOn ((chartAt E p).continuousOn_symm.mono ht), ?_,
      fun x hx => ext_fix _ _ _ _ hx⟩, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩; exact (hb hx).2
    · rw [ext_apply _ _ _ _ hs]
      change (chartAt E p).symm (h _) = q
      have : h (chartAt E p p) = chartAt E p q := by
        rw [hh, sub_self, norm_zero, sub_zero, max_eq_right hr.le, smul_smul, mul_one_div_cancel hr.ne',
          one_smul]; abel
      rw [this, (chartAt E p).left_inv hq1]

variable (E) in
include E in
theorem tor {U : Set M} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ H : M ≃ₜ M, (∀ x ∉ U, H x = x) ∧ H ^ 12 ≠ 1 := by
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨p, hp⟩ := hne
  obtain ⟨r, hr, hb⟩ := chart_ball (E := E) hU hp
  have ht := hb.trans inter_subset_left
  have hs := mem_chart_source E p
  obtain ⟨v, hv⟩ := exists_norm_eq E (c := 1 / 2) (by norm_num)
  obtain ⟨h, hh⟩ := bump (chartAt E p p) r (v := v) (by rw [hv]; norm_num)
  have hm : h ∈ SG (Metric.closedBall (chartAt E p p) r) := by
    intro x hx
    rw [hh, max_eq_left, zero_smul, add_zero]
    rw [Metric.mem_closedBall, dist_eq_norm] at hx; linarith
  refine ⟨ext (chartAt E p) ht (isCompact_closedBall _ _) ⟨h, hm⟩, fun x hx => ext_fix _ _ _ _ ?_, ?_⟩
  · rintro ⟨y, hy, rfl⟩; exact hx (hb hy).2
  · intro h1
    have key : ∀ n : ℕ, ∃ a : ℝ, 0 ≤ a ∧ (1 ≤ n → r ≤ a) ∧
        (h ^ n) (chartAt E p p) = chartAt E p p + a • v := by
      intro n
      induction n with
      | zero => exact ⟨0, le_rfl, by simp, by simp⟩
      | succ n ih =>
        obtain ⟨a, ha, -, h2⟩ := ih
        have h3 : (h ^ (n + 1)) (chartAt E p p) = h ((h ^ n) (chartAt E p p)) := by
          rw [pow_succ']; rfl
        refine ⟨a + max 0 (r - a / 2), by positivity, fun _ => ?_, ?_⟩
        · have := le_max_right 0 (r - a / 2); linarith
        · rw [h3, h2, hh, add_sub_cancel_left, norm_smul, hv, Real.norm_of_nonneg ha, add_smul, add_assoc]
          congr 4; ring
    obtain ⟨a, ha, hra, h12⟩ := key 12
    rw [← map_pow] at h1
    have h2 := ext_apply (chartAt E p) ht (isCompact_closedBall _ _)
      ((⟨h, hm⟩ : SG (Metric.closedBall (chartAt E p p) r)) ^ 12) hs
    rw [h1] at h2
    have h3 : (((⟨h, hm⟩ : SG (Metric.closedBall (chartAt E p p) r)) ^ 12 :
      SG (Metric.closedBall (chartAt E p p) r)) : E ≃ₜ E) = h ^ 12 := rfl
    have hmem : (h ^ 12) (chartAt E p p) ∈ (chartAt E p).target := by
      rw [← h3]; exact extF_mem _ ht (Subtype.prop _) hs
    rw [h3] at h2
    have h4 : chartAt E p p = (h ^ 12) (chartAt E p p) := by
      rw [← (chartAt E p).right_inv hmem, ← h2]; rfl
    rw [h12, left_eq_add, smul_eq_zero] at h4
    rcases h4 with h4 | h4
    · have := hra (by norm_num); linarith
    · rw [h4, norm_zero] at hv; norm_num at hv

variable (E) in
include E in
omit [Nontrivial E] in
theorem conn_trans {O : Set M} (hO : IsOpen O) (hc : IsPreconnected O) {x y : M} (hx : x ∈ O) (hy : y ∈ O) :
    ∃ H : M ≃ₜ M, (∃ K, IsCompact K ∧ K ⊆ O ∧ ∀ x ∉ K, H x = x) ∧ H x = y := by
  let P : M → Prop := fun z => ∃ H : M ≃ₜ M, (∃ K, IsCompact K ∧ K ⊆ O ∧ ∀ x ∉ K, H x = x) ∧ H x = z
  have comp : ∀ (z w : M) (H : M ≃ₜ M), (∃ K, IsCompact K ∧ K ⊆ O ∧ ∀ x ∉ K, H x = x) → H z = w →
      P z → P w := by
    rintro z w H ⟨K, hK, hKO, hf⟩ hzw ⟨H', ⟨K', hK', hKO', hf'⟩, h'⟩
    refine ⟨H'.trans H, ⟨K ∪ K', hK.union hK', union_subset hKO hKO', fun a ha => ?_⟩, ?_⟩
    · rw [mem_union, not_or] at ha
      rw [Homeomorph.trans_apply, hf' a ha.2, hf a ha.1]
    · rw [Homeomorph.trans_apply, h', hzw]
  have inv : ∀ (z w : M) (H : M ≃ₜ M), (∃ K, IsCompact K ∧ K ⊆ O ∧ ∀ x ∉ K, H x = x) → H z = w →
      P w → P z := by
    rintro z w H ⟨K, hK, hKO, hf⟩ hzw hP
    refine comp w z H.symm ⟨K, hK, hKO, fun a ha => ?_⟩ ?_ hP
    · rw [Homeomorph.symm_apply_eq, hf a ha]
    · rw [Homeomorph.symm_apply_eq, hzw]
  choose! V hV hpV hVO hVt using fun p (hp : p ∈ O) => push E hO hp
  by_contra hcon
  have hcon' : ¬ P y := hcon
  have hPx : P x := ⟨Homeomorph.refl M, ⟨∅, isCompact_empty, empty_subset _, fun _ _ => rfl⟩, rfl⟩
  obtain ⟨z, hz, hz1, hz2⟩ := hc (⋃ p ∈ {p | p ∈ O ∧ P p}, V p) (⋃ p ∈ {p | p ∈ O ∧ ¬ P p}, V p)
    (isOpen_biUnion fun p hp => hV p hp.1) (isOpen_biUnion fun p hp => hV p hp.1)
    (fun p hp => by
      by_cases h : P p
      · exact Or.inl (mem_biUnion (show p ∈ {p | p ∈ O ∧ P p} from ⟨hp, h⟩) (hpV p hp))
      · exact Or.inr (mem_biUnion (show p ∈ {p | p ∈ O ∧ ¬ P p} from ⟨hp, h⟩) (hpV p hp)))
    ⟨x, hx, mem_biUnion (show x ∈ {p | p ∈ O ∧ P p} from ⟨hx, hPx⟩) (hpV x hx)⟩
    ⟨y, hy, mem_biUnion (show y ∈ {p | p ∈ O ∧ ¬ P p} from ⟨hy, hcon'⟩) (hpV y hy)⟩
  obtain ⟨p, ⟨hpO, hp⟩, hpz⟩ := mem_iUnion₂.1 hz1
  obtain ⟨q, ⟨hqO, hq⟩, hqz⟩ := mem_iUnion₂.1 hz2
  obtain ⟨H, h1, h2⟩ := hVt p hpO z hpz
  obtain ⟨H', h1', h2'⟩ := hVt q hqO z hqz
  exact hq (inv q z H' h1' h2' (comp p z H h1 h2 hp))

variable (E) in
include E in
theorem flex_id : Flex (MonoidHom.id (M ≃ₜ M)) where
  inj := fun _ _ h => h
  trans U hU p hp := by
    obtain ⟨V, hV, hpV, -, h⟩ := push E hU hp
    refine ⟨V, hV, hpV, fun q hq => ?_⟩
    obtain ⟨H, ⟨K, -, hK, hf⟩, hH⟩ := h q hq
    exact ⟨H, fun x hx => by by_contra h'; exact hx (hf x fun h'' => h' (hK h'')), hH⟩
  exp U hU hne := by
    obtain ⟨H, h1, h2⟩ := tor E hU hne
    exact ⟨H, fun x hx => by by_contra h'; exact hx (h1 x h'), h2⟩

omit [FiniteDimensional ℝ E] [Nontrivial E] [NormedSpace ℝ E] [NormedAddCommGroup E] [ChartedSpace E M] [T2Space M] in
theorem Flex.comp_equiv {G G' : Type*} [Group G] [Group G'] {σ : G' →* (M ≃ₜ M)} (H : Flex σ)
    (φ : G ≃* G') : Flex (σ.comp φ.toMonoidHom) where
  inj := H.inj.comp φ.injective
  trans U hU p hp := by
    obtain ⟨V, hV, hpV, h⟩ := H.trans U hU p hp
    refine ⟨V, hV, hpV, fun q hq => ?_⟩
    obtain ⟨g, h1, h2⟩ := h q hq
    refine ⟨φ.symm g, fun x hx => h1 ?_, ?_⟩
    · simpa [spt] using hx
    · simpa using h2
  exp U hU hne := by
    obtain ⟨g, h1, h2⟩ := H.exp U hU hne
    refine ⟨φ.symm g, fun x hx => h1 ?_, fun h => h2 ?_⟩
    · simpa [spt] using hx
    · have := congrArg φ h; rw [map_pow, map_one] at this; simpa using this

include E in
theorem rubin_mfd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Nontrivial F]
    {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace F N]
    (φ : (M ≃ₜ M) ≃* (N ≃ₜ N)) : Nonempty (M ≃ₜ N) := by
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  haveI : ProperSpace F := FiniteDimensional.proper ℝ F
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  haveI : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace F N
  obtain ⟨Ψ, -⟩ := rubin_abstract (flex_id E (M := M)) ((flex_id F (M := N)).comp_equiv φ)
  exact ⟨Ψ⟩
end Mfd
end SB166

open ScottishBook166

theorem solution
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    {N : Type*} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [ConnectedSpace N]
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    (h : Nonempty ((M ≃ₜ M) ≃* (N ≃ₜ N))) :
    Nonempty (M ≃ₜ N) := by
  obtain ⟨φ⟩ := h
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact SB166.rubin_mfd (E := EuclideanSpace ℝ (Fin m)) (F := EuclideanSpace ℝ (Fin n)) φ
