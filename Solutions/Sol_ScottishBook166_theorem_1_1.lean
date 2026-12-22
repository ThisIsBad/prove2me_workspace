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

open Set Topology
set_option linter.all false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SB166
section AC

abbrev Gam : Subgroup (ℝ ≃ₜ ℝ) := SG (Icc (-2 : ℝ) 2)
abbrev rr : Gam →* (ℝ ≃ₜ ℝ) := Gam.subtype

theorem rr_inj : Function.Injective rr := Subtype.val_injective

theorem glueF {B : ℕ → Set ℝ} (hB : ∀ i j, i ≠ j → Disjoint (B i) (B j)) {u : ℕ → ℝ}
    (hu : Summable u) (hu0 : ∀ n, 0 ≤ u n) (hd : ∀ n, ∀ x ∈ B n, ∀ y ∈ B n, |x - y| ≤ u n)
    (k : ℕ → Gam) (hk : ∀ n, spt rr (k n) ⊆ B n) :
    ∃ F : ℝ → ℝ, Continuous F ∧ (∀ n, ∀ x ∈ B n, F x = rr (k n) x) ∧ ∀ x, (∀ n, x ∉ B n) → F x = x := by
  refine ⟨fun x => x + ∑' n, (rr (k n) x - x), ?_, ?_, ?_⟩
  · refine continuous_id.add (continuous_tsum (u := u) (fun n => ?_) hu fun n x => ?_)
    · exact (rr (k n)).continuous.sub continuous_id
    · by_cases hx : rr (k n) x = x
      · rw [hx, sub_self, norm_zero]; exact hu0 n
      · exact hd n _ (hk n (spt_map hx)) _ (hk n hx)
  · intro n x hx
    have : ∑' m, (rr (k m) x - x) = rr (k n) x - x := by
      apply tsum_eq_single n
      intro m hm
      rw [fix_of (hk m) (fun h => disjoint_left.1 (hB m n hm) h hx), sub_self]
    simp only [this]; ring
  · intro x hx
    have : ∑' m, (rr (k m) x - x) = 0 := by
      rw [← tsum_zero (α := ℝ) (β := ℕ)]
      congr 1; ext m; rw [fix_of (hk m) (hx m), sub_self]
    simp only [this]; ring

theorem glue {B : ℕ → Set ℝ} (hB : ∀ i j, i ≠ j → Disjoint (B i) (B j)) {u : ℕ → ℝ}
    (hu : Summable u) (hu0 : ∀ n, 0 ≤ u n) (hd : ∀ n, ∀ x ∈ B n, ∀ y ∈ B n, |x - y| ≤ u n)
    (hB2 : ∀ n, B n ⊆ Icc (-2) 2)
    (k : ℕ → Gam) (hk : ∀ n, spt rr (k n) ⊆ B n) :
    ∃ K : Gam, (∀ n, ∀ x ∈ B n, rr K x = rr (k n) x) ∧ spt rr K ⊆ ⋃ n, B n := by
  obtain ⟨F, hF, hF1, hF2⟩ := glueF hB hu hu0 hd k hk
  obtain ⟨G, hG, hG1, hG2⟩ := glueF hB hu hu0 hd (fun n => (k n)⁻¹) (fun n => by rw [spt_inv]; exact hk n)
  have pres : ∀ (k : Gam) (C : Set ℝ), spt rr k ⊆ C → ∀ x ∈ C, rr k x ∈ C := by
    intro k C hC x hx
    by_cases h : rr k x = x
    · rwa [h]
    · exact hC (spt_map h)
  have h1 : ∀ x, G (F x) = x := by
    intro x
    by_cases hx : ∃ n, x ∈ B n
    · obtain ⟨n, hn⟩ := hx
      rw [hF1 n x hn, hG1 n _ (pres _ _ (hk n) x hn), rinv]
    · push Not at hx; rw [hF2 x hx, hG2 x hx]
  have h2 : ∀ x, F (G x) = x := by
    intro x
    by_cases hx : ∃ n, x ∈ B n
    · obtain ⟨n, hn⟩ := hx
      rw [hG1 n x hn, hF1 n _ (pres _ _ (by rw [spt_inv]; exact hk n) x hn), rinv']
    · push Not at hx; rw [hG2 x hx, hF2 x hx]
  refine ⟨⟨⟨⟨F, G, h1, h2⟩, hF, hG⟩, fun x hx => hF2 x fun n hn => hx (hB2 n hn)⟩, fun n x hx => hF1 n x hx, ?_⟩
  intro x hx
  by_contra h
  simp only [mem_iUnion, not_exists] at h
  exact hx (hF2 x h)

structure Len {Γ : Type*} [Group Γ] (l : Γ → ℝ) : Prop where
  one : l 1 = 0
  inv : ∀ a, l a⁻¹ = l a
  mul : ∀ a b, l (a * b) ≤ l a + l b
  net : ∀ ε > 0, ∃ g : ℕ → Γ, ∀ k, ∃ n, l (k * (g n)⁻¹) < ε

theorem Len.cm {Γ : Type*} [Group Γ] {l : Γ → ℝ} (H : Len l) (a b : Γ) : l (cm a b) ≤ 2 * l a + 2 * l b := by
  have h1 := H.mul (a * b * a⁻¹) b⁻¹
  have h2 := H.mul (a * b) a⁻¹
  have h3 := H.mul a b
  rw [H.inv] at h1 h2
  unfold SB166.cm; linarith

theorem Len.conj {Γ : Type*} [Group Γ] {l : Γ → ℝ} (H : Len l) (c : Γ) :
    Len (fun k => l (c * k * c⁻¹)) where
  one := by simp [H.one]
  inv a := by rw [← H.inv]; congr 1; group
  mul a b := by
    have := H.mul (c * a * c⁻¹) (c * b * c⁻¹)
    convert this using 2; group
  net ε hε := by
    obtain ⟨g, hg⟩ := H.net ε hε
    refine ⟨fun n => c⁻¹ * g n * c, fun k => ?_⟩
    obtain ⟨n, hn⟩ := hg (c * k * c⁻¹)
    refine ⟨n, ?_⟩
    convert hn using 2; group

theorem claim1 {l : Gam → ℝ} (H : Len l) {B : ℕ → Set ℝ} (hB : ∀ i j, i ≠ j → Disjoint (B i) (B j)) {u : ℕ → ℝ}
    (hu : Summable u) (hu0 : ∀ n, 0 ≤ u n) (hd : ∀ n, ∀ x ∈ B n, ∀ y ∈ B n, |x - y| ≤ u n)
    (hB2 : ∀ n, B n ⊆ Icc (-2) 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ i, ∀ k, spt rr k ⊆ B i → ∃ s, spt rr s ⊆ ⋃ n, B n ∧ (∀ x ∈ B i, rr s x = rr k x) ∧ l s < 2 * ε := by
  obtain ⟨g, hg⟩ := H.net ε hε
  by_cases hQ : ∃ i, ∀ k, spt rr k ⊆ B i → ∃ s, spt rr s ⊆ ⋃ n, B n ∧ (∀ x ∈ B i, rr s x = rr k x) ∧
      l (s * (g i)⁻¹) < ε
  · obtain ⟨i, hi⟩ := hQ
    refine ⟨i, fun k hk => ?_⟩
    obtain ⟨s, hs1, hs2, hs3⟩ := hi k hk
    obtain ⟨t, ht1, ht2, ht3⟩ := hi 1 (fun x hx => absurd (rone x) hx)
    refine ⟨s * t⁻¹, ?_, fun x hx => ?_, ?_⟩
    · refine (spt_mul _ _).trans (union_subset hs1 ?_); rw [spt_inv]; exact ht1
    · rw [rmul, fix_inv (by rw [ht2 x hx, rone]), hs2 x hx]
    · have h1 := H.mul (s * (g i)⁻¹) (t * (g i)⁻¹)⁻¹
      rw [H.inv] at h1
      have h2 : s * (g i)⁻¹ * (t * (g i)⁻¹)⁻¹ = s * t⁻¹ := by group
      rw [h2] at h1; linarith
  · push Not at hQ
    choose k hk hk' using hQ
    obtain ⟨K, hK1, hK2⟩ := glue hB hu hu0 hd hB2 k hk
    obtain ⟨n, hn⟩ := hg K
    exact absurd hn (not_lt.2 (hk' n K hK2 (hK1 n)))

theorem cm_cancel {Γ : Type*} [Group Γ] {a b s t : Γ} (h1 : Commute s a) (h2 : Commute s b)
    (h3 : Commute s t) (h4 : Commute t a) (h5 : Commute t b) : cm (a * s) (b * t) = cm a b := by
  unfold cm
  have e1 : (a * s)⁻¹ = a⁻¹ * s⁻¹ := by rw [← h1.eq, mul_inv_rev]
  have e2 : (b * t)⁻¹ = b⁻¹ * t⁻¹ := by rw [← h5.eq, mul_inv_rev]
  rw [e1, e2]
  have i1 : s * t * a⁻¹ = a⁻¹ * (s * t) := ((h1.mul_left h4).inv_right).eq
  have i2 : t * b⁻¹ = b⁻¹ * t := (h5.inv_right).eq
  calc a * s * (b * t) * (a⁻¹ * s⁻¹) * (b⁻¹ * t⁻¹) = a * (s * b) * t * a⁻¹ * s⁻¹ * b⁻¹ * t⁻¹ := by group
    _ = a * b * (s * t * a⁻¹) * s⁻¹ * b⁻¹ * t⁻¹ := by rw [h2.eq]; group
    _ = a * b * a⁻¹ * (s * t) * s⁻¹ * b⁻¹ * t⁻¹ := by rw [i1]; group
    _ = a * b * a⁻¹ * (t * b⁻¹) * t⁻¹ := by rw [h3.eq]; group
    _ = _ := by rw [i2]; group

theorem claim2 {l : Gam → ℝ} (H : Len l) {B : ℕ → Set ℝ} (hB : ∀ i j, i ≠ j → Disjoint (B i) (B j)) {u : ℕ → ℝ}
    (hu : Summable u) (hu0 : ∀ n, 0 ≤ u n) (hd : ∀ n, ∀ x ∈ B n, ∀ y ∈ B n, |x - y| ≤ u n)
    (hB2 : ∀ n, B n ⊆ Icc (-2) 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ i, ∀ a b, spt rr a ⊆ B i → spt rr b ⊆ B i → l (cm a b) ≤ 8 * ε := by
  have inj1 : ∀ a, Function.Injective (fun j => Nat.pair a j) := fun a j j' h =>
    (Nat.pair_eq_pair.1 h).2
  have row := fun a : ℕ => claim1 H (B := fun j => B (Nat.pair a j)) (u := fun j => u (Nat.pair a j))
    (fun i j hij => hB _ _ fun h => hij (inj1 a h)) (hu.comp_injective (inj1 a)) (fun _ => hu0 _)
    (fun _ => hd _) (fun _ => hB2 _) hε
  choose j hj using row
  have inj2 : Function.Injective (fun a => Nat.pair a (j a)) := fun a a' h => (Nat.pair_eq_pair.1 h).1
  obtain ⟨a0, ha0⟩ := claim1 H (B := fun a => B (Nat.pair a (j a))) (u := fun a => u (Nat.pair a (j a)))
    (fun i j hij => hB _ _ fun h => hij (inj2 h)) (hu.comp_injective inj2) (fun _ => hu0 _)
    (fun _ => hd _) (fun _ => hB2 _) hε
  refine ⟨Nat.pair a0 (j a0), fun a b ha hb => ?_⟩
  obtain ⟨s, hs1, hs2, hs3⟩ := hj a0 a ha
  obtain ⟨t, ht1, ht2, ht3⟩ := ha0 b hb
  have hs0 : ∀ x ∈ spt rr (a⁻¹ * s), x ∉ B (Nat.pair a0 (j a0)) ∧ ∃ i, x ∈ B (Nat.pair a0 i) := by
    intro x hx
    have h1 : x ∉ B (Nat.pair a0 (j a0)) := by
      intro h; apply hx; rw [rmul, hs2 x h, rinv]
    refine ⟨h1, ?_⟩
    by_contra h
    apply hx
    have : rr s x = x := fix_of hs1 (by simpa using h)
    rw [rmul, this, fix_inv (fix_of ha h1)]
  have ht0 : ∀ x ∈ spt rr (b⁻¹ * t), x ∉ B (Nat.pair a0 (j a0)) ∧ ∃ a, x ∈ B (Nat.pair a (j a)) := by
    intro x hx
    have h1 : x ∉ B (Nat.pair a0 (j a0)) := by
      intro h; apply hx; rw [rmul, ht2 x h, rinv]
    refine ⟨h1, ?_⟩
    by_contra h
    apply hx
    have : rr t x = x := fix_of ht1 (by simpa using h)
    rw [rmul, this, fix_inv (fix_of hb h1)]
  have key : cm s t = cm a b := by
    have e1 : s = a * (a⁻¹ * s) := by group
    have e2 : t = b * (b⁻¹ * t) := by group
    rw [e1, e2]
    apply cm_cancel
    · exact comm_of_disj rr_inj (disjoint_left.2 fun x hx hx' => (hs0 x hx).1 (ha hx'))
    · exact comm_of_disj rr_inj (disjoint_left.2 fun x hx hx' => (hs0 x hx).1 (hb hx'))
    · refine comm_of_disj rr_inj (disjoint_left.2 fun x hx hx' => ?_)
      obtain ⟨h1, i, hi⟩ := hs0 x hx
      obtain ⟨-, a', ha'⟩ := ht0 x hx'
      by_cases h : Nat.pair a0 i = Nat.pair a' (j a')
      · have h' := (Nat.pair_eq_pair.1 h).1
        subst h'; exact h1 ha'
      · exact disjoint_left.1 (hB _ _ h) hi ha'
    · exact comm_of_disj rr_inj (disjoint_left.2 fun x hx hx' => (ht0 x hx).1 (ha hx'))
    · exact comm_of_disj rr_inj (disjoint_left.2 fun x hx hx' => (ht0 x hx).1 (hb hx'))
  rw [← key]
  have := H.cm s t
  linarith

theorem swindle {p δ : ℝ} (hδ : 0 < δ) (h1 : -2 ≤ p - δ) (h2 : p + δ ≤ 2) {k : Gam}
    (hk : spt rr k ⊆ Ioo (p - δ / 8) (p + δ / 8)) :
    ∃ a b : Gam, spt rr a ⊆ Ioo (p - δ) (p + δ) ∧ spt rr b ⊆ Ioo (p - δ) (p + δ) ∧ k = cm a b := by
  obtain ⟨c, hc⟩ := bump (E := ℝ) (p - δ / 4) (3 * δ / 4) (v := 1 / 2) (by norm_num [abs_of_pos])
  have hcs : ∀ x, c x ≠ x → x ∈ Ioo (p - δ) (p + δ) := by
    intro x hx
    by_contra h
    apply hx
    rw [hc, max_eq_left, zero_smul, add_zero]
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at h
    rw [Real.norm_eq_abs]
    rcases h with h | h
    · have := neg_abs_le (x - (p - δ / 4)); linarith
    · have := le_abs_self (x - (p - δ / 4)); linarith
  have hcz : ∀ w, 0 ≤ w → w ≤ 3 * δ / 4 → c (p + δ / 2 - w) = p + δ / 2 - w / 2 := by
    intro w h0 h3
    rw [hc, Real.norm_eq_abs, abs_of_nonneg (by linarith), max_eq_right (by linarith), smul_eq_mul]
    ring
  have hcm : c ∈ Gam := by
    intro x hx
    by_contra h
    have := hcs x h
    exact hx ⟨by linarith [this.1], by linarith [this.2]⟩
  obtain ⟨C, rfl⟩ : ∃ C : Gam, rr C = c := ⟨⟨c, hcm⟩, rfl⟩
  clear hc hcm
  set B : ℕ → Set ℝ := fun n => Ioo (p + δ / 2 - (5 * δ / 8) / 2 ^ n) (p + δ / 2 - (3 * δ / 8) / 2 ^ n) with hBdef
  have hB0 : Ioo (p - δ / 8) (p + δ / 8) = B 0 := by
    simp only [hBdef]; congr 1 <;> ring
  have pw : ∀ n : ℕ, (0 : ℝ) < 1 / 2 ^ n ∧ (1 : ℝ) / 2 ^ n ≤ 1 := fun n =>
    ⟨by positivity, by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)⟩
  have hBs : ∀ n, B n ⊆ Ioo (p - δ) (p + δ) := by
    intro n x hx
    obtain ⟨a1, a2⟩ := hx
    obtain ⟨b1, b2⟩ := pw n
    have e1 : 5 * δ / 8 / 2 ^ n = 5 * δ / 8 * (1 / 2 ^ n) := by ring
    have e2 : 3 * δ / 8 / 2 ^ n = 3 * δ / 8 * (1 / 2 ^ n) := by ring
    rw [e1] at a1; rw [e2] at a2
    constructor <;> nlinarith
  have hstep : ∀ n x, x ∈ B n → rr C x ∈ B (n + 1) := by
    intro n x hx
    have hx' := hBs n hx
    obtain ⟨a1, a2⟩ := hx
    obtain ⟨b1, b2⟩ := pw n
    have e1 : 5 * δ / 8 / 2 ^ n = 5 * δ / 8 * (1 / 2 ^ n) := by ring
    have e2 : 3 * δ / 8 / 2 ^ n = 3 * δ / 8 * (1 / 2 ^ n) := by ring
    have h := hcz (p + δ / 2 - x) (by rw [e2] at a2; nlinarith) (by rw [e1] at a1; nlinarith)
    have h' : p + δ / 2 - (p + δ / 2 - x) = x := by ring
    rw [h'] at h
    rw [h]
    have e3 : (5 * δ / 8 / 2 ^ (n + 1) : ℝ) = 5 * δ / 8 / 2 ^ n / 2 := by rw [pow_succ]; field_simp
    have e4 : (3 * δ / 8 / 2 ^ (n + 1) : ℝ) = 3 * δ / 8 / 2 ^ n / 2 := by rw [pow_succ]; field_simp
    constructor
    · rw [e3]; linarith
    · rw [e4]; linarith
  have hstep' : ∀ n x, x ∈ B (n + 1) → rr C⁻¹ x ∈ B n := by
    intro n x hx
    have hx' := hBs _ hx
    obtain ⟨a1, a2⟩ := hx
    have e3 : (5 * δ / 8 / 2 ^ (n + 1) : ℝ) = 5 * δ / 8 / 2 ^ n / 2 := by rw [pow_succ]; field_simp
    have e4 : (3 * δ / 8 / 2 ^ (n + 1) : ℝ) = 3 * δ / 8 / 2 ^ n / 2 := by rw [pow_succ]; field_simp
    rw [e3] at a1; rw [e4] at a2
    obtain ⟨b1, b2⟩ := pw n
    have e1 : 5 * δ / 8 / 2 ^ n = 5 * δ / 8 * (1 / 2 ^ n) := by ring
    have e2 : 3 * δ / 8 / 2 ^ n = 3 * δ / 8 * (1 / 2 ^ n) := by ring
    have h := hcz (2 * (p + δ / 2 - x)) (by rw [e2] at a2; nlinarith) (by rw [e1] at a1; nlinarith)
    have h' : p + δ / 2 - 2 * (p + δ / 2 - x) / 2 = x := by ring
    rw [h'] at h
    have : rr C⁻¹ x = p + δ / 2 - 2 * (p + δ / 2 - x) := by rw [← h, rinv]; rw [h]
    rw [this]
    constructor <;> linarith
  have hdis : ∀ i j, i ≠ j → Disjoint (B i) (B j) := by
    have : ∀ i j, i < j → Disjoint (B i) (B j) := by
      intro i j hij
      rw [disjoint_left]
      rintro x ⟨-, a2⟩ ⟨b1, -⟩
      have : (5 * δ / 8 / 2 ^ j : ℝ) ≤ 3 * δ / 8 / 2 ^ i := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
        obtain ⟨b1, b2⟩ := pw d
        have hpi : (0 : ℝ) < 1 / 2 ^ i := (pw i).1
        have e : (5 * δ / 8 / 2 ^ (i + d + 1) : ℝ) = (1 / 2 ^ i) * (5 * δ / 16 * (1 / 2 ^ d)) := by
          rw [pow_succ, pow_add]; field_simp; ring
        have e' : (3 * δ / 8 / 2 ^ i : ℝ) = (1 / 2 ^ i) * (3 * δ / 8) := by ring
        rw [e, e']
        apply mul_le_mul_of_nonneg_left _ hpi.le
        nlinarith
      linarith
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact this i j h
    · exact (this j i h).symm
  have hkn : ∀ n : ℕ, spt rr (C ^ n * k * (C ^ n)⁻¹) ⊆ B n := by
    intro n
    rw [spt_conj]
    rintro _ ⟨x, hx, rfl⟩
    have h0 : x ∈ B 0 := hB0 ▸ hk hx
    clear hx
    induction n with
    | zero => simpa [rone] using h0
    | succ n ih => rw [pow_succ', rmul]; exact hstep n _ ih
  obtain ⟨s, hs1, hs2⟩ := glue hdis (u := fun n => (δ / 4) * (1 / 2) ^ n)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _) (fun n => by positivity)
    (by
      rintro n x ⟨a1, a2⟩ y ⟨b1, b2⟩
      have e : (δ / 4 * (1 / 2) ^ n : ℝ) = 5 * δ / 8 / 2 ^ n - 3 * δ / 8 / 2 ^ n := by
        rw [one_div, inv_pow]; field_simp; ring
      rw [e, abs_le]; constructor <;> linarith)
    (fun n => (hBs n).trans fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    (fun n => C ^ n * k * (C ^ n)⁻¹) hkn
  refine ⟨s, C, hs2.trans (iUnion_subset hBs), fun x hx => hcs x hx, ?_⟩
  have hk0 : ∀ x, x ∉ B 0 → rr k x = x := fun x hx => fix_of (hk.trans hB0.subset) hx
  have key : k * (C * s * C⁻¹) = s := by
    apply rr_inj
    ext x
    rw [rmul, rmul, rmul]
    by_cases hx : ∃ n, x ∈ B n
    · obtain ⟨n, hn⟩ := hx
      cases n with
      | zero =>
        have : rr s (rr C⁻¹ x) = rr C⁻¹ x := by
          apply fix_of hs2
          intro h
          obtain ⟨m, hm⟩ := mem_iUnion.1 h
          have := hstep m _ hm
          rw [rinv'] at this
          exact disjoint_left.1 (hdis 0 (m + 1) (by omega)) hn this
        rw [this, rinv', hs1 0 x hn]
        simp
      | succ n =>
        have h1 := hstep' n x hn
        rw [hs1 n _ h1, hs1 (n + 1) x hn]
        have e : rr C (rr (C ^ n * k * (C ^ n)⁻¹) (rr C⁻¹ x)) = rr (C ^ (n + 1) * k * (C ^ (n + 1))⁻¹) x := by
          rw [← rmul, ← rmul]; congr 2; rw [pow_succ']; group
        rw [e]
        apply hk0
        have hm : rr (C ^ (n + 1) * k * (C ^ (n + 1))⁻¹) x ∈ B (n + 1) := by
          by_cases h : rr (C ^ (n + 1) * k * (C ^ (n + 1))⁻¹) x = x
          · rwa [h]
          · exact hkn _ (spt_map h)
        exact fun h => disjoint_left.1 (hdis 0 (n + 1) (by omega)) h hm
    · push Not at hx
      have : rr s (rr C⁻¹ x) = rr C⁻¹ x := by
        apply fix_of hs2
        intro h
        obtain ⟨m, hm⟩ := mem_iUnion.1 h
        have := hstep m _ hm
        rw [rinv'] at this
        exact hx _ this
      rw [this, rinv', hk0 x (hx 0), fix_of hs2 (by simpa using hx)]
  have : k = s * (C * s * C⁻¹)⁻¹ := by rw [eq_mul_inv_iff_mul_eq]; exact key
  rw [this]; unfold cm; group

theorem disj_balls {S : Set ℝ} (hS : S.Infinite) (hS2 : S ⊆ Ioo (-2) 2) :
    ∃ (s : ℕ → ℝ) (r : ℕ → ℝ), (∀ n, s n ∈ S) ∧ (∀ n, 0 < r n) ∧ (∀ n, r n ≤ (1 / 2) ^ n) ∧
      (∀ n, -2 ≤ s n - r n ∧ s n + r n ≤ 2) ∧
      ∀ i j, i ≠ j → Disjoint (Ioo (s i - r i) (s i + r i)) (Ioo (s j - r j) (s j + r j)) := by
  haveI := hS.to_subtype
  obtain ⟨U, hU1, hU2, hU3⟩ := exists_seq_infinite_isOpen_pairwise_disjoint S
  choose s hs using fun n => (hU1 n).nonempty
  choose e he he' using fun n => Metric.isOpen_iff.1 (hU2 n) (s n) (hs n)
  refine ⟨fun n => s n, fun n => min (e n / 2) (min ((1 / 2) ^ n) (min ((s n : ℝ) + 2) (2 - s n))),
    fun n => (s n).2, fun n => ?_, fun n => (min_le_right _ _).trans (min_le_left _ _), fun n => ?_, ?_⟩
  · have h := hS2 (s n).2
    have := he n
    refine lt_min (by linarith) (lt_min (by positivity) (lt_min (by linarith [h.1]) (by linarith [h.2])))
  · have h1 := ((min_le_right (e n / 2) (min ((1 / 2) ^ n) (min ((s n : ℝ) + 2) (2 - s n)))).trans
      (min_le_right _ _)).trans (min_le_left _ _)
    have h2 := ((min_le_right (e n / 2) (min ((1 / 2) ^ n) (min ((s n : ℝ) + 2) (2 - s n)))).trans
      (min_le_right _ _)).trans (min_le_right _ _)
    constructor <;> linarith
  · intro i j hij
    rw [disjoint_left]
    rintro x ⟨a1, a2⟩ ⟨b1, b2⟩
    have hi := min_le_left (e i / 2) (min ((1 / 2) ^ i) (min ((s i : ℝ) + 2) (2 - s i)))
    have hj := min_le_left (e j / 2) (min ((1 / 2) ^ j) (min ((s j : ℝ) + 2) (2 - s j)))
    have d1 : |(s i : ℝ) - s j| < e i / 2 + e j / 2 := by
      rw [abs_lt]; constructor <;> linarith
    rcases le_total (e i) (e j) with h | h
    · have : s i ∈ U j := he' j (by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]; linarith)
      exact disjoint_left.1 (hU3 hij) (hs i) this
    · have : s j ∈ U i := he' i (by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_sub_comm]; linarith)
      exact disjoint_left.1 (hU3 hij) this (hs j)

theorem small {l : Gam → ℝ} (H : Len l) {p : ℝ} (hp : p ∈ Ioo (-2 : ℝ) 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ k, spt rr k ⊆ Ioo (p - δ) (p + δ) → l k ≤ ε := by
  by_contra hbad
  push Not at hbad
  have h1 : ∀ s ∈ Ioo (-2 : ℝ) 2, ∃ γ : Gam, rr γ p = s := by
    intro s hs
    obtain ⟨G, ⟨K, -, hK, hf⟩, hG⟩ := conn_trans ℝ (M := ℝ) isOpen_Ioo (isPreconnected_Ioo (a := (-2:ℝ)) (b := 2)) hp hs
    exact ⟨⟨G, fun x hx => hf x fun h => hx (Ioo_subset_Icc_self (hK h))⟩, hG⟩
  choose! γ hγ using h1
  obtain ⟨g, hg⟩ := H.net (ε / 4) (by linarith)
  choose n hn using fun s : ℝ => hg (γ s)⁻¹
  have : ∃ m, {s ∈ Ioo (-2 : ℝ) 2 | n s = m}.Infinite := by
    by_contra h
    push Not at h
    have h2 : (Ioo (-2 : ℝ) 2).Countable := by
      have : Ioo (-2 : ℝ) 2 ⊆ ⋃ m, {s ∈ Ioo (-2 : ℝ) 2 | n s = m} := fun s hs => mem_iUnion.2 ⟨n s, hs, rfl⟩
      exact (countable_iUnion fun m => (h m).countable).mono this
    have h3 := h2.measure_zero MeasureTheory.volume
    rw [Real.volume_Ioo] at h3
    norm_num at h3
  obtain ⟨m, hm⟩ := this
  obtain ⟨s, r, hs, hr, hr1, hr2, hdis⟩ := disj_balls hm (fun x hx => hx.1)
  have H' := H.conj (g m)
  obtain ⟨i, hi⟩ := claim2 H' (B := fun n => Ioo (s n - r n) (s n + r n)) hdis
    (u := fun n => 2 * (1 / 2) ^ n)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _) (fun n => by positivity)
    (by
      rintro n x ⟨a1, a2⟩ y ⟨b1, b2⟩
      have := hr1 n
      rw [abs_le]; constructor <;> linarith)
    (fun n x hx => ⟨by linarith [hx.1, (hr2 n).1], by linarith [hx.2, (hr2 n).2]⟩)
    (ε := ε / 16) (by linarith)
  obtain ⟨hsi, hsm⟩ := hs i
  have hri := hr i
  -- transport a bad element
  have hc : ContinuousAt (rr (γ (s i))) p := (rr (γ (s i))).continuous.continuousAt
  rw [Metric.continuousAt_iff] at hc
  obtain ⟨δ, hδ, hδ'⟩ := hc (r i / 8) (by linarith)
  obtain ⟨k, hk, hkl⟩ := hbad δ hδ
  have hk' : spt rr (γ (s i) * k * (γ (s i))⁻¹) ⊆ Ioo (s i - r i / 8) (s i + r i / 8) := by
    rw [spt_conj]
    rintro _ ⟨x, hx, rfl⟩
    have hx' := hk hx
    have := @hδ' x (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx'.1, hx'.2])
    rw [hγ _ hsi, Real.dist_eq, abs_lt] at this
    constructor <;> linarith [this.1, this.2]
  obtain ⟨a, b, ha, hb, hab⟩ := swindle hri (hr2 i).1 (hr2 i).2 hk'
  have h1 := hi a b ha hb
  rw [← hab] at h1
  have h2 := hn (s i)
  rw [hsm] at h2
  have e : k = ((γ (s i))⁻¹ * (g m)⁻¹) * (g m * (γ (s i) * k * (γ (s i))⁻¹) * (g m)⁻¹) *
      ((γ (s i))⁻¹ * (g m)⁻¹)⁻¹ := by group
  have h3 := H.mul (((γ (s i))⁻¹ * (g m)⁻¹) * (g m * (γ (s i) * k * (γ (s i))⁻¹) * (g m)⁻¹)) ((γ (s i))⁻¹ * (g m)⁻¹)⁻¹
  have h4 := H.mul ((γ (s i))⁻¹ * (g m)⁻¹) (g m * (γ (s i) * k * (γ (s i))⁻¹) * (g m)⁻¹)
  rw [← e, H.inv] at h3
  linarith

end AC
end SB166

open Set Topology
set_option linter.all false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SB166
section Path

noncomputable def hat (x : ℝ) : ℝ := max 0 (1 - |x|)
noncomputable def aa : Fin 8 → ℝ := ![-1, -1, 0, 0, 0, 0, 1, 1]

theorem aa_abs (i : Fin 8) : |aa i| ≤ 1 := by
  fin_cases i <;> simp [aa]

theorem hatA {y : ℝ} (h : 0 ≤ y) (h' : y ≤ 1) : hat y = 1 - y := by
  rw [hat, abs_of_nonneg h, max_eq_right (by linarith)]
theorem hatB {y : ℝ} (h : -1 ≤ y) (h' : y ≤ 0) : hat y = 1 + y := by
  rw [hat, abs_of_nonpos h', max_eq_right (by linarith)]; ring
theorem hatC {y : ℝ} (h : 1 ≤ y) : hat y = 0 := by
  rw [hat, abs_of_nonneg (by linarith), max_eq_left (by linarith)]
theorem hatD {y : ℝ} (h : y ≤ -1) : hat y = 0 := by
  rw [hat, abs_of_nonpos (by linarith), max_eq_left (by linarith)]

theorem hat_ref' (x : ℝ) : hat (2 * x + 1) / 2 + hat (2 * x) + hat (2 * x - 1) / 2 = hat x := by
  rcases le_total x (-1) with h1 | h1
  · rw [hatD (y := x) h1, hatD (y := 2 * x + 1) (by linarith), hatD (y := 2 * x) (by linarith),
      hatD (y := 2 * x - 1) (by linarith)]; ring
  rcases le_total x (-1/2) with h2 | h2
  · rw [hatB (y := x) h1 (by linarith), hatB (y := 2 * x + 1) (by linarith) (by linarith),
      hatD (y := 2 * x) (by linarith), hatD (y := 2 * x - 1) (by linarith)]; ring
  rcases le_total x 0 with h3 | h3
  · rw [hatB (y := x) h1 (by linarith), hatA (y := 2 * x + 1) (by linarith) (by linarith),
      hatB (y := 2 * x) (by linarith) (by linarith), hatD (y := 2 * x - 1) (by linarith)]; ring
  rcases le_total x (1/2) with h4 | h4
  · rw [hatA (y := x) h3 (by linarith), hatC (y := 2 * x + 1) (by linarith),
      hatA (y := 2 * x) (by linarith) (by linarith), hatB (y := 2 * x - 1) (by linarith) (by linarith)]; ring
  rcases le_total x 1 with h5 | h5
  · rw [hatA (y := x) h3 (by linarith), hatC (y := 2 * x + 1) (by linarith),
      hatC (y := 2 * x) (by linarith), hatA (y := 2 * x - 1) (by linarith) (by linarith)]; ring
  · rw [hatC (y := x) h5, hatC (y := 2 * x + 1) (by linarith), hatC (y := 2 * x) (by linarith),
      hatC (y := 2 * x - 1) (by linarith)]; ring

theorem hat_ref (x : ℝ) : ∑ i : Fin 8, (1 / 4) * hat (2 * x - aa i) = hat x := by
  rw [← hat_ref' x]
  simp only [Fin.sum_univ_eight]
  have e : ∀ i : Fin 8, aa i = (![-1, -1, 0, 0, 0, 0, 1, 1] : Fin 8 → ℝ) i := fun _ => rfl
  have a0 : aa 0 = -1 := rfl
  have a1 : aa 1 = -1 := rfl
  have a2 : aa 2 = 0 := rfl
  have a3 : aa 3 = 0 := rfl
  have a4 : aa 4 = 0 := rfl
  have a5 : aa 5 = 0 := rfl
  have a6 : aa 6 = 1 := rfl
  have a7 : aa 7 = 1 := rfl
  rw [a0, a1, a2, a3, a4, a5, a6, a7, sub_zero, sub_neg_eq_add]; ring

theorem hat_zero {x : ℝ} (h : 1 ≤ |x|) : hat x = 0 := max_eq_left (by linarith)
theorem hat_nonneg (x : ℝ) : 0 ≤ hat x := le_max_left _ _
theorem hat_le (x : ℝ) : hat x ≤ 1 := max_le (by norm_num) (by linarith [abs_nonneg x])
theorem hat_lip (x y : ℝ) : |hat x - hat y| ≤ |x - y| := by
  unfold hat
  have h1 := abs_max_sub_max_le_abs (1 - |x|) (1 - |y|) 0
  rw [max_comm 0, max_comm 0]
  refine h1.trans ?_
  have : 1 - |x| - (1 - |y|) = |y| - |x| := by ring
  rw [this, abs_sub_comm x y]
  exact abs_abs_sub_abs_le_abs_sub y x

noncomputable def lam : ℕ → ℝ → ℝ → ℝ
  | 0, t, x => max 0 (min 1 t) * hat x
  | n + 1, t, x => ∑ i : Fin 8, (1 / 4) * lam n (8 * t - (i : ℕ)) (2 * x - aa i)

theorem lam_le (n : ℕ) : ∀ t ≤ 0, ∀ x, lam n t x = 0 := by
  induction n with
  | zero => intro t ht x; simp [lam, min_eq_right (ht.trans zero_le_one), max_eq_left ht]
  | succ n ih =>
    intro t ht x
    simp only [lam]
    apply Finset.sum_eq_zero
    intro i _
    rw [ih _ (by have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
                 linarith), mul_zero]

theorem fin8 (i : Fin 8) : ((i : ℕ) : ℝ) ≤ 7 := by
  have := i.isLt
  exact_mod_cast (show (i : ℕ) ≤ 7 by omega)

theorem lam_ge (n : ℕ) : ∀ t ≥ 1, ∀ x, lam n t x = hat x := by
  induction n with
  | zero => intro t ht x; simp [lam, min_eq_left ht]
  | succ n ih =>
    intro t ht x
    simp only [lam]
    rw [← hat_ref]
    apply Finset.sum_congr rfl
    intro i _
    rw [ih _ (by linarith [fin8 i])]

theorem lam_out (n : ℕ) : ∀ t x, 1 ≤ |x| → lam n t x = 0 := by
  induction n with
  | zero => intro t x hx; simp [lam, hat_zero hx]
  | succ n ih =>
    intro t x hx
    simp only [lam]
    apply Finset.sum_eq_zero
    intro i _
    rw [ih _ _ (by
      have h1 := abs_sub_abs_le_abs_sub (2 * x) (aa i)
      have h2 := aa_abs i
      rw [abs_mul, abs_two] at h1
      linarith), mul_zero]

theorem one_mid (t : ℝ) : ∃ i0 : Fin 8, ∀ i, i ≠ i0 → 8 * t - (i : ℕ) ≤ 0 ∨ 1 ≤ 8 * t - (i : ℕ) := by
  by_cases h : ∃ i0 : Fin 8, 0 < 8 * t - (i0 : ℕ) ∧ 8 * t - (i0 : ℕ) < 1
  · obtain ⟨i0, h1, h2⟩ := h
    refine ⟨i0, fun i hi => ?_⟩
    have : (i : ℕ) ≠ i0 := fun h => hi (Fin.ext h)
    rcases lt_or_gt_of_ne this with h | h
    · right
      have : ((i : ℕ) : ℝ) + 1 ≤ (i0 : ℕ) := by exact_mod_cast h
      linarith
    · left
      have : ((i0 : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast h
      linarith
  · push Not at h
    refine ⟨0, fun i _ => ?_⟩
    by_cases h' : 0 < 8 * t - (i : ℕ)
    · exact Or.inr (h i h')
    · exact Or.inl (not_lt.1 h')

theorem lam_lip (n : ℕ) : ∀ t x y, |lam n t x - lam n t y| ≤ 8 * |x - y| := by
  induction n with
  | zero =>
    intro t x y
    simp only [lam]
    rw [← mul_sub, abs_mul]
    have h1 := hat_lip x y
    have h2 : |max 0 (min 1 t)| ≤ 1 := by
      rw [abs_of_nonneg (le_max_left _ _)]; exact max_le (by norm_num) (min_le_left _ _)
    have h3 := abs_nonneg (hat x - hat y)
    nlinarith [abs_nonneg (x - y)]
  | succ n ih =>
    intro t x y
    obtain ⟨i0, hi0⟩ := one_mid t
    simp only [lam]
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ i ∈ (Finset.univ : Finset (Fin 8)), |1 / 4 * lam n (8 * t - (i : ℕ)) (2 * x - aa i) -
        1 / 4 * lam n (8 * t - (i : ℕ)) (2 * y - aa i)| ≤ (1 / 2 + if i = i0 then 4 else 0) * |x - y| := by
      intro i _
      have e : |2 * x - aa i - (2 * y - aa i)| = 2 * |x - y| := by
        rw [sub_sub_sub_cancel_right, ← mul_sub, abs_mul, abs_two]
      rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      by_cases hi : i = i0
      · rw [if_pos hi]
        have := ih (8 * t - (i : ℕ)) (2 * x - aa i) (2 * y - aa i)
        rw [e] at this
        nlinarith [abs_nonneg (x - y)]
      · rw [if_neg hi]
        rcases hi0 i hi with h | h
        · rw [lam_le n _ h, lam_le n _ h]; simp
        · rw [lam_ge n _ h, lam_ge n _ h]
          have := hat_lip (2 * x - aa i) (2 * y - aa i)
          rw [e] at this
          linarith
    refine (Finset.sum_le_sum this).trans ?_
    rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i0]
    simp; norm_num

theorem lam_cauchy (n : ℕ) : ∀ t x, |lam (n + 1) t x - lam n t x| ≤ 4 * (1 / 4) ^ n := by
  induction n with
  | zero =>
    intro t x
    have h0 : ∀ t x, |lam 0 t x| ≤ 1 := by
      intro t x
      have h1 : |max 0 (min 1 t)| ≤ 1 := by
        rw [abs_of_nonneg (le_max_left _ _)]; exact max_le (by norm_num) (min_le_left _ _)
      have h2 : |hat x| ≤ 1 := by rw [abs_of_nonneg (hat_nonneg x)]; exact hat_le x
      simp only [lam, abs_mul]
      nlinarith [abs_nonneg (hat x), abs_nonneg (max 0 (min 1 t))]
    have h1 : |lam (0 + 1) t x| ≤ 2 := by
      simp only [lam]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ => (1 / 4 : ℝ)) fun i _ => ?_).trans ?_
      · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
        have := h0 (8 * t - (i : ℕ)) (2 * x - aa i)
        simp only [lam] at this
        linarith
      · simp; norm_num
    have h2 := h0 t x
    refine (abs_sub _ _).trans ?_
    norm_num at h1 h2 ⊢; linarith
  | succ n ih =>
    intro t x
    obtain ⟨i0, hi0⟩ := one_mid t
    rw [lam, lam]
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ i ∈ (Finset.univ : Finset (Fin 8)), |1 / 4 * lam (n + 1) (8 * t - (i : ℕ)) (2 * x - aa i) -
        1 / 4 * lam n (8 * t - (i : ℕ)) (2 * x - aa i)| ≤ if i = i0 then 4 * (1 / 4) ^ (n + 1) else 0 := by
      intro i _
      rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      by_cases hi : i = i0
      · rw [if_pos hi]
        have := ih (8 * t - (i : ℕ)) (2 * x - aa i)
        rw [pow_succ]; linarith
      · rw [if_neg hi]
        rcases hi0 i hi with h | h
        · rw [lam_le _ _ h, lam_le _ _ h]; simp
        · rw [lam_ge _ _ h, lam_ge _ _ h]; simp
    refine (Finset.sum_le_sum this).trans ?_
    rw [Finset.sum_ite_eq' Finset.univ i0]
    simp

theorem Lam_exists : ∃ L : ℝ → ℝ → ℝ, (∀ t ≤ 0, ∀ x, L t x = 0) ∧ (∀ t ≥ 1, ∀ x, L t x = hat x) ∧
    (∀ t x, 1 ≤ |x| → L t x = 0) ∧ (∀ t x y, |L t x - L t y| ≤ 8 * |x - y|) ∧
    ∀ t x, L t x = ∑ i : Fin 8, (1 / 4) * L (8 * t - (i : ℕ)) (2 * x - aa i) := by
  have hc : ∀ t x, ∃ l, Filter.Tendsto (fun n => lam n t x) Filter.atTop (𝓝 l) := by
    intro t x
    apply cauchySeq_tendsto_of_complete
    refine cauchySeq_of_le_geometric (1 / 4) 4 (by norm_num) fun n => ?_
    rw [dist_comm, Real.dist_eq]; exact lam_cauchy n t x
  choose L hL using hc
  refine ⟨L, fun t ht x => ?_, fun t ht x => ?_, fun t x hx => ?_, fun t x y => ?_, fun t x => ?_⟩
  · refine tendsto_nhds_unique (hL t x) ?_
    simp only [lam_le _ t ht]; exact tendsto_const_nhds
  · refine tendsto_nhds_unique (hL t x) ?_
    simp only [lam_ge _ t ht]; exact tendsto_const_nhds
  · refine tendsto_nhds_unique (hL t x) ?_
    simp only [lam_out _ t x hx]; exact tendsto_const_nhds
  · exact le_of_tendsto ((hL t x).sub (hL t y)).abs (Filter.Eventually.of_forall fun n => lam_lip n t x y)
  · refine tendsto_nhds_unique ((hL t x).comp (Filter.tendsto_add_atTop_nat 1)) ?_
    exact tendsto_finsetSum _ fun i _ => (hL _ _).const_mul _

theorem one_cell (n : ℕ) (k : ℤ) : ∃ i0 : Fin 8, ∀ i, i ≠ i0 →
    k + 1 ≤ (i : ℕ) * 8 ^ n ∨ ((i : ℕ) + 1) * 8 ^ n ≤ k := by
  have h8 : (0 : ℤ) < 8 ^ n := by positivity
  by_cases h : ∃ i0 : Fin 8, ((i0 : ℕ) : ℤ) * 8 ^ n ≤ k ∧ k < ((i0 : ℕ) + 1) * 8 ^ n
  · obtain ⟨i0, h1, h2⟩ := h
    refine ⟨i0, fun i hi => ?_⟩
    have : (i : ℕ) ≠ i0 := fun h => hi (Fin.ext h)
    rcases lt_or_gt_of_ne this with h | h
    · right
      have : ((i : ℕ) : ℤ) + 1 ≤ (i0 : ℕ) := by exact_mod_cast h
      nlinarith
    · left
      have : ((i0 : ℕ) : ℤ) + 1 ≤ (i : ℕ) := by exact_mod_cast h
      nlinarith
  · push Not at h
    refine ⟨0, fun i _ => ?_⟩
    by_cases h' : ((i : ℕ) : ℤ) * 8 ^ n ≤ k
    · exact Or.inr (h i h')
    · left; push Not at h'; omega

theorem Lam_loc {L : ℝ → ℝ → ℝ} (h0 : ∀ t ≤ 0, ∀ x, L t x = 0) (h1 : ∀ t ≥ 1, ∀ x, L t x = hat x)
    (h2 : ∀ t x, 1 ≤ |x| → L t x = 0)
    (h3 : ∀ t x, L t x = ∑ i : Fin 8, (1 / 4) * L (8 * t - (i : ℕ)) (2 * x - aa i)) (n : ℕ) :
    ∀ k : ℤ, ∃ c : ℝ, ∀ t, (k : ℝ) / 8 ^ n ≤ t → t ≤ (k + 1) / 8 ^ n → ∀ x, (1 / 2 : ℝ) ^ n ≤ |x - c| →
      L t x = L (k / 8 ^ n) x := by
  induction n with
  | zero =>
    intro k
    refine ⟨0, fun t _ _ x hx => ?_⟩
    rw [pow_zero, sub_zero] at hx
    rw [h2 _ _ hx, h2 _ _ hx]
  | succ n ih =>
    intro k
    obtain ⟨i0, hi0⟩ := one_cell n k
    obtain ⟨c', hc'⟩ := ih (k - (i0 : ℕ) * 8 ^ n)
    have p8 : (0 : ℝ) < 8 ^ n := by positivity
    refine ⟨(c' + aa i0) / 2, fun t ht1 ht2 x hx => ?_⟩
    have e1 : ∀ m : ℝ, m / 8 ^ (n + 1) * 8 = m / 8 ^ n := by intro m; rw [pow_succ]; field_simp
    have ht1' : (k : ℝ) / 8 ^ n ≤ 8 * t := by rw [← e1]; linarith
    have ht2' : 8 * t ≤ ((k : ℝ) + 1) / 8 ^ n := by rw [← e1]; linarith
    have e2 : 8 * ((k : ℝ) / 8 ^ (n + 1)) = k / 8 ^ n := by rw [← e1]; ring
    rw [h3 t, h3 (k / 8 ^ (n + 1)), e2]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    by_cases hi : i = i0
    · subst hi
      have e3 : (k : ℝ) / 8 ^ n - (i : ℕ) = ((k - (i : ℕ) * 8 ^ n : ℤ) : ℝ) / 8 ^ n := by
        push_cast; field_simp
      rw [e3]
      apply hc'
      · rw [← e3]; linarith
      · have : (((k - (i : ℕ) * 8 ^ n : ℤ) : ℝ) + 1) / 8 ^ n = (k + 1) / 8 ^ n - (i : ℕ) := by
          push_cast; field_simp; ring
        rw [this]; linarith
      · have : 2 * x - aa i - c' = 2 * (x - (c' + aa i) / 2) := by ring
        rw [this, abs_mul, abs_two]
        rw [pow_succ] at hx; linarith
    · rcases hi0 i hi with h | h
      · have h' : ((k : ℝ) + 1) / 8 ^ n ≤ (i : ℕ) := by
          rw [div_le_iff₀ p8]; exact_mod_cast h
        have h'' : (k : ℝ) / 8 ^ n ≤ ((k : ℝ) + 1) / 8 ^ n := by gcongr; linarith
        rw [h0 _ (by linarith), h0 _ (by linarith)]
      · have h' : ((i : ℕ) : ℝ) + 1 ≤ (k : ℝ) / 8 ^ n := by
          rw [le_div_iff₀ p8]; exact_mod_cast h
        rw [h1 _ (by linarith), h1 _ (by linarith)]

theorem small_unif {l : Gam → ℝ} (H : Len l) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ p ∈ Icc (-(3 / 2) : ℝ) (3 / 2), ∀ k, spt rr k ⊆ Ioo (p - η) (p + η) → l k ≤ ε := by
  have h : ∀ p : ℝ, ∃ δ > 0, p ∈ Icc (-(3 / 2) : ℝ) (3 / 2) → ∀ k, spt rr k ⊆ Ioo (p - δ) (p + δ) → l k ≤ ε := by
    intro p
    by_cases hp : p ∈ Icc (-(3 / 2) : ℝ) (3 / 2)
    · obtain ⟨δ, h1, h2⟩ := small H (p := p) ⟨by linarith [hp.1], by linarith [hp.2]⟩ hε
      exact ⟨δ, h1, fun _ => h2⟩
    · exact ⟨1, one_pos, fun h => absurd h hp⟩
  choose δ hδ hδ' using h
  obtain ⟨η, hη, hη'⟩ := lebesgue_number_lemma_of_metric (s := Icc (-(3 / 2) : ℝ) (3 / 2))
    (c := fun p : Icc (-(3 / 2) : ℝ) (3 / 2) => Ioo (p.1 - δ p) (p.1 + δ p)) isCompact_Icc (fun _ => isOpen_Ioo)
    (fun p hp => mem_iUnion.2 ⟨⟨p, hp⟩, by constructor <;> linarith [hδ p]⟩)
  refine ⟨η, hη, fun p hp k hk => ?_⟩
  obtain ⟨q, hq⟩ := hη' p hp
  rw [Real.ball_eq_Ioo] at hq
  exact hδ' q q.2 k (hk.trans hq)

theorem two_cells {n : ℕ} {s t : ℝ} (h : |t - s| < 1 / 8 ^ n) : ∃ q : ℝ, ∃ k k' : ℤ,
    (t ∈ Icc ((k : ℝ) / 8 ^ n) ((k + 1) / 8 ^ n) ∧ q ∈ Icc ((k : ℝ) / 8 ^ n) ((k + 1) / 8 ^ n)) ∧
    (q ∈ Icc ((k' : ℝ) / 8 ^ n) ((k' + 1) / 8 ^ n) ∧ s ∈ Icc ((k' : ℝ) / 8 ^ n) ((k' + 1) / 8 ^ n)) := by
  have p8 : (0 : ℝ) < 8 ^ n := by positivity
  have cell : ∀ t : ℝ, t ∈ Icc ((⌊t * 8 ^ n⌋ : ℝ) / 8 ^ n) ((⌊t * 8 ^ n⌋ + 1) / 8 ^ n) := by
    intro t
    constructor
    · rw [div_le_iff₀ p8]; exact Int.floor_le _
    · rw [le_div_iff₀ p8]; exact (Int.lt_floor_add_one _).le
  have key : ∀ s t : ℝ, s ≤ t → |t - s| < 1 / 8 ^ n → ∃ q : ℝ, ∃ k k' : ℤ,
    (t ∈ Icc ((k : ℝ) / 8 ^ n) ((k + 1) / 8 ^ n) ∧ q ∈ Icc ((k : ℝ) / 8 ^ n) ((k + 1) / 8 ^ n)) ∧
    (q ∈ Icc ((k' : ℝ) / 8 ^ n) ((k' + 1) / 8 ^ n) ∧ s ∈ Icc ((k' : ℝ) / 8 ^ n) ((k' + 1) / 8 ^ n)) := by
    intro s t hst h
    rw [abs_of_nonneg (by linarith), lt_div_iff₀ p8] at h
    have hm : ⌊s * 8 ^ n⌋ ≤ ⌊t * 8 ^ n⌋ := Int.floor_mono (by nlinarith)
    have hm2 : ⌊t * 8 ^ n⌋ ≤ ⌊s * 8 ^ n⌋ + 1 := by
      have h1 := Int.lt_floor_add_one (s * 8 ^ n)
      have h2 := Int.floor_le (t * 8 ^ n)
      have h3 : (⌊t * 8 ^ n⌋ : ℝ) < ⌊s * 8 ^ n⌋ + 2 := by nlinarith
      have h4 : ⌊t * 8 ^ n⌋ < ⌊s * 8 ^ n⌋ + 2 := by exact_mod_cast h3
      omega
    by_cases he : ⌊t * 8 ^ n⌋ = ⌊s * 8 ^ n⌋
    · exact ⟨s, ⌊s * 8 ^ n⌋, ⌊s * 8 ^ n⌋, ⟨he ▸ cell t, cell s⟩, cell s, cell s⟩
    · have he' : ⌊t * 8 ^ n⌋ = ⌊s * 8 ^ n⌋ + 1 := by omega
      refine ⟨(⌊t * 8 ^ n⌋ : ℝ) / 8 ^ n, ⌊t * 8 ^ n⌋, ⌊s * 8 ^ n⌋, ⟨cell t, ?_⟩, ?_, cell s⟩
      · constructor
        · exact le_rfl
        · gcongr; linarith
      · rw [he']; push_cast
        constructor
        · gcongr; linarith
        · exact le_rfl
  rcases le_total s t with hst | hst
  · exact key s t hst h
  · rw [abs_sub_comm] at h
    obtain ⟨q, k, k', ⟨a1, a2⟩, a3, a4⟩ := key t s hst h
    exact ⟨q, k', k, ⟨a4, a3⟩, a2, a1⟩

theorem path_exists : ∃ T : ℝ → Gam, T 0 = 1 ∧ T 1 ≠ 1 ∧ ∀ l : Gam → ℝ, Len l → ∀ s, ∀ ε > 0,
    ∃ δ > 0, ∀ t, |t - s| < δ → l (T t * (T s)⁻¹) ≤ ε ∧ l ((T t)⁻¹ * T s) ≤ ε := by
  obtain ⟨L, h0, h1, h2, hl, h3⟩ := Lam_exists
  have hT : ∀ t, ∃ T : Gam, ∀ x, rr T x = x + (1 / 16) * L t x := by
    intro t
    obtain ⟨h, hh⟩ := perturb (E := ℝ) (K := 1 / 2) (φ := fun x => (1 / 16) * L t x)
      (by rw [div_lt_one two_pos]; norm_num)
      (LipschitzWith.of_dist_le_mul fun x y => by
        rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]
        have := hl t x y
        push_cast; linarith)
    refine ⟨⟨h, fun x hx => ?_⟩, hh⟩
    have : 1 ≤ |x| := by
      by_contra h'
      push Not at h'
      rw [abs_lt] at h'
      exact hx ⟨by linarith, by linarith⟩
    rw [hh, h2 t x this]; ring
  choose T hT using hT
  refine ⟨T, ?_, ?_, ?_⟩
  · apply rr_inj; ext x; rw [hT, h0 0 le_rfl, rone]; ring
  · intro h
    have := hT 1 0
    rw [h, rone, h1 1 le_rfl] at this
    norm_num [hat] at this
  · intro l H s ε hε
    obtain ⟨η, hη, hsm⟩ := small_unif H (ε := ε / 2) (by linarith)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < η / 4 by linarith) (show (1 / 2 : ℝ) < 1 by norm_num)
    have hLb : ∀ t x, |x| < 1 → |L t x| ≤ 8 := by
      intro t x hx
      have hx' := abs_lt.1 hx
      have h4 := hl t x 1
      rw [h2 t 1 (by simp), sub_zero] at h4
      by_cases h5 : 0 ≤ x
      · have : |x - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
        linarith
      · have h4 := hl t x (-1)
        rw [h2 t (-1) (by simp), sub_zero] at h4
        have : |x - -1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
        linarith
    -- same cell
    have cell : ∀ (k : ℤ) (t s : ℝ), t ∈ Icc ((k : ℝ) / 8 ^ n) ((k + 1) / 8 ^ n) →
        s ∈ Icc ((k : ℝ) / 8 ^ n) ((k + 1) / 8 ^ n) →
        l (T t * (T s)⁻¹) ≤ ε / 2 ∧ l ((T t)⁻¹ * T s) ≤ ε / 2 := by
      intro k t s ht hs
      obtain ⟨c, hc⟩ := Lam_loc h0 h1 h2 h3 n k
      have hD : ∀ x, rr (T t) x ≠ rr (T s) x → |x| < 1 ∧ |x - c| < (1 / 2) ^ n := by
        intro x hx
        rw [hT, hT] at hx
        have hx' : L t x ≠ L s x := fun h => hx (by rw [h])
        constructor
        · by_contra h
          rw [not_lt] at h
          exact hx' (by rw [h2 _ _ h, h2 _ _ h])
        · by_contra h
          rw [not_lt] at h
          exact hx' (by rw [hc t ht.1 ht.2 x h, hc s hs.1 hs.2 x h])
      by_cases hne : ∃ x0, rr (T t) x0 ≠ rr (T s) x0
      · obtain ⟨x0, hx0⟩ := hne
        obtain ⟨g1, g2⟩ := hD x0 hx0
        have g1' := abs_lt.1 g1
        have g2' := abs_lt.1 g2
        constructor
        · refine hsm (rr (T s) x0) ?_ _ ?_
          · have h5 := abs_le.1 (hLb s x0 g1)
            rw [hT]; constructor <;> linarith [h5.1, h5.2]
          · intro y hy
            have hy' : rr (T t) (rr (T s)⁻¹ y) ≠ rr (T s) (rr (T s)⁻¹ y) := by
              rw [rinv', ← rmul]; exact hy
            obtain ⟨f1, f2⟩ := hD _ hy'
            have f2' := abs_lt.1 f2
            have e : y = rr (T s) (rr (T s)⁻¹ y) := (rinv' _ _).symm
            generalize rr (T s)⁻¹ y = z at *
            rw [e, hT, hT]
            have h6 := hl s z x0
            have h7 : |z - x0| ≤ 2 * (1 / 2) ^ n := by rw [abs_le]; constructor <;> linarith
            have h8 := abs_le.1 (h6.trans (mul_le_mul_of_nonneg_left h7 (by norm_num)))
            have h9 := abs_le.1 h7
            constructor <;> linarith [h8.1, h8.2, h9.1, h9.2]
        · refine hsm x0 ?_ _ ?_
          · constructor <;> linarith
          · intro y hy
            have hy' : rr (T t) y ≠ rr (T s) y := by
              intro h; apply hy; rw [rmul, ← h, rinv]
            obtain ⟨f1, f2⟩ := hD _ hy'
            have f2' := abs_lt.1 f2
            constructor <;> linarith
      · push Not at hne
        have : T t = T s := rr_inj (by ext x; exact hne x)
        rw [this]
        simp only [mul_inv_cancel, inv_mul_cancel, H.one]
        constructor <;> linarith
    refine ⟨1 / 8 ^ n, by positivity, fun t ht => ?_⟩
    obtain ⟨q, k, k', ⟨a1, a2⟩, a3, a4⟩ := two_cells ht
    obtain ⟨b1, b2⟩ := cell k t q a1 a2
    obtain ⟨c1, c2⟩ := cell k' q s a3 a4
    constructor
    · have := H.mul (T t * (T q)⁻¹) (T q * (T s)⁻¹)
      have e : T t * (T q)⁻¹ * (T q * (T s)⁻¹) = T t * (T s)⁻¹ := by group
      rw [e] at this; linarith
    · have := H.mul ((T t)⁻¹ * T q) ((T q)⁻¹ * T s)
      have e : (T t)⁻¹ * T q * ((T q)⁻¹ * T s) = (T t)⁻¹ * T s := by group
      rw [e] at this; linarith

end Path
end SB166

open Set Topology
set_option linter.all false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SB166
section Cts
variable {N : Type*} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [LocallyCompactSpace N]

theorem sep_aux {S Z : Type*} [PseudoMetricSpace Z] [SecondCountableTopology Z] (P : S → Prop) (F : S → Z) :
    ∃ D : Set S, D.Countable ∧ (∀ d ∈ D, P d) ∧ ∀ k, P k → ∀ ε > 0, ∃ g ∈ D, dist (F k) (F g) < ε := by
  let A : Set Z := F '' {k | P k}
  obtain ⟨c, hc1, hc2⟩ := TopologicalSpace.exists_countable_dense A
  have : ∀ a : A, ∃ k, P k ∧ F k = a := fun a => a.2
  choose G hG hG' using this
  refine ⟨G '' c, hc1.image _, ?_, fun k hk ε hε => ?_⟩
  · rintro _ ⟨a, -, rfl⟩; exact hG a
  · obtain ⟨b, hb, hbc⟩ := Metric.dense_iff.1 hc2 ⟨F k, k, hk, rfl⟩ ε hε
    refine ⟨G b, ⟨b, hbc, rfl⟩, ?_⟩
    rw [hG', dist_comm]; exact hb

noncomputable def lf {Γ : Type*} [Group Γ] (ψ : Γ →* (N ≃ₜ N)) (f : N → ℝ) (k : Γ) : ℝ :=
  ⨆ x, |f (ψ k x) - f x|

variable {Γ : Type*} [Group Γ] (ψ : Γ →* (N ≃ₜ N)) {f : N → ℝ}

theorem lf_bdd (hf : Continuous f) {K : Set N} (hK : IsCompact K) (h0 : ∀ x ∉ K, f x = 0) (k : Γ) :
    BddAbove (range fun x => |f (ψ k x) - f x|) := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  have hC' : ∀ x, |f x| ≤ max C 0 := by
    intro x
    by_cases hx : x ∈ K
    · exact (hC x hx).trans (le_max_left _ _)
    · rw [h0 x hx]; simp
  refine ⟨max C 0 + max C 0, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact (abs_sub _ _).trans (add_le_add (hC' _) (hC' _))

theorem lf_len (hf : Continuous f) {K : Set N} (hK : IsCompact K) (h0 : ∀ x ∉ K, f x = 0) : Len (lf ψ f) := by
  have hb := lf_bdd ψ hf hK h0
  by_cases hN : Nonempty N
  swap
  · rw [not_nonempty_iff] at hN
    have : ∀ k, lf ψ f k = 0 := fun k => by simp [lf]
    exact ⟨this _, fun a => by rw [this, this], fun a b => by simp [this], fun ε hε => ⟨fun _ => 1, fun k => ⟨0, by rw [this]; exact hε⟩⟩⟩
  have hle : ∀ k x, |f (ψ k x) - f x| ≤ lf ψ f k := fun k x => le_ciSup (hb k) x
  have inv1 : ∀ a, lf ψ f a⁻¹ ≤ lf ψ f a := by
    intro a
    refine ciSup_le fun x => ?_
    have := hle a (ψ a⁻¹ x)
    rw [rinv'] at this
    rwa [abs_sub_comm]
  refine ⟨by simp [lf], fun a => le_antisymm (inv1 a) (by simpa using inv1 a⁻¹), fun a b => ?_, fun ε hε => ?_⟩
  · refine ciSup_le fun x => ?_
    have h1 := hle a (ψ b x)
    have h2 := hle b x
    rw [rmul]
    have := abs_sub_le (f (ψ a (ψ b x))) (f (ψ b x)) (f x)
    linarith
  · let E := CompactExhaustion.choice N
    have h1 : ∀ n, ∃ D : Set Γ, D.Countable ∧ (∀ d ∈ D, ψ d⁻¹ '' K ⊆ E n) ∧ ∀ k, ψ k⁻¹ '' K ⊆ E n → ∃ g ∈ D,
        ∀ x ∈ E n, |f (ψ k x) - f (ψ g x)| < ε / 2 := by
      intro n
      haveI : CompactSpace (E n) := isCompact_iff_compactSpace.1 (E.isCompact n)
      obtain ⟨D, hD1, hD2, hD3⟩ := sep_aux (Z := C(E n, ℝ)) (fun k : Γ => ψ k⁻¹ '' K ⊆ E n)
        (fun k => ⟨fun x => f (ψ k x), hf.comp ((ψ k).continuous.comp continuous_subtype_val)⟩)
      refine ⟨D, hD1, hD2, fun k hk => ?_⟩
      obtain ⟨g, hg, hd⟩ := hD3 k hk (ε / 2) (by linarith)
      refine ⟨g, hg, fun x hx => ?_⟩
      have := (ContinuousMap.dist_lt_iff (by linarith)).1 hd ⟨x, hx⟩
      simpa [Real.dist_eq] using this
    choose D hD1 hD2 hD3 using h1
    obtain ⟨g, hg⟩ := ((countable_iUnion hD1).insert 1).exists_eq_range (insert_nonempty _ _)
    refine ⟨g, fun k => ?_⟩
    obtain ⟨n, hn⟩ : ∃ n, ψ k⁻¹ '' K ⊆ E n := by
      obtain ⟨n, hn⟩ := E.exists_superset_of_isCompact (hK.image (ψ k⁻¹).continuous)
      exact ⟨n, hn⟩
    obtain ⟨d, hd, hd'⟩ := hD3 n k hn
    obtain ⟨m, hm⟩ : d ∈ range g := by rw [← hg]; exact Or.inr (mem_iUnion.2 ⟨n, hd⟩)
    refine ⟨m, ?_⟩
    rw [hm]
    refine lt_of_le_of_lt (ciSup_le (c := ε / 2) fun x => ?_) (by linarith)
    rw [rmul]
    obtain ⟨y, rfl⟩ : ∃ y, x = ψ d y := ⟨ψ d⁻¹ x, (rinv' _ _).symm⟩
    rw [rinv]
    by_cases hy : y ∈ E n
    · exact (hd' y hy).le
    · have z : ∀ k, ψ k⁻¹ '' K ⊆ E n → f (ψ k y) = 0 := fun k hk =>
        h0 _ fun h => hy (hk ⟨_, h, rinv _ _⟩)
      rw [z k hn, z d (hD2 n d hd)]; simp; linarith

theorem lf_near {z : N} {U : Set N} (hU : IsOpen U) (hz : z ∈ U) : ∃ V : Set N, IsOpen V ∧ z ∈ V ∧
    ∃ f : N → ℝ, Len (lf ψ f) ∧ ∀ k, lf ψ f k ≤ 1 / 2 → ∀ w ∈ V, ψ k w ∈ U := by
  obtain ⟨f, hf1, hf0, hfc, -⟩ := exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := z))
    hU.isClosed_compl (disjoint_compl_right_iff_subset.2 (singleton_subset_iff.2 hz))
  have hl := lf_bdd ψ f.continuous hfc.isCompact (fun x hx => image_eq_zero_of_notMem_tsupport hx)
  refine ⟨{w | 3 / 4 < f w}, isOpen_lt continuous_const f.continuous, ?_, f,
    lf_len ψ f.continuous hfc.isCompact (fun x hx => image_eq_zero_of_notMem_tsupport hx), fun k hk w hw => ?_⟩
  · have := hf1 rfl
    simp only [Pi.one_apply] at this
    change 3 / 4 < f z; rw [this]; norm_num
  · by_contra h
    have h1 := (le_ciSup (hl k) w).trans hk
    have h2 := hf0 h
    simp only [Pi.zero_apply] at h2
    simp only [h2] at h1
    change 3 / 4 < f w at hw
    rw [abs_le] at h1; linarith [h1.1]

theorem path_cont : ∃ T : ℝ → Gam, T 0 = 1 ∧ T 1 ≠ 1 ∧
    ∀ {N : Type*} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [LocallyCompactSpace N]
      (ψ : Gam →* (N ≃ₜ N)),
      Continuous (fun p : ℝ × N => ψ (T p.1) p.2) ∧ Continuous (fun p : ℝ × N => ψ (T p.1)⁻¹ p.2) := by
  obtain ⟨T, h0, h1, h⟩ := path_exists
  refine ⟨T, h0, h1, ?_⟩
  intro N _ _ _ _ ψ
  constructor
  · rw [continuous_iff_continuousAt]
    rintro ⟨s, y0⟩
    rw [ContinuousAt, (nhds_basis_opens _).tendsto_right_iff]
    rintro U ⟨hz, hU⟩
    obtain ⟨V, hV, hzV, f, hf, hfk⟩ := lf_near ψ hU hz
    obtain ⟨δ, hδ, hd⟩ := h _ hf s (1 / 2) (by norm_num)
    filter_upwards [prod_mem_nhds (Metric.ball_mem_nhds s hδ)
      ((hV.preimage (ψ (T s)).continuous).mem_nhds hzV)] with ⟨t, y⟩ ⟨ht, hy⟩
    have := hfk _ (hd t (by rwa [Metric.mem_ball, Real.dist_eq] at ht)).1 _ hy
    rwa [rmul, rinv] at this
  · rw [continuous_iff_continuousAt]
    rintro ⟨s, y0⟩
    rw [ContinuousAt, (nhds_basis_opens _).tendsto_right_iff]
    rintro U ⟨hz, hU⟩
    obtain ⟨V, hV, hzV, f, hf, hfk⟩ := lf_near ψ hU hz
    obtain ⟨δ, hδ, hd⟩ := h _ hf s (1 / 2) (by norm_num)
    filter_upwards [prod_mem_nhds (Metric.ball_mem_nhds s hδ)
      ((hV.preimage (ψ (T s)⁻¹).continuous).mem_nhds hzV)] with ⟨t, y⟩ ⟨ht, hy⟩
    have := hfk _ (hd t (by rwa [Metric.mem_ball, Real.dist_eq] at ht)).2 _ hy
    rwa [rmul, rinv'] at this

/-- level-dependent truncation -/
theorem trunc {T : ℝ → Gam} {ψ : Gam →* (N ≃ₜ N)}
    (h1 : Continuous (fun p : ℝ × N => ψ (T p.1) p.2)) (h2 : Continuous (fun p : ℝ × N => ψ (T p.1)⁻¹ p.2))
    (g : C(N, ℝ)) (hg : ∀ k x, g (ψ k x) = g x) (θ : C(ℝ, ℝ)) :
    ∃ H : N ≃ₜ N, ∀ x, H x = ψ (T (θ (g x))) x := by
  refine ⟨⟨⟨fun x => ψ (T (θ (g x))) x, fun x => ψ (T (θ (g x)))⁻¹ x, fun x => ?_, fun x => ?_⟩, ?_, ?_⟩, fun x => rfl⟩
  · simp only [hg, rinv]
  · simp only [hg, rinv']
  · exact h1.comp ((θ.continuous.comp g.continuous).prodMk continuous_id)
  · exact h2.comp ((θ.continuous.comp g.continuous).prodMk continuous_id)

end Cts
end SB166

open Set Topology
set_option linter.all false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SB166
section Rad
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]

noncomputable def rf (a : Gam) (x : E) : E := ((rr a (‖x‖ - 3) + 3) / ‖x‖) • x

theorem gam_le (a : Gam) {u : ℝ} (hu : u ≤ -2) : rr a u = u := by
  rcases eq_or_lt_of_le hu with rfl | h
  · have hcl : IsClosed {x : ℝ | rr a x = x} := isClosed_eq (rr a).continuous continuous_id
    have h1 : Iio (-2 : ℝ) ⊆ {x : ℝ | rr a x = x} := fun x hx => a.2 x fun h => by
      have := h.1; have hx' : x < -2 := hx; linarith
    have h2 := hcl.closure_subset_iff.2 h1
    rw [closure_Iio] at h2
    exact h2 self_mem_Iic
  · exact a.2 u fun h' => by linarith [h'.1]

theorem gam_pos (a : Gam) {u : ℝ} (hu : -2 ≤ u) : -2 ≤ rr a u := by
  by_cases h : u ∈ Icc (-2 : ℝ) 2
  · exact (SG_maps a.2 h).1
  · have : rr a u = u := a.2 u h
    rwa [this]

theorem rf_near (a : Gam) {x : E} (hx : ‖x‖ ≤ 1) : rf a x = x := by
  rw [rf, gam_le a (by linarith)]
  by_cases h : x = 0
  · simp [h]
  · rw [sub_add_cancel, div_self (norm_ne_zero_iff.2 h), one_smul]

theorem rf_far (a : Gam) {x : E} (hx : 5 < ‖x‖) : rf a x = x := by
  have : rr a (‖x‖ - 3) = ‖x‖ - 3 := a.2 _ fun h => by linarith [h.2]
  rw [rf, this, sub_add_cancel, div_self (by linarith), one_smul]

theorem rf_norm (a : Gam) (x : E) : ‖rf a x‖ = rr a (‖x‖ - 3) + 3 := by
  by_cases hx : ‖x‖ ≤ 1
  · rw [rf_near a hx, gam_le a (by linarith)]; ring
  · push Not at hx
    have := gam_pos a (u := ‖x‖ - 3) (by linarith)
    rw [rf, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) (by linarith)),
      div_mul_cancel₀ _ (by linarith)]

theorem rf_mul (a b : Gam) (x : E) : rf (a * b) x = rf a (rf b x) := by
  by_cases hx : ‖x‖ ≤ 1
  · rw [rf_near _ hx, rf_near b hx, rf_near a hx]
  · push Not at hx
    have h1 := gam_pos b (u := ‖x‖ - 3) (by linarith)
    conv_rhs => rw [rf, rf_norm, add_sub_cancel_right]
    rw [rf, rf, rmul, smul_smul]
    congr 1
    have : rr b (‖x‖ - 3) + 3 ≠ 0 := by linarith
    field_simp

theorem rf_cont (a : Gam) : Continuous (rf a : E → E) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases h : x = 0
  · subst h
    refine continuousAt_id.congr ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : E) one_pos] with y hy
    exact (rf_near a (by simpa using hy)).symm
  · refine ContinuousAt.smul (ContinuousAt.div ?_ continuous_norm.continuousAt (norm_ne_zero_iff.2 h)) continuousAt_id
    exact (((rr a).continuous.comp (continuous_norm.sub continuous_const)).add continuous_const).continuousAt

theorem rf_one (x : E) : rf 1 x = x := by
  rw [rf, rone, sub_add_cancel]
  by_cases h : x = 0
  · simp [h]
  · rw [div_self (norm_ne_zero_iff.2 h), one_smul]

noncomputable def Rad : Gam →* (E ≃ₜ E) where
  toFun a := ⟨⟨rf a, rf a⁻¹, fun x => by rw [← rf_mul, inv_mul_cancel, rf_one],
    fun x => by rw [← rf_mul, mul_inv_cancel, rf_one]⟩, rf_cont a, rf_cont a⁻¹⟩
  map_one' := by ext x; exact rf_one x
  map_mul' a b := by ext x; exact rf_mul a b x

variable (E) in
theorem emb (M : Type*) [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [Nonempty M] :
    ∃ ι : Gam →* (M ≃ₜ M), Function.Injective ι := by
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨p⟩ := ‹Nonempty M›
  obtain ⟨r, hr, hb⟩ := chart_ball (E := E) isOpen_univ (mem_univ p)
  have ht := hb.trans inter_subset_left
  set c := chartAt E p p
  obtain ⟨A, hA⟩ : ∃ A : E ≃ₜ E, ∀ x, A x = c + (r / 5) • x :=
    ⟨(Homeomorph.smulOfNeZero (r / 5) (by positivity)).trans (Homeomorph.addLeft c), fun x => rfl⟩
  have hsup : ∀ a : Gam, A * Rad a * A⁻¹ ∈ SG (Metric.closedBall c r) := by
    intro a x hx
    change A (Rad a (A.symm x)) = x
    obtain ⟨y, rfl⟩ := A.surjective x
    rw [A.symm_apply_apply]
    congr 1
    apply rf_far
    by_contra h
    apply hx
    rw [hA, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    push Not at h
    nlinarith
  let j : Gam →* SG (Metric.closedBall c r) :=
    { toFun := fun a => ⟨A * Rad a * A⁻¹, hsup a⟩
      map_one' := by apply Subtype.ext; simp
      map_mul' := fun a b => by apply Subtype.ext; simp [mul_assoc] }
  refine ⟨(ext (chartAt E p) ht (isCompact_closedBall c r)).comp j, ?_⟩
  rw [injective_iff_map_eq_one]
  intro a ha
  apply rr_inj
  ext u
  rw [rone]
  by_cases hu : u ∈ Icc (-2 : ℝ) 2
  swap
  · exact a.2 u hu
  obtain ⟨v, hv⟩ := exists_norm_eq E (zero_le_one (α := ℝ))
  set y : E := (u + 3) • v
  have hy : ‖y‖ = u + 3 := by
    rw [norm_smul, hv, Real.norm_eq_abs, abs_of_nonneg (by linarith [hu.1]), mul_one]
  have hyt : A y ∈ Metric.closedBall c r := by
    rw [hA, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity), hy]
    have := hu.2
    nlinarith
  have hs := (chartAt E p).map_target (ht hyt)
  have h1 := ext_apply (chartAt E p) ht (isCompact_closedBall c r) (j a) hs
  have h2 : ext (chartAt E p) ht (isCompact_closedBall c r) (j a) = 1 := ha
  rw [h2, (chartAt E p).right_inv (ht hyt)] at h1
  have h3 : (j a).1 (A y) = A (Rad a y) := by
    change A (Rad a (A.symm (A y))) = _
    rw [A.symm_apply_apply]
  have h4 : A y = (j a).1 (A y) := (chartAt E p).symm.injOn (ht hyt) (ht (SG_maps (j a).2 hyt)) h1
  rw [h3] at h4
  have h5 := A.injective h4
  have h6 := rf_norm a y
  change y = rf a y at h5
  rw [← h5, hy, add_sub_cancel_right] at h6
  linarith

end Rad
end SB166

open Set Topology ScottishBook166
set_option linter.all false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SB166
section Lev
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [ConnectedSpace M]

variable (E) in
include E in
theorem normal_nc (A : Subgroup (M ≃ₜ M)) [hA : A.Normal] {a b : M ≃ₜ M} (ha : a ∈ A) (ha1 : a ≠ 1) (hb : b ≠ 1) :
    ∃ c ∈ A, ¬ Commute b c := by
  have H := flex_id E (M := M)
  obtain ⟨x, hx⟩ := exists_moved H.inj ha1
  obtain ⟨y, hy⟩ := exists_moved H.inj hb
  obtain ⟨h, -, hh⟩ := conn_trans E (M := M) isOpen_univ isPreconnected_univ (mem_univ x) (mem_univ y)
  obtain ⟨W, hW, hyW, -, hWb⟩ := exists_off hy isOpen_univ (mem_univ y)
  obtain ⟨V, hV, hxV, hVW, hVa⟩ := exists_off hx (hW.preimage h.continuous) (show x ∈ h ⁻¹' W by rw [mem_preimage, hh]; exact hyW)
  obtain ⟨k1, k2, h1, h2, h12⟩ := H.noncomm hV ⟨x, hxV⟩
  -- a1 = a k1 a⁻¹ k1⁻¹
  have m1 : a * (k1 * a⁻¹ * k1⁻¹) ∈ A := A.mul_mem ha (hA.conj_mem _ (A.inv_mem ha) k1)
  have m2 : (a * (k1 * a⁻¹ * k1⁻¹)) * (k2 * (a * (k1 * a⁻¹ * k1⁻¹))⁻¹ * k2⁻¹) ∈ A :=
    A.mul_mem m1 (hA.conj_mem _ (A.inv_mem m1) k2)
  have hs3 : spt (MonoidHom.id (M ≃ₜ M)) (a * k1 * a⁻¹) ⊆ Vᶜ := by
    rw [spt_conj]
    rintro _ ⟨z, hz, rfl⟩
    exact hVa z (h1 hz)
  have hcom : Commute (a * k1 * a⁻¹) k2 := comm_of_disj H.inj
    (disjoint_left.2 fun z hz hz' => hs3 hz (h2 hz'))
  have hcom1 : Commute (a * k1 * a⁻¹) k1 := comm_of_disj H.inj
    (disjoint_left.2 fun z hz hz' => hs3 hz (h1 hz'))
  have e : (a * (k1 * a⁻¹ * k1⁻¹)) * (k2 * (a * (k1 * a⁻¹ * k1⁻¹))⁻¹ * k2⁻¹) = k1⁻¹ * k2 * k1 * k2⁻¹ := by
    have e1 : a * (k1 * a⁻¹ * k1⁻¹) = k1⁻¹ * (a * k1 * a⁻¹) := by
      rw [← (hcom1.inv_right).eq]; group
    rw [e1]
    generalize a * k1 * a⁻¹ = q at hcom hcom1
    calc k1⁻¹ * q * (k2 * (k1⁻¹ * q)⁻¹ * k2⁻¹) = k1⁻¹ * (q * k2) * q⁻¹ * k1 * k2⁻¹ := by group
      _ = _ := by rw [hcom.eq]; group
  rw [e] at m2
  set c := k1⁻¹ * k2 * k1 * k2⁻¹ with hc
  have hc1 : c ≠ 1 := by
    intro h
    apply h12
    have : k2 * k1 = k1 * k2 := by
      have := congrArg (fun z => k1 * z * k2) h
      simp only [hc] at this
      calc k2 * k1 = k1 * (k1⁻¹ * k2 * k1 * k2⁻¹) * k2 := by group
        _ = _ := by rw [this]; group
    exact this.symm
  have hcs : spt (MonoidHom.id (M ≃ₜ M)) c ⊆ V := by
    refine (spt_mul _ _).trans (union_subset ((spt_mul _ _).trans (union_subset ((spt_mul _ _).trans
      (union_subset ?_ h2)) h1)) ?_) <;> rw [spt_inv] <;> assumption
  refine ⟨h * c * h⁻¹, hA.conj_mem _ m2 h, ?_⟩
  refine not_comm (ρ := MonoidHom.id (M ≃ₜ M)) (W := W) ?_ ?_ hWb
  · rw [spt_conj]; rintro _ ⟨z, hz, rfl⟩; exact hVW (hcs hz)
  · refine exists_moved H.inj ?_
    intro h'
    exact hc1 (by simpa using h')

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Nontrivial F]
variable {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace F N]

/-- restriction to the interior of a level set -/
def Lvl (g : C(N, ℝ)) (c : ℝ) : Set N := interior (g ⁻¹' {c})

theorem lvl_open (g : C(N, ℝ)) (c : ℝ) : IsOpen (Lvl g c) := isOpen_interior
theorem lvl_eq {g : C(N, ℝ)} {c : ℝ} {x : N} (h : x ∈ Lvl g c) : g x = c :=
  interior_subset (s := g ⁻¹' {c}) h

theorem lvl_map {g : C(N, ℝ)} (c : ℝ) (h : InvarianceGroup g) (x : N) : x ∈ Lvl g c ↔ h.1 x ∈ Lvl g c := by
  have : ∀ (h : InvarianceGroup g) x, x ∈ Lvl g c → h.1 x ∈ Lvl g c := by
    intro h x hx
    have h1 : IsOpen (h.1 '' Lvl g c) := h.1.isOpenMap _ (lvl_open g c)
    refine interior_maximal ?_ h1 ⟨x, hx, rfl⟩
    rintro _ ⟨z, hz, rfl⟩
    change g (h.1 z) = c
    rw [show g (h.1 z) = g z from h.2 z]; exact lvl_eq hz
  refine ⟨this h x, fun hx => ?_⟩
  have := this h⁻¹ _ hx
  have e : (h⁻¹).1 (h.1 x) = x := h.1.symm_apply_apply x
  rwa [e] at this

def resL (g : C(N, ℝ)) (c : ℝ) : InvarianceGroup g →* (Lvl g c ≃ₜ Lvl g c) where
  toFun h := h.1.subtype (lvl_map c h)
  map_one' := by ext x; rfl
  map_mul' a b := by ext x; rfl

theorem resL_apply (g : C(N, ℝ)) (c : ℝ) (h : InvarianceGroup g) (x : Lvl g c) :
    ((resL g c h x : Lvl g c) : N) = h.1 x := rfl

theorem inv_of_supp {g : C(N, ℝ)} {c : ℝ} {H : N ≃ₜ N} (h : ∀ x ∉ Lvl g c, H x = x) : H ∈ InvarianceGroup g := by
  intro x
  by_cases hx : x ∈ Lvl g c
  · rw [lvl_eq hx, lvl_eq (SG_maps (C := Lvl g c) h hx)]
  · rw [h x hx]

variable (E F) in
include E F in
theorem levels [SecondCountableTopology N] (g : C(N, ℝ)) (φ : (M ≃ₜ M) ≃* InvarianceGroup g) :
    ∃ c, (Lvl g c).Nonempty ∧ ∃ Ψ : M ≃ₜ Lvl g c, ∀ (h : M ≃ₜ M) (x : M), ((Ψ (h x) : Lvl g c) : N) = (φ h).1 (Ψ x) := by
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  haveI : ProperSpace F := FiniteDimensional.proper ℝ F
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  haveI : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace F N
  obtain ⟨ι, hι⟩ := emb E M
  obtain ⟨T, hT0, hT1, hT⟩ := path_cont
  set ψ : Gam →* (N ≃ₜ N) := (InvarianceGroup g).subtype.comp (φ.toMonoidHom.comp ι) with hψ
  have hψa : ∀ k, ψ k = (φ (ι k)).1 := fun k => rfl
  obtain ⟨c1, c2⟩ := hT ψ
  have hψg : ∀ k x, g (ψ k x) = g x := fun k x => (φ (ι k)).2 x
  -- normal subgroups attached to sets of levels
  let K : Set ℝ → Subgroup (M ≃ₜ M) := fun J =>
    { carrier := {h | ∀ x, g x ∉ J → (φ h).1 x = x}
      mul_mem' := fun {a b} ha hb x hx => by
        rw [map_mul]; change (φ a).1 ((φ b).1 x) = x; rw [hb x hx, ha x hx]
      one_mem' := fun x _ => by rw [map_one]; rfl
      inv_mem' := fun {a} ha x hx => by
        rw [map_inv]; change (φ a).1.symm x = x; rw [Homeomorph.symm_apply_eq, ha x hx] }
  have hK : ∀ J h, h ∈ K J ↔ ∀ x, g x ∉ J → (φ h).1 x = x := fun J h => Iff.rfl
  have hKn : ∀ J, (K J).Normal := by
    refine fun J => ⟨fun h hh k => ?_⟩
    rw [hK] at hh ⊢
    intro x hx
    rw [map_mul, map_mul, map_inv]
    change (φ k).1 ((φ h).1 ((φ k).1.symm x)) = x
    have : g ((φ k).1.symm x) = g x := ((φ k)⁻¹).2 x
    rw [hh _ (by rwa [this]), Homeomorph.apply_symm_apply]
  have hcomm : ∀ J J', Disjoint J J' → ∀ a ∈ K J, ∀ b ∈ K J', Commute a b := by
    intro J J' hJ a ha b hb
    refine comm_of_disj (ρ := (InvarianceGroup g).subtype.comp φ.toMonoidHom)
      (Subtype.val_injective.comp φ.injective) (disjoint_left.2 fun x hx hx' => ?_)
    have h1 : g x ∈ J := by by_contra h; exact hx (ha x h)
    have h2 : g x ∈ J' := by by_contra h; exact hx' (hb x h)
    exact disjoint_left.1 hJ h1 h2
  have hex : ∀ t y, ψ (T t) y ≠ y → ∀ δ > 0, ∃ a ∈ K (Metric.ball (g y) δ), a ≠ 1 := by
    intro t y hy δ hδ
    obtain ⟨H, hH⟩ := trunc c1 c2 g hψg ⟨fun s => t * max 0 (1 - |s - g y| / δ), by fun_prop⟩
    simp only [ContinuousMap.coe_mk] at hH
    have hHg : H ∈ InvarianceGroup g := fun x => by rw [hH]; exact hψg _ _
    refine ⟨φ.symm ⟨H, hHg⟩, ?_, ?_⟩
    · rw [hK]
      intro x hx
      rw [MulEquiv.apply_symm_apply]
      change H x = x
      rw [Metric.mem_ball, Real.dist_eq, not_lt] at hx
      have : 1 - |g x - g y| / δ ≤ 0 := by
        rw [sub_nonpos, le_div_iff₀ hδ]; linarith
      rw [hH, max_eq_left this, mul_zero, hT0, map_one]; rfl
    · intro h
      have h1 : (⟨H, hHg⟩ : InvarianceGroup g) = 1 := by simpa using congrArg φ h
      have h2 : H y = y := congrArg (fun z : InvarianceGroup g => (z.1 : N ≃ₜ N) y) h1
      rw [hH] at h2
      simp at h2
      exact hy h2
  have hψi : Function.Injective ψ := Subtype.val_injective.comp (φ.injective.comp hι)
  obtain ⟨y0, hy0⟩ := exists_moved hψi hT1
  have hlev : ∀ y, ψ (T 1) y ≠ y → g y = g y0 := by
    intro y hy
    by_contra hne
    have hd : 0 < |g y - g y0| / 2 := by have := abs_pos.2 (sub_ne_zero.2 hne); linarith
    obtain ⟨a, ha, ha1⟩ := hex 1 y hy _ hd
    obtain ⟨b, hb, hb1⟩ := hex 1 y0 hy0 _ hd
    haveI := hKn (Metric.ball (g y) (|g y - g y0| / 2))
    obtain ⟨c, hc, hbc⟩ := normal_nc E _ ha ha1 hb1
    refine hbc (hcomm _ _ (disjoint_left.2 fun z h1 h2 => ?_) c hc b hb).symm
    rw [Metric.mem_ball, Real.dist_eq] at h1 h2
    have := abs_sub_le (g y) z (g y0)
    rw [abs_sub_comm (g y) z] at this
    linarith
  have hsW : spt ψ (T 1) ⊆ Lvl g (g y0) := interior_maximal (fun y hy => hlev y hy) (spt_open _)
  have hWne : (Lvl g (g y0)).Nonempty := ⟨y0, hsW hy0⟩
  -- elements fixing everything off the level interior
  have hPs : ∀ a ∈ K {g y0}, ∀ x ∉ Lvl g (g y0), (φ a).1 x = x := by
    intro a ha x hx
    by_contra h
    apply hx
    refine interior_maximal (s := g ⁻¹' {g y0}) (t := {x | (φ a).1 x ≠ x}) (fun z hz => ?_)
      (isOpen_ne_fun (φ a).1.continuous continuous_id) h
    by_contra h'
    exact hz (ha z h')
  have hPt : ι (T 1) ∈ K {g y0} := by
    rw [hK]; intro x hx; by_contra h; exact hx (hlev x h)
  haveI := hKn {g y0}
  let σ : (M ≃ₜ M) →* (Lvl g (g y0) ≃ₜ Lvl g (g y0)) := (resL g (g y0)).comp φ.toMonoidHom
  have hσ : ∀ h x, ((σ h x : Lvl g (g y0)) : N) = (φ h).1 x := fun h x => rfl
  haveI : LocallyCompactSpace (Lvl g (g y0)) := (lvl_open g (g y0)).locallyCompactSpace
  have hOim : ∀ U : Set (Lvl g (g y0)), IsOpen U → IsOpen (Subtype.val '' U) := fun U hU =>
    (lvl_open g (g y0)).isOpenMap_subtype_val U hU
  have FF : Flex σ := by
    refine ⟨?_, ?_, ?_⟩
    · rw [injective_iff_map_eq_one]
      intro b hb
      by_contra hb1
      obtain ⟨c, hc, hbc⟩ := normal_nc E (K {g y0}) hPt (fun h => hT1 (hι (by rw [h, map_one]))) hb1
      apply hbc
      refine comm_of_disj (ρ := (InvarianceGroup g).subtype.comp φ.toMonoidHom)
        (Subtype.val_injective.comp φ.injective) (disjoint_left.2 fun x hx hx' => ?_)
      have h1 : x ∈ Lvl g (g y0) := by by_contra h; exact hx' (hPs c hc x h)
      apply hx
      have := hσ b ⟨x, h1⟩
      rw [hb] at this
      exact this.symm
    · intro U hU p hp
      obtain ⟨V, hV, hpV, hVU, h⟩ := push F (hOim U hU) (mem_image_of_mem _ hp)
      refine ⟨Subtype.val ⁻¹' V, hV.preimage continuous_subtype_val, hpV, fun q hq => ?_⟩
      obtain ⟨H, ⟨C, -, hC, hf⟩, hH⟩ := h q hq
      have hHg : H ∈ InvarianceGroup g := inv_of_supp (c := g y0) fun x hx => hf x fun h => by
        obtain ⟨z, -, rfl⟩ := hC h; exact hx z.2
      refine ⟨φ.symm ⟨H, hHg⟩, fun x hx => ?_, ?_⟩
      · by_contra hxU
        apply hx
        apply Subtype.ext
        rw [hσ, MulEquiv.apply_symm_apply]
        refine hf _ fun h => ?_
        obtain ⟨z, hz, hz'⟩ := hC h
        exact hxU (Subtype.ext hz' ▸ hz)
      · apply Subtype.ext
        rw [hσ, MulEquiv.apply_symm_apply]; exact hH
    · intro U hU hne
      obtain ⟨H, hf, hH⟩ := tor F (hOim U hU) (hne.image _)
      have hHg : H ∈ InvarianceGroup g := inv_of_supp (c := g y0) fun x hx => hf x fun h => by
        obtain ⟨z, -, rfl⟩ := h; exact hx z.2
      refine ⟨φ.symm ⟨H, hHg⟩, fun x hx => ?_, ?_⟩
      · by_contra hxU
        apply hx
        apply Subtype.ext
        rw [hσ, MulEquiv.apply_symm_apply]
        refine hf _ fun h => ?_
        obtain ⟨z, hz, hz'⟩ := h
        exact hxU (Subtype.ext hz' ▸ hz)
      · intro h
        rw [← map_pow] at h
        have h2 := congrArg φ h
        rw [MulEquiv.apply_symm_apply, map_one] at h2
        exact hH (congrArg Subtype.val h2)
  obtain ⟨Ψ, hΨ⟩ := rubin_abstract (flex_id E (M := M)) FF
  exact ⟨g y0, hWne, Ψ, fun h x => by rw [← hσ, ← hΨ]; rfl⟩

end Lev
end SB166

open Set Topology
set_option linter.all false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SB166
section Cross

theorem const2pi {A : Type*} [TopologicalSpace A] [PreconnectedSpace A] {h : A → ℝ} (hc : Continuous h)
    (hi : ∀ x, ∃ n : ℤ, h x = n * (2 * Real.pi)) (x y : A) : h x = h y := by
  have hp : (2 * Real.pi) ≠ 0 := by positivity
  choose n hn using hi
  have h1 : Continuous n := by
    rw [Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff]
    have : ((↑) : ℤ → ℝ) ∘ n = fun x => h x / (2 * Real.pi) := by
      ext x; simp only [Function.comp]; rw [hn x]; field_simp
    rw [this]; exact hc.div_const _
  have := PreconnectedSpace.constant ‹_› h1 (x := x) (y := y)
  rw [hn, hn, this]

theorem circ_int {a b : ℝ} (h1 : Real.cos a = Real.cos b) (h2 : Real.sin a = Real.sin b) :
    ∃ n : ℤ, a - b = n * (2 * Real.pi) := by
  have h : Circle.exp a = Circle.exp b := by
    apply Subtype.ext
    rw [Circle.coe_exp, Circle.coe_exp, Complex.exp_mul_I, Complex.exp_mul_I]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_sin, h1, h2]
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  exact ⟨m, by rw [hm]; ring⟩

variable {N : Type*} [TopologicalSpace N] [T2Space N] [LocallyCompactSpace N] [LocallyConnectedSpace N]

theorem cross {W C : Set N} (hW : IsOpen W) (hC : IsCompact C) (hCW : C ⊆ W) (Q : C(ℝ × ℝ, N))
    (hb : ∀ s, Q (s, 0) ∈ C) (ht : ∀ s, Q (s, 1) ∉ W) :
    ∃ t t', ∃ O : Set N, IsOpen O ∧ IsPreconnected O ∧ O ⊆ W \ C ∧ Q (0, t) ∈ O ∧ Q (1, t') ∈ O := by
  by_contra hno
  push Not at hno
  have hWC : IsOpen (W \ C) := hW.sdiff hC.isClosed
  set R : Set N := {x | x ∈ W \ C ∧ ∃ t', Q (1, t') ∈ connectedComponentIn (W \ C) x} with hR
  have hcc : ∀ x ∈ W \ C, ∀ y ∈ connectedComponentIn (W \ C) x, (y ∈ R ↔ x ∈ R) := by
    intro x hx y hy
    have := connectedComponentIn_eq hy
    simp only [hR, mem_ofPred_eq, ← this, hx, connectedComponentIn_subset _ _ hy]
  have hL : ∀ t, Q (0, t) ∉ R := by
    rintro t ⟨h1, t', h2⟩
    exact hno t t' _ hWC.connectedComponentIn isPreconnected_connectedComponentIn
      (connectedComponentIn_subset _ _) (mem_connectedComponentIn h1) h2
  have hRt : ∀ t, Q (1, t) ∈ W \ C → Q (1, t) ∈ R := fun t h => ⟨h, t, mem_connectedComponentIn h⟩
  obtain ⟨f, hf1, hf0, -, hf⟩ := exists_continuous_one_zero_of_isCompact hC hW.isClosed_compl
    (disjoint_compl_right_iff_subset.2 hCW)
  classical
  -- angle and its sine
  let a : ℝ × ℝ → ℝ := fun p => Real.pi * (1 - f (Q p))
  have ha : Continuous a := continuous_const.mul (continuous_const.sub (f.continuous.comp Q.continuous))
  have haC : ∀ p, Q p ∈ C → a p = 0 := fun p hp => by
    have : f (Q p) = 1 := hf1 hp
    simp [a, this]
  have haW : ∀ p, Q p ∉ W → a p = Real.pi := fun p hp => by
    have : f (Q p) = 0 := hf0 hp
    simp [a, this]
  have hsin : ∀ p, Q p ∉ W \ C → Real.sin (a p) = 0 := by
    intro p hp
    by_cases h : Q p ∈ W
    · rw [haC p (by by_contra h'; exact hp ⟨h, h'⟩), Real.sin_zero]
    · rw [haW p h, Real.sin_pi]
  let v : ℝ × ℝ → ℝ := fun p => if Q p ∈ R then - Real.sin (a p) else Real.sin (a p)
  have hv : Continuous v := by
    rw [continuous_iff_continuousAt]
    intro p
    have hs : Continuous fun p => Real.sin (a p) := Real.continuous_sin.comp ha
    by_cases hp : Q p ∈ W \ C
    · have hn : ∀ᶠ q in 𝓝 p, (Q q ∈ R ↔ Q p ∈ R) := by
        filter_upwards [(hWC.connectedComponentIn.preimage Q.continuous).mem_nhds
          (show p ∈ Q ⁻¹' connectedComponentIn (W \ C) (Q p) from mem_connectedComponentIn hp)] with q hq
        exact hcc _ hp _ hq
      by_cases h : Q p ∈ R
      · refine hs.neg.continuousAt.congr ?_
        filter_upwards [hn] with q hq
        simp only [v, if_pos (hq.2 h), Pi.neg_apply]
      · refine hs.continuousAt.congr ?_
        filter_upwards [hn] with q hq
        simp only [v, if_neg (fun h' => h (hq.1 h'))]
    · have h0 := hsin p hp
      have hv0 : v p = 0 := by simp only [v]; split_ifs <;> simp [h0]
      rw [ContinuousAt, hv0]
      have h1 : Filter.Tendsto (fun q => |Real.sin (a q)|) (𝓝 p) (𝓝 0) := by
        have := hs.abs.tendsto p
        simpa only [h0, abs_zero] using this
      refine squeeze_zero_norm (fun q => ?_) h1
      simp only [v, Real.norm_eq_abs]
      split_ifs <;> simp
  have hv2 : ∀ p, Real.cos (a p) ^ 2 + v p ^ 2 = 1 := by
    intro p
    simp only [v]; split_ifs <;> [rw [neg_sq]; skip] <;> exact Real.cos_sq_add_sin_sq _
  let G : C(ℝ × ℝ, Circle) := ⟨fun p => ⟨⟨Real.cos (a p), v p⟩, by
      show _ ∈ Metric.sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm, Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, hv2, Real.sqrt_one]⟩, by
    refine Continuous.subtype_mk ?_ _
    exact Complex.equivRealProdCLM.symm.continuous.comp ((Real.continuous_cos.comp ha).prodMk hv)⟩
  obtain ⟨e0, he0⟩ := Circle.exp_surjective (G (0, 0))
  obtain ⟨Θ, ⟨-, hΘ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts G (0, 0) e0 he0
  have hΘ' : ∀ p, Real.cos (Θ p) = Real.cos (a p) ∧ Real.sin (Θ p) = v p := by
    intro p
    have h1 : ((Circle.exp (Θ p) : Circle) : ℂ) = (G p : ℂ) := congrArg Subtype.val (congrFun hΘ p)
    rw [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h1
    have h2 := congrArg Complex.re h1
    have h3 := congrArg Complex.im h1
    simp at h2 h3
    exact ⟨h2, h3⟩
  have c1 : Continuous fun t : ℝ => ((0 : ℝ), t) := by fun_prop
  have c2 : Continuous fun t : ℝ => ((1 : ℝ), t) := by fun_prop
  have c3 : Continuous fun s : ℝ => (s, (0 : ℝ)) := by fun_prop
  have c4 : Continuous fun s : ℝ => (s, (1 : ℝ)) := by fun_prop
  have b1 := const2pi (h := fun t => Θ (0, t) - a (0, t)) ((Θ.continuous.comp c1).sub (ha.comp c1)) (fun t => by
    obtain ⟨h1, h2⟩ := hΘ' (0, t)
    apply circ_int h1
    rw [h2]; simp only [v, if_neg (hL t)]) 0 1
  have b2 := const2pi (h := fun t => Θ (1, t) - (- a (1, t))) ((Θ.continuous.comp c2).sub (ha.comp c2).neg) (fun t => by
    obtain ⟨h1, h2⟩ := hΘ' (1, t)
    apply circ_int (by rw [h1, Real.cos_neg])
    rw [h2, Real.sin_neg]
    by_cases h : Q (1, t) ∈ W \ C
    · simp only [v, if_pos (hRt t h)]
    · have := hsin _ h
      simp only [v, this]; simp) 0 1
  have b3 := const2pi (h := fun s => Θ (s, 0) - a (s, 0)) ((Θ.continuous.comp c3).sub (ha.comp c3)) (fun s => by
    obtain ⟨h1, h2⟩ := hΘ' (s, 0)
    have h3 := hsin (s, 0) (fun h => h.2 (hb s))
    apply circ_int h1
    rw [h2]; simp only [v, h3]; simp) 0 1
  have b4 := const2pi (h := fun s => Θ (s, 1) - a (s, 1)) ((Θ.continuous.comp c4).sub (ha.comp c4)) (fun s => by
    obtain ⟨h1, h2⟩ := hΘ' (s, 1)
    have h3 := hsin (s, 1) (fun h => ht s h.1)
    apply circ_int h1
    rw [h2]; simp only [v, h3]; simp) 0 1
  simp only [haC _ (hb _), haW _ (ht _)] at b1 b2 b3 b4
  have := Real.pi_pos
  linarith

end Cross
end SB166

open Set Topology
set_option linter.all false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SB166
section Glue2
variable {N : Type*} [TopologicalSpace N] [T2Space N]

/-- glueing locally finitely many commuting homeomorphisms -/
theorem lf_glueF {W : Set N} (h : ℕ → (N ≃ₜ N)) (K : ℕ → Set N)
    (hd : ∀ i j, i ≠ j → Disjoint (K i) (K j)) (hs : ∀ i, ∀ x ∉ K i, h i x = x)
    (hl : ∀ x ∈ W, ∃ m : ℕ, ∃ O : Set N, IsOpen O ∧ x ∈ O ∧ ∀ i ≥ m, Disjoint O (K i)) :
    ∃ F : N → N, (∀ i, ∀ x ∈ K i, F x = h i x) ∧ (∀ x, (∀ i, x ∉ K i) → F x = x) ∧
      ∀ x ∈ W, ContinuousAt F x := by
  classical
  let F : N → N := fun x => if hx : ∃ i, x ∈ K i then h hx.choose x else x
  have F1 : ∀ i, ∀ x ∈ K i, F x = h i x := by
    intro i x hx
    have h1 : ∃ i, x ∈ K i := ⟨i, hx⟩
    have h2 : h1.choose = i := by
      by_contra h'; exact disjoint_left.1 (hd _ _ h') h1.choose_spec hx
    simp only [F, dif_pos h1, h2]
  have F2 : ∀ x, (∀ i, x ∉ K i) → F x = x := by
    intro x hx
    have : ¬ ∃ i, x ∈ K i := by push Not; exact hx
    simp only [F, dif_neg this]
  refine ⟨F, F1, F2, fun x hx => ?_⟩
  obtain ⟨m, O, hO, hxO, hm⟩ := hl x hx
  have key : ∀ m : ℕ, ∃ P : N → N, Continuous P ∧ (∀ i < m, ∀ x ∈ K i, P x = h i x) ∧
      ∀ x, (∀ i < m, x ∉ K i) → P x = x := by
    intro m
    induction m with
    | zero => exact ⟨id, continuous_id, by simp, by simp⟩
    | succ m ih =>
      obtain ⟨P, h1, h2, h3⟩ := ih
      refine ⟨h m ∘ P, (h m).continuous.comp h1, fun i hi x hx => ?_, fun x hx => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · simp only [Function.comp]
          rw [h2 i hi x hx]
          exact hs m _ fun h' => disjoint_left.1 (hd i m hi.ne) (SG_maps (C := K i) (hs i) hx) h'
        · simp only [Function.comp]
          rw [h3 x fun j hj h' => disjoint_left.1 (hd j _ hj.ne) h' hx]
      · simp only [Function.comp]
        rw [h3 x fun j hj => hx j (hj.trans (Nat.lt_succ_self _)), hs m x (hx m (Nat.lt_succ_self _))]
  obtain ⟨P, h1, h2, h3⟩ := key m
  refine h1.continuousAt.congr ?_
  filter_upwards [hO.mem_nhds hxO] with y hy
  have hy' : ∀ i ≥ m, y ∉ K i := fun i hi h' => disjoint_left.1 (hm i hi) hy h'
  by_cases h' : ∃ i, y ∈ K i
  · obtain ⟨i, hi⟩ := h'
    have : i < m := by by_contra h''; exact hy' i (not_lt.1 h'') hi
    rw [h2 i this y hi, F1 i y hi]
  · push Not at h'
    rw [h3 y fun i _ => h' i, F2 y h']

theorem lf_glue {W : Set N} (h : ℕ → (N ≃ₜ N)) (K : ℕ → Set N) (hKW : ∀ i, K i ⊆ W)
    (hd : ∀ i j, i ≠ j → Disjoint (K i) (K j)) (hs : ∀ i, ∀ x ∉ K i, h i x = x)
    (hl : ∀ x ∈ W, ∃ m : ℕ, ∃ O : Set N, IsOpen O ∧ x ∈ O ∧ ∀ i ≥ m, Disjoint O (K i)) :
    ∃ F : W ≃ₜ W, (∀ i, ∀ x : W, (x : N) ∈ K i → (F x : N) = h i x) ∧
      (∀ x : W, (∀ i, (x : N) ∉ K i) → F x = x) := by
  have hs' : ∀ i, ∀ x ∉ K i, (h i).symm x = x := fun i x hx => by
    rw [Homeomorph.symm_apply_eq, hs i x hx]
  obtain ⟨F, F1, F2, Fc⟩ := lf_glueF h K hd hs hl
  obtain ⟨G, G1, G2, Gc⟩ := lf_glueF (fun i => (h i).symm) K hd hs' hl
  have mF : ∀ i x, x ∈ K i → F x ∈ K i := fun i x hx => by
    rw [F1 i x hx]; exact SG_maps (C := K i) (hs i) hx
  have mG : ∀ i x, x ∈ K i → G x ∈ K i := fun i x hx => by
    rw [G1 i x hx]; exact SG_maps (C := K i) (h := (h i).symm) (hs' i) hx
  have wF : ∀ x ∈ W, F x ∈ W := fun x hx => by
    by_cases h' : ∃ i, x ∈ K i
    · obtain ⟨i, hi⟩ := h'; exact hKW i (mF i x hi)
    · push Not at h'; rwa [F2 x h']
  have wG : ∀ x ∈ W, G x ∈ W := fun x hx => by
    by_cases h' : ∃ i, x ∈ K i
    · obtain ⟨i, hi⟩ := h'; exact hKW i (mG i x hi)
    · push Not at h'; rwa [G2 x h']
  have GF : ∀ x, G (F x) = x := fun x => by
    by_cases h' : ∃ i, x ∈ K i
    · obtain ⟨i, hi⟩ := h'
      rw [G1 i _ (mF i x hi), F1 i x hi, Homeomorph.symm_apply_apply]
    · push Not at h'; rw [F2 x h', G2 x h']
  have FG : ∀ x, F (G x) = x := fun x => by
    by_cases h' : ∃ i, x ∈ K i
    · obtain ⟨i, hi⟩ := h'
      rw [F1 i _ (mG i x hi), G1 i x hi, Homeomorph.apply_symm_apply]
    · push Not at h'; rw [G2 x h', F2 x h']
  refine ⟨⟨⟨fun x => ⟨F x, wF x x.2⟩, fun x => ⟨G x, wG x x.2⟩, fun x => Subtype.ext (GF x),
    fun x => Subtype.ext (FG x)⟩, ?_, ?_⟩, fun i x hx => F1 i x hx, fun x hx => Subtype.ext (F2 x hx)⟩
  · refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun x => ?_) _
    exact (Fc x x.2).comp continuous_subtype_val.continuousAt
  · refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun x => ?_) _
    exact (Gc x x.2).comp continuous_subtype_val.continuousAt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]

variable (E) in
include E in
/-- a proper open set reached through a square has a homeomorphism that does not extend -/
theorem noext [SecondCountableTopology N] [ChartedSpace E N] {W : Set N} (hW : IsOpen W) (Q : C(ℝ × ℝ, N))
    (hb : ∀ s, Q (s, 0) ∈ W) (hbc : IsCompact (range fun s => Q (s, 0))) (ht : ∀ s, Q (s, 1) ∉ W)
    (hL : IsCompact (range fun t => Q (0, t))) (hR : IsCompact (range fun t => Q (1, t)))
    (hLR : ∀ t t', Q (0, t) ≠ Q (1, t')) :
    ∃ k : W ≃ₜ W, ¬ ∃ k' : N ≃ₜ N, ∀ w : W, k' w = k w := by
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  haveI : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace E N
  haveI : LocallyConnectedSpace N := ChartedSpace.locallyConnectedSpace E N
  haveI : LocallyCompactSpace W := hW.locallyCompactSpace
  letI := TopologicalSpace.metrizableSpaceMetric N
  let Ex := CompactExhaustion.choice W
  let St := {D : Set N // IsCompact D ∧ D ⊆ W ∧ ∀ s, Q (s, 0) ∈ D}
  have step : ∀ D : St, ∃ (t t' : ℝ) (h : N ≃ₜ N) (K : Set N), IsCompact K ∧ K ⊆ W \ D.1 ∧ (∀ x ∉ K, h x = x) ∧
      h (Q (0, t)) = Q (1, t') := by
    rintro ⟨D, h1, h2, h3⟩
    obtain ⟨t, t', O, hO, hOc, hOW, m1, m2⟩ := cross hW h1 h2 Q h3 ht
    obtain ⟨h, ⟨K, hK, hKO, hf⟩, hh⟩ := conn_trans E hO hOc m1 m2
    exact ⟨t, t', h, K, hK, hKO.trans hOW, hf, hh⟩
  choose tt tt' hh KK s1 s2 s3 s4 using step
  let nxt : ℕ → St → St := fun n D => ⟨D.1 ∪ KK D ∪ Subtype.val '' Ex n,
    (D.2.1.union (s1 D)).union ((Ex.isCompact n).image continuous_subtype_val),
    union_subset (union_subset D.2.2.1 ((s2 D).trans diff_subset)) (by rintro _ ⟨x, -, rfl⟩; exact x.2),
    fun s => Or.inl (Or.inl (D.2.2.2 s))⟩
  let D0 : St := ⟨range fun s => Q (s, 0), hbc, by rintro _ ⟨s, rfl⟩; exact hb s, fun s => ⟨s, rfl⟩⟩
  let D : ℕ → St := fun n => Nat.rec D0 nxt n
  have hDs : ∀ n, D (n + 1) = nxt n (D n) := fun n => rfl
  have hDm : Monotone fun n => (D n).1 := monotone_nat_of_le_succ fun n => by
    rw [hDs]; exact fun x hx => Or.inl (Or.inl hx)
  have hKD : ∀ i j, i < j → KK (D i) ⊆ (D j).1 := fun i j hij => by
    refine Subset.trans ?_ (hDm (Nat.succ_le_of_lt hij))
    simp only [Nat.succ_eq_add_one, hDs]; exact fun x hx => Or.inl (Or.inr hx)
  have hED : ∀ i j, i < j → Subtype.val '' Ex i ⊆ (D j).1 := fun i j hij => by
    refine Subset.trans ?_ (hDm (Nat.succ_le_of_lt hij))
    simp only [Nat.succ_eq_add_one, hDs]; exact fun x hx => Or.inr hx
  -- limits
  obtain ⟨p, ⟨tp, hp⟩, φ1, hφ1, l1⟩ := hL.tendsto_subseq (x := fun n => Q (0, tt (D n))) fun n => ⟨_, rfl⟩
  obtain ⟨q, ⟨tq, hq⟩, φ2, hφ2, l2⟩ := hR.tendsto_subseq (x := fun n => Q (1, tt' (D (φ1 n)))) fun n => ⟨_, rfl⟩
  set φ := φ1 ∘ φ2 with hφ
  have hφm : StrictMono φ := hφ1.comp hφ2
  have l1' : Filter.Tendsto (fun n => Q (0, tt (D (φ n)))) Filter.atTop (𝓝 p) := l1.comp hφ2.tendsto_atTop
  have l2' : Filter.Tendsto (fun n => Q (1, tt' (D (φ n)))) Filter.atTop (𝓝 q) := l2
  have hdis : ∀ i j, i ≠ j → Disjoint (KK (D i)) (KK (D j)) := by
    have : ∀ i j, i < j → Disjoint (KK (D i)) (KK (D j)) := fun i j hij =>
      disjoint_left.2 fun x h1 h2 => (s2 _ h2).2 (hKD i j hij h1)
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact this i j h
    · exact (this j i h).symm
  obtain ⟨F, F1, F2⟩ := lf_glue (W := W) (fun n => hh (D (φ (2 * n)))) (fun n => KK (D (φ (2 * n))))
    (fun i => (s2 _).trans diff_subset)
    (fun i j hij => hdis _ _ fun h => hij (by have := hφm.injective h; omega))
    (fun i => s3 _) (fun x hx => by
      obtain ⟨m, hm⟩ := mem_iUnion.1 (Ex.iUnion_eq.symm ▸ mem_univ (⟨x, hx⟩ : W))
      refine ⟨m + 2, Subtype.val '' interior (Ex (m + 1)), hW.isOpenMap_subtype_val _ isOpen_interior,
        ⟨_, Ex.subset_interior_succ m hm, rfl⟩, fun i hi => disjoint_left.2 fun y hy hy' => (s2 _ hy').2 ?_⟩
      have h5 := hφm.id_le (2 * i)
      simp only [id] at h5
      exact hED (m + 1) (φ (2 * i)) (by omega) (image_mono interior_subset hy))
  refine ⟨F, ?_⟩
  rintro ⟨k', hk'⟩
  -- the point x_n lies in K_n
  have hxK : ∀ n, Q (0, tt (D n)) ∈ KK (D n) := by
    intro n
    by_contra h
    have h1 := s4 (D n)
    rw [s3 _ _ h] at h1
    exact hLR _ _ h1
  have hxW : ∀ n, Q (0, tt (D n)) ∈ W := fun n => (s2 _ (hxK n)).1
  have e1 : ∀ n, k' (Q (0, tt (D (φ (2 * n))))) = Q (1, tt' (D (φ (2 * n)))) := fun n => by
    have h1 := hk' ⟨_, hxW (φ (2 * n))⟩
    rw [F1 n _ (hxK _)] at h1
    rw [h1]; exact s4 _
  have e2 : ∀ n, k' (Q (0, tt (D (φ (2 * n + 1))))) = Q (0, tt (D (φ (2 * n + 1)))) := fun n => by
    have h1 := hk' ⟨_, hxW (φ (2 * n + 1))⟩
    rw [F2] at h1
    · exact h1
    · intro i h2
      refine disjoint_left.1 (hdis (φ (2 * i)) (φ (2 * n + 1)) fun h => ?_) h2 (hxK _)
      have := hφm.injective h; omega
  have g1 : Filter.Tendsto (fun n : ℕ => 2 * n) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun n => by simp only [id]; omega) Filter.tendsto_id
  have g2 : Filter.Tendsto (fun n : ℕ => 2 * n + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun n => by simp only [id]; omega) Filter.tendsto_id
  have u1 := (k'.continuous.tendsto p).comp (l1'.comp g1)
  have u2 := (k'.continuous.tendsto p).comp (l1'.comp g2)
  have v1 : k' p = q := tendsto_nhds_unique u1 (by
    simp only [Function.comp_def, e1]; exact l2'.comp g1)
  have v2 : k' p = p := tendsto_nhds_unique u2 (by
    simp only [Function.comp_def, e2]; exact l1'.comp g2)
  exact hLR tp tq (by rw [show Q (0, tp) = p from hp, show Q (1, tq) = q from hq, ← v1, v2])

end Glue2
end SB166

open Set Topology
set_option linter.all false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SB166
section Dim
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]

omit [FiniteDimensional ℝ E] in
theorem noinj (h2 : 1 < Module.finrank ℝ E) {f : E → ℝ} (hf : Continuous f) (hi : Function.Injective f) : False := by
  have key : ∀ x0 x1 x2, f x1 < f x0 → f x0 < f x2 → False := by
    intro x0 x1 x2 h1 h3
    have hc := isConnected_compl_singleton_of_one_lt_rank (Module.one_lt_rank_of_one_lt_finrank h2) x0
    have hI := hc.isPreconnected.intermediate_value (a := x1) (b := x2)
      (by rintro rfl; exact lt_irrefl _ h1) (by rintro rfl; exact lt_irrefl _ h3) hf.continuousOn
    obtain ⟨z, hz, hz'⟩ := hI ⟨h1.le, h3.le⟩
    exact hz (hi hz')
  obtain ⟨d, hd⟩ := exists_ne (0 : E)
  have e1 : f 0 ≠ f d := fun h => hd (hi h).symm
  have e2 : f d ≠ f ((2 : ℝ) • d) := fun h => hd (by
    have := hi h; rw [two_smul] at this; simpa using this)
  have e3 : f 0 ≠ f ((2 : ℝ) • d) := fun h => hd (by
    have := hi h; simpa using this.symm)
  rcases lt_or_gt_of_ne e1 with a | a <;> rcases lt_or_gt_of_ne e2 with b | b <;>
    rcases lt_or_gt_of_ne e3 with c | c
  · exact key _ _ _ a b
  · exact key _ _ _ a b
  · exact key _ _ _ c b
  · exact key _ _ _ c a
  · exact key _ _ _ a c
  · exact key _ _ _ b c
  · exact key _ _ _ b a
  · exact key _ _ _ b a

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

variable (E F) in
include E F in
theorem nodim (h2 : 1 < Module.finrank ℝ E) (h1 : Module.finrank ℝ F = 1)
    {N P : Type*} [TopologicalSpace N] [TopologicalSpace P] [ChartedSpace E N] [ChartedSpace F P]
    {U : Set N} (hU : IsOpen U) (hne : U.Nonempty) {j : N → P} (hj : ContinuousOn j U) (hji : InjOn j U) : False := by
  obtain ⟨p, hp⟩ := hne
  let e' := chartAt F (j p)
  have hO : IsOpen (U ∩ j ⁻¹' e'.source) := hj.isOpen_inter_preimage hU e'.open_source
  obtain ⟨r, hr, hb⟩ := chart_ball (E := E) hO ⟨hp, mem_chart_source F (j p)⟩
  let e := chartAt E p
  let u := OpenPartialHomeomorph.univBall (e p) r
  have hu : ∀ x, u x ∈ Metric.ball (e p) r := fun x => by
    have := u.map_source (x := x) (by rw [OpenPartialHomeomorph.univBall_source]; trivial)
    rwa [OpenPartialHomeomorph.univBall_target _ hr] at this
  have hu' : ∀ x, u x ∈ e.target ∧ e.symm (u x) ∈ U ∧ j (e.symm (u x)) ∈ e'.source := fun x =>
    hb (Metric.ball_subset_closedBall (hu x))
  have hL : Module.finrank ℝ F = Module.finrank ℝ ℝ := by rw [h1, Module.finrank_self]
  let L : F ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofFinrankEq hL
  refine noinj h2 (f := fun x => L (e' (j (e.symm (u x))))) ?_ ?_
  · refine L.continuous.comp ?_
    have c1 : Continuous u := OpenPartialHomeomorph.continuous_univBall _ _
    have c2 : Continuous fun x => e.symm (u x) := e.continuousOn_symm.comp_continuous c1 fun x => (hu' x).1
    have c3 : Continuous fun x => j (e.symm (u x)) := hj.comp_continuous c2 fun x => (hu' x).2.1
    exact e'.continuousOn.comp_continuous c3 fun x => (hu' x).2.2
  · intro x y hxy
    have a1 := e'.injOn (hu' x).2.2 (hu' y).2.2 (L.injective hxy)
    have a2 := hji (hu' x).2.1 (hu' y).2.1 a1
    have a3 := e.symm.injOn (hu' x).1 (hu' y).1 a2
    exact u.injOn (by rw [OpenPartialHomeomorph.univBall_source]; trivial)
      (by rw [OpenPartialHomeomorph.univBall_source]; trivial) a3

theorem clamp_range {N : Type*} [TopologicalSpace N] {f : ℝ → N} (hf : Continuous f)
    (h : ∀ s, f s = f (max 0 (min 1 s))) : IsCompact (range f) := by
  have : range f = f '' Icc 0 1 := by
    ext x; constructor
    · rintro ⟨s, rfl⟩
      exact ⟨_, ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, (h s).symm⟩
    · rintro ⟨s, -, rfl⟩; exact ⟨s, rfl⟩
  rw [this]; exact isCompact_Icc.image hf

variable (E) in
include E in
theorem square (h2 : 1 < Module.finrank ℝ E) {N : Type*} [TopologicalSpace N] [T2Space N] [ConnectedSpace N] [ChartedSpace E N]
    {V : Set N} (hV : IsOpen V) (hVne : V.Nonempty) (hW : (interior Vᶜ).Nonempty) :
    ∃ Q : C(ℝ × ℝ, N), (∀ s, Q (s, 0) ∈ interior Vᶜ) ∧ IsCompact (range fun s => Q (s, 0)) ∧
      (∀ s, Q (s, 1) ∉ interior Vᶜ) ∧ IsCompact (range fun t => Q (0, t)) ∧ IsCompact (range fun t => Q (1, t)) ∧
      ∀ t t', Q (0, t) ≠ Q (1, t') := by
  set W := interior Vᶜ with hWdef
  have hWV : ∀ x ∈ V, x ∉ W := fun x hx h => interior_subset h hx
  obtain ⟨p, hp⟩ : (frontier W).Nonempty := nonempty_frontier_iff.2 ⟨hW, fun h => by
    obtain ⟨x, hx⟩ := hVne; exact hWV x hx (h ▸ mem_univ x)⟩
  have hpW : p ∈ closure W := hp.1
  have hpV : p ∈ closure V := by
    have : p ∉ W := fun h => hp.2 (interior_maximal subset_rfl (isOpen_interior : IsOpen W) h)
    rw [hWdef, interior_compl] at this
    exact not_not.1 this
  let e := chartAt E p
  obtain ⟨r, hr, hb⟩ := chart_ball (E := E) isOpen_univ (mem_univ p)
  have hbt : Metric.ball (e p) r ⊆ e.target := fun x hx => (hb (Metric.ball_subset_closedBall hx)).1
  have hO : IsOpen (e.source ∩ e ⁻¹' Metric.ball (e p) r) := e.isOpen_inter_preimage Metric.isOpen_ball
  have hpO : p ∈ e.source ∩ e ⁻¹' Metric.ball (e p) r := ⟨mem_chart_source E p, Metric.mem_ball_self hr⟩
  obtain ⟨a', ⟨ha1, ha2⟩, ha3⟩ := mem_closure_iff.1 hpW _ hO hpO
  obtain ⟨b', ⟨hb1, hb2⟩, hb3⟩ := mem_closure_iff.1 hpV _ hO hpO
  have near : ∀ (S : Set N), IsOpen S → ∀ x ∈ e.source, e x ∈ Metric.ball (e p) r → x ∈ S →
      ∃ δ > 0, ∀ y ∈ Metric.ball (e x) δ, y ∈ Metric.ball (e p) r ∧ e.symm y ∈ S := by
    intro S hS x h1 h2 h3
    have h4 : IsOpen (Metric.ball (e p) r ∩ (e.target ∩ e.symm ⁻¹' S)) :=
      Metric.isOpen_ball.inter (e.isOpen_inter_preimage_symm hS)
    obtain ⟨δ, hδ, h5⟩ := Metric.isOpen_iff.1 h4 (e x) ⟨h2, e.map_source h1, by
      rw [mem_preimage, e.left_inv h1]; exact h3⟩
    exact ⟨δ, hδ, fun y hy => ⟨(h5 hy).1, (h5 hy).2.2⟩⟩
  obtain ⟨δ1, hδ1, hA⟩ := near W isOpen_interior a' ha1 ha2 ha3
  obtain ⟨δ2, hδ2, hB⟩ := near V hV b' hb1 hb2 hb3
  set a := e a'
  set b := e b'
  obtain ⟨u0, hu0⟩ : ∃ u0 : E, ∀ c : ℝ, c • (b - a) ≠ u0 := by
    by_contra h
    push Not at h
    exact absurd (finrank_le_one (b - a) h) (by omega)
  set ε := min δ1 δ2 / (2 * (‖u0‖ + 1)) with hε
  have hn := norm_nonneg u0
  have hε0 : 0 < ε := by positivity
  set u := ε • u0 with hu
  have hun : ‖u‖ < min δ1 δ2 := by
    rw [hu, norm_smul, Real.norm_eq_abs, abs_of_pos hε0, hε, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    have : 0 < min δ1 δ2 := lt_min hδ1 hδ2
    nlinarith
  let c : ℝ → ℝ := fun s => max 0 (min 1 s)
  have hc : Continuous c := by fun_prop
  have hc0 : ∀ s, 0 ≤ c s := fun s => le_max_left _ _
  have hc1 : ∀ s, c s ≤ 1 := fun s => max_le zero_le_one (min_le_left _ _)
  have hcc : ∀ s, c (max 0 (min 1 s)) = c s := fun s => by
    change c (c s) = c s
    simp only [c]
    rw [min_eq_right (hc1 s), max_eq_right (hc0 s)]
  have c00 : c 0 = 0 := by simp [c]
  have c11 : c 1 = 1 := by simp [c]
  have hsu : ∀ s, ‖c s • u‖ < min δ1 δ2 := fun s => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hc0 s)]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hc1 s)) hun
  have hAu : ∀ s, a + c s • u ∈ Metric.ball a δ1 := fun s => by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact (hsu s).trans_le (min_le_left _ _)
  have hBu : ∀ s, b + c s • u ∈ Metric.ball b δ2 := fun s => by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact (hsu s).trans_le (min_le_right _ _)
  let q : ℝ × ℝ → E := fun x => a + c x.2 • (b - a) + c x.1 • u
  have hq : Continuous q := by fun_prop
  have hqb : ∀ x, q x ∈ Metric.ball (e p) r := fun x => by
    have := (convex_ball (e p) r) (hA _ (hAu x.1)).1 (hB _ (hBu x.1)).1 (sub_nonneg.2 (hc1 x.2)) (hc0 x.2)
      (sub_add_cancel _ _)
    convert this using 1
    simp only [q]; module
  let Q : C(ℝ × ℝ, N) := ⟨fun x => e.symm (q x), e.continuousOn_symm.comp_continuous hq fun x => hbt (hqb x)⟩
  have hQ : ∀ x, Q x = e.symm (q x) := fun x => rfl
  refine ⟨Q, fun s => ?_, clamp_range (by fun_prop) fun s => ?_, fun s => ?_, clamp_range (by fun_prop) fun s => ?_,
    clamp_range (by fun_prop) fun s => ?_, fun t t' h => ?_⟩
  · rw [hQ]
    have : q (s, 0) = a + c s • u := by simp only [q, c00, zero_smul, add_zero]
    rw [this]; exact (hA _ (hAu s)).2
  · simp only [hQ, q, hcc]
  · rw [hQ]
    have : q (s, 1) = b + c s • u := by simp only [q, c11, one_smul, add_sub_cancel]
    rw [this]; exact hWV _ (hB _ (hBu s)).2
  · simp only [hQ, q, hcc]
  · simp only [hQ, q, hcc]
  · rw [hQ, hQ] at h
    have h3 := e.symm.injOn (hbt (hqb _)) (hbt (hqb _)) h
    simp only [q, c00, c11, zero_smul, one_smul, add_zero] at h3
    have h4 : (c t - c t') • (b - a) = ε • u0 := by
      rw [sub_smul, ← hu]
      have := add_left_cancel (h3.trans (add_assoc _ _ _))
      rw [this]; abel
    refine hu0 (ε⁻¹ * (c t - c t')) ?_
    rw [mul_smul, h4, smul_smul, inv_mul_cancel₀ hε0.ne', one_smul]

end Dim
end SB166

open Set Topology ScottishBook166
set_option linter.all false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SB166
section Core
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [ConnectedSpace M]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Nontrivial F]
variable {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace F N] [ConnectedSpace N]

variable (E F) in
include E F in
theorem core [SecondCountableTopology N] (g : C(N, ℝ)) (φ : (M ≃ₜ M) ≃* InvarianceGroup g) :
    Nonempty (M ≃ₜ N) ∨ (Module.finrank ℝ E = 1 ∧ Module.finrank ℝ F = 1 ∧ ¬ CompactSpace M) := by
  obtain ⟨c, hne, Ψ, hΨ⟩ := levels E F g φ
  have hE : 0 < Module.finrank ℝ E := Module.finrank_pos
  have hF : 0 < Module.finrank ℝ F := Module.finrank_pos
  by_cases hu : Lvl g c = univ
  · left
    exact ⟨Ψ.trans ((Homeomorph.setCongr hu).trans (Homeomorph.Set.univ N))⟩
  right
  have hV : IsOpen {x | g x ≠ c} := isOpen_ne_fun g.continuous continuous_const
  have hVc : Lvl g c = interior {x | g x ≠ c}ᶜ := by
    unfold Lvl; congr 1; ext x; simp
  have hVne : {x | g x ≠ c}.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    apply hu; rw [hVc, h, compl_empty, interior_univ]
  have hF1 : Module.finrank ℝ F = 1 := by
    by_contra hF1
    obtain ⟨Q, q1, q2, q3, q4, q5, q6⟩ := square F (by omega) hV hVne (hVc ▸ hne)
    rw [← hVc] at q1 q3
    obtain ⟨k, hk⟩ := noext F (lvl_open g c) Q q1 q2 q3 q4 q5 q6
    refine hk ⟨(φ ((Ψ.trans k).trans Ψ.symm)).1, fun w => ?_⟩
    obtain ⟨x, rfl⟩ := Ψ.surjective w
    rw [← hΨ]
    simp
  refine ⟨?_, hF1, ?_⟩
  · by_contra hE1
    refine nodim E F (by omega) hF1 (N := M) (P := N) isOpen_univ univ_nonempty
      (j := fun x => ((Ψ x : Lvl g c) : N)) (continuous_subtype_val.comp Ψ.continuous).continuousOn ?_
    exact (Subtype.val_injective.comp Ψ.injective).injOn
  · intro hM
    haveI : CompactSpace (Lvl g c) := Ψ.compactSpace
    have h1 : IsClosed (Lvl g c) := (isCompact_iff_compactSpace.2 this).isClosed
    rcases isClopen_iff.1 ⟨h1, lvl_open g c⟩ with h | h
    · exact hne.ne_empty h
    · exact hu h

/-- the constant function has the full homeomorphism group -/
def constE (X : Type*) [TopologicalSpace X] : InvarianceGroup (0 : C(X, ℝ)) ≃* (X ≃ₜ X) where
  toFun h := h.1
  invFun h := ⟨h, fun x => rfl⟩
  left_inv h := rfl
  right_inv h := rfl
  map_mul' a b := rfl

end Core
end SB166

open Set Topology
set_option linter.all false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SB166
section Arcs

def Arcy (X : Type*) [TopologicalSpace X] : Prop := ∀ q : X, ∃ δ : ℝ → X, IsOpenEmbedding δ ∧ δ 0 = q

variable {X : Type*} [TopologicalSpace X] [T2Space X]

theorem real_open {f : ℝ → ℝ} (hf : Continuous f) (hi : Function.Injective f) (x : ℝ) : 𝓝 (f x) ≤ (𝓝 x).map f := by
  intro U hU
  obtain ⟨ε, hε, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (Filter.mem_map.1 hU)
  rw [Real.closedBall_eq_Icc] at hb
  rcases hf.strictMono_of_inj hi with h | h
  · have h1 := intermediate_value_Icc (f := f) (by linarith : x - ε ≤ x + ε) hf.continuousOn
    refine Filter.mem_of_superset (Icc_mem_nhds (h (by linarith : x - ε < x)) (h (by linarith : x < x + ε))) ?_
    exact h1.trans (image_subset_iff.2 hb)
  · have h1 := intermediate_value_Icc' (f := f) (by linarith : x - ε ≤ x + ε) hf.continuousOn
    refine Filter.mem_of_superset (Icc_mem_nhds (h (by linarith : x < x + ε)) (h (by linarith : x - ε < x))) ?_
    exact h1.trans (image_subset_iff.2 hb)

theorem iota (x : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ ι : ℝ → ℝ, IsOpenEmbedding ι ∧ ι 0 = x ∧ range ι = Metric.ball x ε := by
  let u := OpenPartialHomeomorph.univBall x ε
  have hs : u.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hi : Function.Injective u := fun a b h => u.injOn (hs ▸ mem_univ a) (hs ▸ mem_univ b) h
  have hc : Continuous u := OpenPartialHomeomorph.continuous_univBall _ _
  refine ⟨u, .of_continuous_injective_isOpenMap hc hi (isOpenMap_iff_nhds_le.2 (real_open hc hi)),
    OpenPartialHomeomorph.univBall_apply_zero _ _, ?_⟩
  rw [← image_univ, ← hs, u.image_source_eq_target, OpenPartialHomeomorph.univBall_target _ hε]

theorem lift {δ f : ℝ → X} (hδ : IsOpenEmbedding δ) (hf : Continuous f) (h : range f ⊆ range δ) :
    ∃ ξ : ℝ → ℝ, Continuous ξ ∧ ∀ t, δ (ξ t) = f t := by
  choose ξ hξ using fun t => h ⟨t, rfl⟩
  refine ⟨ξ, hδ.isEmbedding.continuous_iff.2 ?_, hξ⟩
  have : δ ∘ ξ = f := funext hξ
  rwa [this]

theorem inj_open (hX : Arcy X) {f : ℝ → X} (hf : Continuous f) (hi : Function.Injective f) : IsOpenEmbedding f := by
  refine .of_continuous_injective_isOpenMap hf hi (isOpenMap_iff_nhds_le.2 fun x => ?_)
  obtain ⟨δ, hδ, hδ0⟩ := hX (f x)
  have hO : IsOpen (f ⁻¹' range δ) := hδ.isOpen_range.preimage hf
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hO x ⟨0, hδ0⟩
  obtain ⟨ι, hι, hι0, hιr⟩ := iota x hε
  obtain ⟨ξ, hξ, hξ'⟩ := lift hδ (hf.comp hι.continuous) (by
    rintro _ ⟨t, rfl⟩; exact hb (hιr ▸ mem_range_self t))
  have hξi : Function.Injective ξ := fun a b h => hι.injective (hi (by
    have := congrArg δ h; rwa [hξ', hξ'] at this))
  have e : f x = δ (ξ 0) := by rw [hξ']; simp [hι0]
  rw [e, ← hδ.map_nhds_eq]
  refine (Filter.map_mono (real_open hξ hξi 0)).trans ?_
  have : δ ∘ ξ = f ∘ ι := funext hξ'
  rw [Filter.map_map, this, ← Filter.map_map, ← hι0]
  exact Filter.map_mono hι.continuous.continuousAt

theorem arcy_open (hX : Arcy X) {U : Set X} (hU : IsOpen U) : Arcy U := by
  rintro ⟨q, hq⟩
  obtain ⟨δ, hδ, hδ0⟩ := hX q
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (hU.preimage hδ.continuous) 0 (by rwa [mem_preimage, hδ0])
  obtain ⟨ι, hι, hι0, hιr⟩ := iota 0 hε
  have h1 : ∀ t, δ (ι t) ∈ U := fun t => hb (hιr ▸ mem_range_self t)
  have h2 : IsOpenEmbedding (Subtype.val ∘ fun t => (⟨δ (ι t), h1 t⟩ : U)) := hδ.comp hι
  exact ⟨fun t => ⟨δ (ι t), h1 t⟩, IsOpenEmbedding.of_comp _ hU.isOpenEmbedding_subtypeVal h2,
    Subtype.ext (by simp [hι0, hδ0])⟩

theorem arc_flip {γ : ℝ → X} (h : IsOpenEmbedding γ) : IsOpenEmbedding (fun t => γ (-t)) :=
  h.comp (Homeomorph.neg ℝ).isOpenEmbedding

theorem range_flip (γ : ℝ → X) : range (fun t => γ (-t)) = range γ := by
  ext x; constructor
  · rintro ⟨t, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨t, rfl⟩; exact ⟨-t, by simp⟩

/-- if `δ a, δ b` are off the arc `γ` but `δ` meets `γ` in between, then `γ ⊆ δ` -/
theorem bdd_case {γ δ : ℝ → X} (hγ : IsOpenEmbedding γ) (hδ : IsOpenEmbedding δ) {a b t : ℝ}
    (ha : δ a ∉ range γ) (hb : δ b ∉ range γ) (hat : a < t) (htb : t < b) (ht : δ t ∈ range γ) :
    range γ ⊆ range δ := by
  have h1 : IsClosed (γ ⁻¹' (δ '' Icc a b)) := (isCompact_Icc.image hδ.continuous).isClosed.preimage hγ.continuous
  have h2 : IsOpen (γ ⁻¹' (δ '' Ioo a b)) := (hδ.isOpenMap _ isOpen_Ioo).preimage hγ.continuous
  have e : γ ⁻¹' (δ '' Icc a b) = γ ⁻¹' (δ '' Ioo a b) := by
    apply Subset.antisymm
    · rintro s ⟨u, hu, hus⟩
      refine ⟨u, ⟨lt_of_le_of_ne hu.1 ?_, lt_of_le_of_ne hu.2 ?_⟩, hus⟩
      · rintro rfl; exact ha ⟨s, hus.symm⟩
      · rintro rfl; exact hb ⟨s, hus.symm⟩
    · exact preimage_mono (image_mono Ioo_subset_Icc_self)
  obtain ⟨s, hs⟩ := ht
  rcases isClopen_iff.1 (⟨h1, e ▸ h2⟩ : IsClopen (γ ⁻¹' (δ '' Icc a b))) with h | h
  · exact absurd (h ▸ (show s ∈ γ ⁻¹' (δ '' Icc a b) from ⟨t, ⟨hat.le, htb.le⟩, hs.symm⟩)) (notMem_empty s)
  · rintro _ ⟨s, rfl⟩
    have : s ∈ γ ⁻¹' (δ '' Icc a b) := h ▸ mem_univ s
    obtain ⟨u, -, hu⟩ := this
    exact ⟨u, hu⟩

/-- an end of `γ` runs into `δ 0` from the left -/
theorem half {γ δ : ℝ → X} (hγ : IsOpenEmbedding γ) (hδ : IsOpenEmbedding δ) (h0 : δ 0 ∉ range γ) {t0 : ℝ}
    (ht0 : t0 < 0) (hO : ∀ t ∈ Ico t0 0, δ t ∈ range γ) :
    ∃ s0, γ s0 = δ t0 ∧ (γ ⁻¹' (δ '' Icc t0 0) = Ici s0 ∨ γ ⁻¹' (δ '' Icc t0 0) = Iic s0) := by
  obtain ⟨s0, hs0⟩ := hO t0 ⟨le_rfl, ht0⟩
  refine ⟨s0, hs0, ?_⟩
  choose! α hα using hO
  have hαc : ContinuousOn α (Ico t0 0) := by
    rw [hγ.isEmbedding.isInducing.continuousOn_iff]
    exact hδ.continuous.continuousOn.congr hα
  set P := γ ⁻¹' (δ '' Icc t0 0) with hP
  have hPα : ∀ I ⊆ Ico t0 0, IsPreconnected I → (α '' I).OrdConnected := fun I hI h =>
    (h.image _ (hαc.mono hI)).ordConnected
  have e1 : P = α '' Ico t0 0 := by
    ext s; constructor
    · rintro ⟨t, ht, hts⟩
      have h1 : t ∈ Ico t0 0 := ⟨ht.1, lt_of_le_of_ne ht.2 (by rintro rfl; exact h0 ⟨s, hts.symm⟩)⟩
      exact ⟨t, h1, hγ.injective (by rw [hα t h1, hts])⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, Ico_subset_Icc_self ht, (hα t ht).symm⟩
  have hs0' : α t0 = s0 := hγ.injective (by rw [hα t0 ⟨le_rfl, ht0⟩, hs0])
  have e2 : P \ {s0} = α '' Ioo t0 0 := by
    rw [e1]; ext s; constructor
    · rintro ⟨⟨t, ht, rfl⟩, hne⟩
      refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, ht.2⟩, rfl⟩
      rintro rfl; exact hne hs0'
    · rintro ⟨t, ht, rfl⟩
      refine ⟨⟨t, Ioo_subset_Ico_self ht, rfl⟩, fun h => ?_⟩
      have h1 : α t = α t0 := by rw [hs0']; exact h
      have h2 := congrArg γ h1
      rw [hα t (Ioo_subset_Ico_self ht), hα t0 ⟨le_rfl, ht0⟩] at h2
      exact ht.1.ne' (hδ.injective h2)
  have o1 : P.OrdConnected := e1 ▸ hPα _ subset_rfl isPreconnected_Ico
  have o2 : (P \ {s0}).OrdConnected := e2 ▸ hPα _ Ioo_subset_Ico_self isPreconnected_Ioo
  have hs0P : s0 ∈ P := ⟨t0, ⟨le_rfl, ht0.le⟩, hs0.symm⟩
  have hPcl : IsClosed P := (isCompact_Icc.image hδ.continuous).isClosed.preimage hγ.continuous
  have hnb : ¬ (BddAbove P ∧ BddBelow P) := by
    rintro ⟨⟨B, hB⟩, ⟨A, hA⟩⟩
    have hPc : IsCompact P := isCompact_Icc.of_isClosed_subset hPcl fun x hx => ⟨hA hx, hB hx⟩
    have h1 : IsClosed (δ ⁻¹' (γ '' P)) := (hPc.image hγ.continuous).isClosed.preimage hδ.continuous
    have h2 : Ico t0 0 ⊆ δ ⁻¹' (γ '' P) := fun t ht =>
      ⟨α t, by rw [e1]; exact ⟨t, ht, rfl⟩, hα t ht⟩
    have h3 := h1.closure_subset_iff.2 h2
    rw [closure_Ico ht0.ne] at h3
    obtain ⟨s, -, hs⟩ := h3 ⟨ht0.le, le_rfl⟩
    exact h0 ⟨s, hs⟩
  by_cases hub : BddAbove P
  · right
    have hlb : ¬ BddBelow P := fun h => hnb ⟨hub, h⟩
    rw [not_bddBelow_iff] at hlb
    apply Subset.antisymm
    · intro s hs
      by_contra h
      rw [mem_Iic, not_le] at h
      obtain ⟨y, hy, hy'⟩ := hlb s0
      exact (o2.out ⟨hy, hy'.ne⟩ ⟨hs, h.ne'⟩ ⟨hy'.le, h.le⟩).2 rfl
    · intro s hs
      obtain ⟨y, hy, hy'⟩ := hlb s
      exact o1.out hy hs0P ⟨hy'.le, hs⟩
  · left
    rw [not_bddAbove_iff] at hub
    apply Subset.antisymm
    · intro s hs
      by_contra h
      rw [mem_Ici, not_le] at h
      obtain ⟨y, hy, hy'⟩ := hub s0
      exact (o2.out ⟨hs, h.ne⟩ ⟨hy, hy'.ne'⟩ ⟨h.le, hy'.le⟩).2 rfl
    · intro s hs
      obtain ⟨y, hy, hy'⟩ := hub s
      exact o1.out hs0P hy ⟨hs, hy'.le⟩

theorem glue_arc (hX : Arcy X) {γ δ : ℝ → X} (hγ : IsOpenEmbedding γ) (hδ : IsOpenEmbedding δ) (h0 : δ 0 ∉ range γ)
    {t0 s0 ε : ℝ} (ht0 : t0 < 0) (hs0 : γ s0 = δ t0) (hP : γ ⁻¹' (δ '' Icc t0 0) = Ici s0) (hε : 0 < ε)
    (hr : ∀ t ∈ Ioo 0 ε, δ t ∉ range γ) :
    ∃ γ' : ℝ → X, IsOpenEmbedding γ' ∧ range γ ⊆ range γ' ∧ δ 0 ∈ range γ' := by
  set L := ε - t0 with hL
  have hL0 : 0 < L := by linarith
  let κ : ℝ → ℝ := fun s => t0 + L * ((s - s0) / (1 + |s - s0|))
  have hκ : Continuous κ := by
    refine continuous_const.add (continuous_const.mul (Continuous.div (by fun_prop) (by fun_prop) fun s => ?_))
    positivity
  have κ1 : ∀ s, s0 ≤ s → κ s = ε - L / (1 + (s - s0)) := fun s hs => by
    have : 1 + (s - s0) ≠ 0 := by linarith
    simp only [κ, abs_of_nonneg (sub_nonneg.2 hs)]
    field_simp; rw [hL]; ring
  have κr : ∀ s, s0 ≤ s → κ s ∈ Ico t0 ε := fun s hs => by
    have h1 : 0 < 1 + (s - s0) := by linarith
    rw [κ1 s hs]
    constructor
    · have : L / (1 + (s - s0)) ≤ L := div_le_self hL0.le (by linarith)
      linarith
    · have : 0 < L / (1 + (s - s0)) := by positivity
      linarith
  have κi : ∀ s s', s0 ≤ s → s0 ≤ s' → κ s = κ s' → s = s' := fun s s' h h' he => by
    have h1 : 0 < 1 + (s - s0) := by linarith
    have h2 : 0 < 1 + (s' - s0) := by linarith
    rw [κ1 s h, κ1 s' h'] at he
    have h3 : L / (1 + (s - s0)) = L / (1 + (s' - s0)) := by linarith
    rw [div_eq_div_iff h1.ne' h2.ne'] at h3
    have := mul_left_cancel₀ hL0.ne' h3
    linarith
  have κs : ∀ t ∈ Ico t0 ε, ∃ s, s0 ≤ s ∧ κ s = t := fun t ht => by
    have h1 : 0 < ε - t := by linarith [ht.2]
    have h2 : 0 ≤ (t - t0) / (ε - t) := div_nonneg (by linarith [ht.1]) h1.le
    refine ⟨s0 + (t - t0) / (ε - t), by linarith, ?_⟩
    rw [κ1 _ (by linarith), add_sub_cancel_left]
    have h3 : 1 + (t - t0) / (ε - t) = L / (ε - t) := by rw [hL]; field_simp; ring
    rw [h3]; field_simp; ring
  have κ0 : κ s0 = t0 := by simp [κ]
  classical
  let γ' : ℝ → X := fun s => if s ≤ s0 then γ s else δ (κ s)
  have g1 : ∀ s ≤ s0, γ' s = γ s := fun s hs => if_pos hs
  have g2 : ∀ s, s0 ≤ s → γ' s = δ (κ s) := fun s hs => by
    rcases eq_or_lt_of_le hs with rfl | h
    · rw [g1 _ le_rfl, κ0, hs0]
    · exact if_neg (not_le.2 h)
  have hc : Continuous γ' := Continuous.if_le hγ.continuous (hδ.continuous.comp hκ) continuous_id continuous_const
    (by rintro x rfl; simp only [Function.comp, κ0, hs0])
  have dj : ∀ s s', s < s0 → s0 ≤ s' → γ s ≠ δ (κ s') := by
    intro s s' h h' he
    have h1 := κr s' h'
    rcases le_or_gt (κ s') 0 with h2 | h2
    · have : s ∈ γ ⁻¹' (δ '' Icc t0 0) := ⟨κ s', ⟨h1.1, h2⟩, he.symm⟩
      rw [hP] at this
      exact absurd h (not_lt.2 this)
    · exact hr _ ⟨h2, h1.2⟩ ⟨s, he⟩
  have hi : Function.Injective γ' := by
    intro s s' he
    rcases lt_or_ge s s0 with h | h <;> rcases lt_or_ge s' s0 with h' | h'
    · rw [g1 s h.le, g1 s' h'.le] at he; exact hγ.injective he
    · rw [g1 s h.le, g2 s' h'] at he; exact absurd he (dj _ _ h h')
    · rw [g2 s h, g1 s' h'.le] at he; exact absurd he.symm (dj _ _ h' h)
    · rw [g2 s h, g2 s' h'] at he; exact κi _ _ h h' (hδ.injective he)
  have hrg : ∀ t ∈ Ico t0 ε, δ t ∈ range γ' := fun t ht => by
    obtain ⟨s, h, hs⟩ := κs t ht
    exact ⟨s, by rw [g2 s h, hs]⟩
  refine ⟨γ', inj_open hX hc hi, ?_, hrg 0 ⟨ht0.le, hε⟩⟩
  rintro _ ⟨s, rfl⟩
  rcases le_total s s0 with h | h
  · exact ⟨s, g1 s h⟩
  · have : s ∈ γ ⁻¹' (δ '' Icc t0 0) := by rw [hP]; exact h
    obtain ⟨t, ht, hts⟩ := this
    rw [← hts]; exact hrg t ⟨ht.1, by linarith [ht.2]⟩

theorem ext1 [ConnectedSpace X] (hX : Arcy X) (hnc : ¬ CompactSpace X) {γ δ : ℝ → X} (hγ : IsOpenEmbedding γ)
    (hδ : IsOpenEmbedding δ) (h0 : δ 0 ∉ range γ) {t0 s0 : ℝ} (ht0 : t0 < 0) (hs0 : γ s0 = δ t0)
    (hP : γ ⁻¹' (δ '' Icc t0 0) = Ici s0) :
    ∃ γ' : ℝ → X, IsOpenEmbedding γ' ∧ range γ ⊆ range γ' ∧ δ 0 ∈ range γ' := by
  by_cases hr : ∃ ε > 0, ∀ t ∈ Ioo 0 ε, δ t ∉ range γ
  · obtain ⟨ε, hε, hr⟩ := hr
    exact glue_arc hX hγ hδ h0 ht0 hs0 hP hε hr
  push Not at hr
  obtain ⟨t1, ht1, ht1'⟩ := hr 1 one_pos
  by_cases hf : ∀ t ∈ Ioc 0 t1, δ t ∈ range γ
  swap
  · push Not at hf
    obtain ⟨b, hb, hb'⟩ := hf
    obtain ⟨t, ht, ht'⟩ := hr b hb.1
    exact ⟨δ, hδ, bdd_case hγ hδ h0 hb' ht.1 ht.2 ht', ⟨0, rfl⟩⟩
  exfalso
  obtain ⟨s1, hs1, hP1⟩ := half (δ := fun t => δ (-t)) hγ (arc_flip hδ) (by simpa using h0) (t0 := -t1)
    (by linarith [ht1.1]) (fun t ht => hf _ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  have e : (fun t => δ (-t)) '' Icc (-t1) 0 = δ '' Icc 0 t1 := by
    ext x; constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simp⟩
  rw [e] at hP1
  have hP1' : γ ⁻¹' (δ '' Icc 0 t1) = Iic s1 := by
    rcases hP1 with h | h
    · exfalso
      have m1 : max s0 s1 ∈ γ ⁻¹' (δ '' Icc t0 0) := by rw [hP]; exact mem_Ici.2 (le_max_left s0 s1)
      have m2 : max s0 s1 ∈ γ ⁻¹' (δ '' Icc 0 t1) := by rw [h]; exact mem_Ici.2 (le_max_right s0 s1)
      obtain ⟨u, hu, hu'⟩ := m1
      obtain ⟨v, hv, hv'⟩ := m2
      have := hδ.injective (hu'.trans hv'.symm)
      have hu0 : u = 0 := le_antisymm hu.2 (this ▸ hv.1)
      exact h0 ⟨_, by rw [← hu', hu0]⟩
    · exact h
  set C : Set X := γ '' Icc s1 s0 ∪ δ '' Icc t0 t1 with hC
  have hCc : IsCompact C := (isCompact_Icc.image hγ.continuous).union (isCompact_Icc.image hδ.continuous)
  have hCe : C = range γ ∪ δ '' Ioo t0 t1 := by
    apply Subset.antisymm
    · rintro x (⟨s, -, rfl⟩ | ⟨t, ht, rfl⟩)
      · exact Or.inl ⟨s, rfl⟩
      · rcases eq_or_lt_of_le ht.1 with rfl | h1
        · exact Or.inl ⟨s0, hs0⟩
        · rcases eq_or_lt_of_le ht.2 with rfl | h2
          · exact Or.inl ht1'
          · exact Or.inr ⟨t, ⟨h1, h2⟩, rfl⟩
    · rintro x (⟨s, rfl⟩ | ⟨t, ht, rfl⟩)
      · by_cases h1 : s0 ≤ s
        · have : s ∈ γ ⁻¹' (δ '' Icc t0 0) := by rw [hP]; exact h1
          obtain ⟨t, ht, hts⟩ := this
          exact Or.inr ⟨t, ⟨ht.1, ht.2.trans ht1.1.le⟩, hts⟩
        · by_cases h2 : s ≤ s1
          · have : s ∈ γ ⁻¹' (δ '' Icc 0 t1) := by rw [hP1']; exact h2
            obtain ⟨t, ht, hts⟩ := this
            exact Or.inr ⟨t, ⟨ht0.le.trans ht.1, ht.2⟩, hts⟩
          · push Not at h1 h2
            exact Or.inl ⟨s, ⟨h2.le, h1.le⟩, rfl⟩
      · exact Or.inr ⟨t, Ioo_subset_Icc_self ht, rfl⟩
  have hCo : IsOpen C := by rw [hCe]; exact hγ.isOpen_range.union (hδ.isOpenMap _ isOpen_Ioo)
  rcases isClopen_iff.1 (⟨hCc.isClosed, hCo⟩ : IsClopen C) with h | h
  · have : γ 0 ∈ C := by rw [hCe]; exact Or.inl ⟨0, rfl⟩
    rw [h] at this; exact this
  · exact hnc ⟨h ▸ hCc⟩

theorem ext2 [ConnectedSpace X] (hX : Arcy X) (hnc : ¬ CompactSpace X) {γ δ : ℝ → X} (hγ : IsOpenEmbedding γ)
    (hδ : IsOpenEmbedding δ) (h0 : δ 0 ∉ range γ) (hacc : ∀ ε > 0, ∃ t ∈ Ioo (-ε) 0, δ t ∈ range γ) :
    ∃ γ' : ℝ → X, IsOpenEmbedding γ' ∧ range γ ⊆ range γ' ∧ δ 0 ∈ range γ' := by
  obtain ⟨t0, ht0, ht0'⟩ := hacc 1 one_pos
  by_cases hf : ∀ t ∈ Ico t0 0, δ t ∈ range γ
  swap
  · push Not at hf
    obtain ⟨b, hb, hb'⟩ := hf
    obtain ⟨t, ht, ht'⟩ := hacc (-b) (by linarith [hb.2])
    rw [neg_neg] at ht
    exact ⟨δ, hδ, bdd_case hγ hδ hb' h0 ht.1 ht.2 ht', ⟨0, rfl⟩⟩
  obtain ⟨s0, hs0, h | h⟩ := half hγ hδ h0 ht0.2 hf
  · exact ext1 hX hnc hγ hδ h0 ht0.2 hs0 h
  · obtain ⟨γ', h1, h2, h3⟩ := ext1 hX hnc (arc_flip hγ) hδ (by rwa [range_flip]) ht0.2 (s0 := -s0)
      (by simpa using hs0) (by
        ext s
        have := Set.ext_iff.1 h (-s)
        simp only [mem_preimage, mem_Iic, mem_Ici] at this ⊢
        rw [this, neg_le])
    rw [range_flip] at h2
    exact ⟨γ', h1, h2, h3⟩

/-- an arc can be prolonged through any boundary point -/
theorem arc_extend [ConnectedSpace X] (hX : Arcy X) (hnc : ¬ CompactSpace X) {γ : ℝ → X} (hγ : IsOpenEmbedding γ)
    {q : X} (hq : q ∈ closure (range γ)) (hq' : q ∉ range γ) :
    ∃ γ' : ℝ → X, IsOpenEmbedding γ' ∧ range γ ⊆ range γ' ∧ q ∈ range γ' := by
  obtain ⟨δ, hδ, rfl⟩ := hX q
  have hacc : ∀ ε > 0, ∃ t ∈ Ioo (-ε) ε, δ t ∈ range γ := fun ε hε => by
    obtain ⟨x, ⟨t, ht, rfl⟩, hx⟩ := mem_closure_iff.1 hq _ (hδ.isOpenMap _ (isOpen_Ioo (a := -ε) (b := ε)))
      ⟨0, ⟨by linarith, hε⟩, rfl⟩
    exact ⟨t, ht, hx⟩
  by_cases h : ∀ ε > 0, ∃ t ∈ Ioo (-ε) 0, δ t ∈ range γ
  · exact ext2 hX hnc hγ hδ hq' h
  · push Not at h
    obtain ⟨ε, hε, h⟩ := h
    have := ext2 hX hnc hγ (arc_flip hδ) (by simpa using hq') (fun ε' hε' => by
      obtain ⟨t, ht, ht'⟩ := hacc (min ε ε') (lt_min hε hε')
      have h1 : ¬ t < 0 := fun h1 => h t ⟨by linarith [ht.1, min_le_left ε ε'], h1⟩ ht'
      have h2 : t ≠ 0 := by rintro rfl; exact hq' ht'
      have h3 : 0 < t := lt_of_le_of_ne (not_lt.1 h1) h2.symm
      exact ⟨-t, ⟨by linarith [ht.2, min_le_right ε ε'], by linarith⟩, by simpa using ht'⟩)
    simpa using this

end Arcs
end SB166

open Set Topology
set_option linter.all false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SB166
section Chain
variable {X : Type*} [TopologicalSpace X] [T2Space X]

theorem step1 {g ω : ℝ → X} (hω : IsOpenEmbedding ω) {θ : ℝ → ℝ} (hθc : Continuous θ)
    (hθ : StrictMono θ) (hg : ∀ t, ω (θ t) = g t) {K : Set X} (hK : IsCompact K) (hKω : K ⊆ range ω) {r : ℝ} (hr : 0 ≤ r) :
    ∃ θ' : ℝ → ℝ, Continuous θ' ∧ StrictMono θ' ∧ (∀ t ∈ Icc (-r) r, ω (θ' t) = g t) ∧
      K ⊆ (fun t => ω (θ' t)) '' Icc (-(r + 1)) (r + 1) := by
  have hK' : IsCompact (ω ⁻¹' K) := by
    rw [hω.isEmbedding.isCompact_iff, image_preimage_eq_of_subset hKω]; exact hK
  obtain ⟨R, hR⟩ := hK'.isBounded.subset_closedBall 0
  rw [Real.closedBall_eq_Icc] at hR
  set A := |R| + |θ r| + |θ (-r)| + 1 with hA
  have hA0 : 0 < A := by positivity
  let cl : ℝ → ℝ := fun t => max (-r) (min r t)
  have hcl : Continuous cl := by fun_prop
  have cl1 : ∀ t ∈ Icc (-r) r, cl t = t := fun t ht => by
    simp only [cl]; rw [min_eq_right ht.2, max_eq_right ht.1]
  have clm : ∀ x y, x ≤ y → cl x ≤ cl y ∧ x - cl x ≤ y - cl y := by
    intro x y h
    refine ⟨max_le_max le_rfl (min_le_min le_rfl h), ?_⟩
    simp only [cl]
    rcases min_cases r x with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases min_cases r y with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
      rcases max_cases (-r) (min r x) with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;>
      rcases max_cases (-r) (min r y) with ⟨d1, d2⟩ | ⟨d1, d2⟩ <;> rw [c1, d1] <;> linarith
  let θ' : ℝ → ℝ := fun t => θ (cl t) + A * (t - cl t)
  have hc' : Continuous θ' := (hθc.comp hcl).add (continuous_const.mul (continuous_id.sub hcl))
  have e1 : θ' (r + 1) = θ r + A := by
    have : cl (r + 1) = r := by
      simp only [cl]; rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    simp only [θ', this]; ring
  have e2 : θ' (-(r + 1)) = θ (-r) - A := by
    have : cl (-(r + 1)) = -r := by
      simp only [cl]; rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    simp only [θ', this]; ring
  refine ⟨θ', hc', ?_, fun t ht => ?_, fun x hx => ?_⟩
  · intro x y hxy
    obtain ⟨h1, h2⟩ := clm x y hxy.le
    rcases eq_or_lt_of_le h1 with h | h
    · simp only [θ', h]
      have : x - cl y < y - cl y := by linarith
      have := mul_lt_mul_of_pos_left this hA0
      linarith
    · have h3 := hθ h
      have h4 := mul_le_mul_of_nonneg_left h2 hA0.le
      simp only [θ']; linarith
  · simp only [θ', cl1 t ht, sub_self, mul_zero, add_zero, hg]
  · obtain ⟨u, rfl⟩ := hKω hx
    have hu := hR hx
    have h1 := intermediate_value_Icc (f := θ') (by linarith : -(r + 1) ≤ r + 1) hc'.continuousOn
    rw [e1, e2] at h1
    obtain ⟨t, ht, htu⟩ := h1 (show u ∈ Icc (θ (-r) - A) (θ r + A) by
      have a1 := le_abs_self R
      have a2 := neg_abs_le (θ r)
      have a3 := le_abs_self (θ (-r))
      have a4 := abs_nonneg (θ r)
      have a5 := abs_nonneg (θ (-r))
      constructor <;> [linarith [hu.1]; linarith [hu.2]])
    exact ⟨t, ht, by simp only [htu]⟩

theorem step2 (hX : Arcy X) {g ω : ℝ → X} (hg : IsOpenEmbedding g) (hω : IsOpenEmbedding ω) (h : range g ⊆ range ω)
    {K : Set X} (hK : IsCompact K) (hKω : K ⊆ range ω) {r : ℝ} (hr : 0 ≤ r) :
    ∃ g' : ℝ → X, (IsOpenEmbedding g' ∧ range g' ⊆ range ω) ∧ (∀ t ∈ Icc (-r) r, g' t = g t) ∧
      K ⊆ g' '' Icc (-(r + 1)) (r + 1) := by
  obtain ⟨θ, h1, h2⟩ := lift hω hg.continuous h
  have h3 : Function.Injective θ := fun a b e => hg.injective (by rw [← h2, ← h2, e])
  rcases h1.strictMono_of_inj h3 with h4 | h4
  · obtain ⟨θ', a1, a2, a3, a4⟩ := step1 hω h1 h4 h2 hK hKω hr
    refine ⟨fun t => ω (θ' t), ⟨inj_open hX (hω.continuous.comp a1) (hω.injective.comp a2.injective), ?_⟩, a3, a4⟩
    rintro _ ⟨t, rfl⟩; exact ⟨_, rfl⟩
  · obtain ⟨θ', a1, a2, a3, a4⟩ := step1 (g := g) (ω := fun t => ω (-t)) (θ := fun t => - θ t) (arc_flip hω) h1.neg
      (fun a b hab => neg_lt_neg (h4 hab)) (fun t => by simp [h2]) hK (by rwa [range_flip]) hr
    refine ⟨fun t => ω (- θ' t), ⟨inj_open hX (hω.continuous.comp a1.neg)
      (hω.injective.comp (neg_injective.comp a2.injective)), ?_⟩, a3, a4⟩
    rintro _ ⟨t, rfl⟩; exact ⟨_, rfl⟩

theorem seq_arc (hX : Arcy X) (ω : ℕ → ℝ → X) (hω : ∀ n, IsOpenEmbedding (ω n)) (hm : Monotone fun n => range (ω n)) :
    ∃ γ : ℝ → X, IsOpenEmbedding γ ∧ range γ = ⋃ n, range (ω n) := by
  let K : ℕ → Set X := fun n => ⋃ i ∈ Finset.range (n + 1), ω i '' Icc (-(n : ℝ)) n
  have hK : ∀ n, IsCompact (K n) := fun n =>
    (Finset.range (n + 1)).isCompact_biUnion fun i _ => isCompact_Icc.image (hω i).continuous
  have hKω : ∀ n, K n ⊆ range (ω n) := fun n x hx => by
    simp only [K, mem_iUnion] at hx
    obtain ⟨i, hi, t, -, rfl⟩ := hx
    exact hm (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) ⟨t, rfl⟩
  have step : ∀ (n : ℕ) (g : ℝ → X), ∃ g' : ℝ → X, (IsOpenEmbedding g ∧ range g ⊆ range (ω n)) →
      (IsOpenEmbedding g' ∧ range g' ⊆ range (ω (n + 1))) ∧ (∀ t ∈ Icc (-(n : ℝ)) n, g' t = g t) ∧
      K (n + 1) ⊆ g' '' Icc (-((n : ℝ) + 1)) (n + 1) := by
    intro n g
    by_cases h : IsOpenEmbedding g ∧ range g ⊆ range (ω n)
    · obtain ⟨g', h'⟩ := step2 hX h.1 (hω (n + 1)) (h.2.trans (hm (Nat.le_succ n))) (hK (n + 1)) (hKω (n + 1))
        (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      exact ⟨g', fun _ => h'⟩
    · exact ⟨g, fun h' => absurd h' h⟩
  choose G hG using step
  let a : ℕ → ℝ → X := fun n => Nat.rec (ω 0) (fun n g => G n g) n
  have ha : ∀ n, a (n + 1) = G n (a n) := fun n => rfl
  have hI : ∀ n, IsOpenEmbedding (a n) ∧ range (a n) ⊆ range (ω n) := by
    intro n
    induction n with
    | zero => exact ⟨hω 0, subset_rfl⟩
    | succ n ih => rw [ha]; exact (hG n _ ih).1
  have hag : ∀ m n : ℕ, m ≤ n → ∀ t ∈ Icc (-(m : ℝ)) m, a n t = a m t := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => intro t _; rfl
    | succ n hn ih =>
      intro t ht
      have hn' : (m : ℝ) ≤ n := by exact_mod_cast hn
      rw [ha, (hG n _ (hI n)).2.1 t ⟨by linarith [ht.1], by linarith [ht.2]⟩, ih t ht]
  let γ : ℝ → X := fun t => a ⌈|t|⌉₊ t
  have hγ : ∀ (n : ℕ) (t : ℝ), |t| ≤ n → γ t = a n t := fun n t ht => by
    refine (hag _ n (Nat.ceil_le.2 ht) t ?_).symm
    exact abs_le.1 (Nat.le_ceil _)
  have hc : Continuous γ := by
    rw [continuous_iff_continuousAt]
    intro t
    obtain ⟨n, hn⟩ := exists_nat_gt (|t|)
    refine (hI n).1.continuous.continuousAt.congr ?_
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hn] with s hs
    exact (hγ n s (le_of_lt hs)).symm
  have hi : Function.Injective γ := by
    intro s t h
    obtain ⟨n, hn⟩ := exists_nat_ge (max |s| |t|)
    rw [hγ n s ((le_max_left _ _).trans hn), hγ n t ((le_max_right _ _).trans hn)] at h
    exact (hI n).1.injective h
  refine ⟨γ, inj_open hX hc hi, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact mem_iUnion.2 ⟨_, (hI _).2 ⟨t, rfl⟩⟩
  · intro x hx
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨n, hn⟩ := exists_nat_ge (max |s| i)
    have h1 : |s| ≤ (n : ℝ) := (le_max_left _ _).trans hn
    have h2 : i ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
    have h3 : ω i s ∈ K (n + 1) := by
      simp only [K, mem_iUnion]
      refine ⟨i, Finset.mem_range.2 (by omega), s, ?_, rfl⟩
      have := abs_le.1 h1
      push_cast; constructor <;> linarith [this.1, this.2]
    obtain ⟨t, ht, hts⟩ := (hG n _ (hI n)).2.2 h3
    refine ⟨t, ?_⟩
    rw [hγ (n + 1) t (by push_cast; exact abs_le.2 ht), ha]; exact hts

/-- classification of connected non-compact one-manifolds -/
theorem line [SecondCountableTopology X] [ConnectedSpace X] (hX : Arcy X) (hnc : ¬ CompactSpace X) :
    Nonempty (ℝ ≃ₜ X) := by
  let S : Set (Set X) := {U | ∃ γ : ℝ → X, IsOpenEmbedding γ ∧ range γ = U}
  obtain ⟨U, hU⟩ := zorn_subset S (by
    intro c hcS hc
    by_cases hne : c.Nonempty
    swap
    · obtain ⟨x⟩ := (inferInstance : Nonempty X)
      obtain ⟨δ, hδ, -⟩ := hX x
      rw [not_nonempty_iff_eq_empty] at hne
      exact ⟨_, ⟨δ, hδ, rfl⟩, by simp [hne]⟩
    obtain ⟨T, hTc, hTs, hTe⟩ := TopologicalSpace.isOpen_sUnion_countable c (fun s hs => by
      obtain ⟨γ, hγ, rfl⟩ := hcS hs; exact hγ.isOpen_range)
    have hTne : T.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      obtain ⟨s, hs⟩ := hne
      obtain ⟨γ, hγ, rfl⟩ := hcS hs
      have : γ 0 ∈ ⋃₀ T := by rw [hTe]; exact ⟨_, hs, ⟨0, rfl⟩⟩
      rw [h, sUnion_empty] at this; exact this
    obtain ⟨e, he⟩ := hTc.exists_eq_range hTne
    have hV : ∀ n, (⋃ i ≤ n, e i) ∈ c := by
      intro n
      induction n with
      | zero =>
        have : (⋃ i ≤ 0, e i) = e 0 := by simp
        rw [this]; exact hTs (he ▸ mem_range_self 0)
      | succ n ih =>
        have h1 : (⋃ i ≤ n + 1, e i) = (⋃ i ≤ n, e i) ∪ e (n + 1) := by
          ext x; simp only [mem_iUnion, mem_union, exists_prop]
          constructor
          · rintro ⟨i, hi, hx⟩
            rcases Nat.le_succ_iff.1 hi with h | rfl
            · exact Or.inl ⟨i, h, hx⟩
            · exact Or.inr hx
          · rintro (⟨i, hi, hx⟩ | hx)
            · exact ⟨i, by omega, hx⟩
            · exact ⟨n + 1, le_rfl, hx⟩
        have h2 : e (n + 1) ∈ c := hTs (he ▸ mem_range_self _)
        rw [h1]
        rcases hc.total ih h2 with h | h
        · rwa [union_eq_self_of_subset_left h]
        · rwa [union_eq_self_of_subset_right h]
    choose ω hω hωr using fun n => hcS (hV n)
    obtain ⟨γ, hγ, hγr⟩ := seq_arc hX ω hω (fun m n hmn => by
      simp only [hωr]
      exact iUnion₂_subset fun i hi => subset_iUnion₂_of_subset i (hi.trans hmn) subset_rfl)
    refine ⟨_, ⟨γ, hγ, rfl⟩, fun s hs => ?_⟩
    have h1 : s ⊆ ⋃₀ T := hTe ▸ subset_sUnion_of_mem hs
    refine h1.trans ?_
    rintro x ⟨t, ht, hx⟩
    rw [he] at ht
    obtain ⟨n, rfl⟩ := ht
    rw [hγr]
    refine mem_iUnion.2 ⟨n, ?_⟩
    rw [hωr]
    exact mem_iUnion₂.2 ⟨n, le_rfl, hx⟩)
  obtain ⟨γ, hγ, hγU⟩ := hU.prop
  have hcl : IsClosed (range γ) := by
    rw [← closure_subset_iff_isClosed]
    intro q hq
    by_contra hq'
    obtain ⟨γ', h1, h2, h3⟩ := arc_extend hX hnc hγ hq hq'
    have := hU.le_of_ge (y := range γ') ⟨γ', h1, rfl⟩ (hγU ▸ h2)
    exact hq' (hγU ▸ this h3)
  have hun : range γ = univ := by
    rcases isClopen_iff.1 ⟨hcl, hγ.isOpen_range⟩ with h | h
    · exact absurd h (range_nonempty γ).ne_empty
    · exact h
  exact ⟨(Equiv.ofBijective γ ⟨hγ.injective, range_eq_univ.1 hun⟩).toHomeomorphOfContinuousOpen hγ.continuous hγ.isOpenMap⟩

end Chain
end SB166

open Set Topology ScottishBook166
set_option linter.all false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SB166
section OneDim

theorem arcy_of_charted (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (h1 : Module.finrank ℝ F = 1) (N : Type*) [TopologicalSpace N] [ChartedSpace F N] : Arcy N := by
  intro q
  obtain ⟨r, hr, hb⟩ := chart_ball (E := F) isOpen_univ (mem_univ q)
  have hL : Module.finrank ℝ ℝ = Module.finrank ℝ F := by rw [h1, Module.finrank_self]
  let L : ℝ ≃L[ℝ] F := ContinuousLinearEquiv.ofFinrankEq hL
  let e := chartAt F q
  let u := OpenPartialHomeomorph.univBall (e q) r
  have hu : ∀ x, u x ∈ e.target := fun x => by
    have := u.map_source (x := x) (by rw [OpenPartialHomeomorph.univBall_source]; trivial)
    rw [OpenPartialHomeomorph.univBall_target _ hr] at this
    exact (hb (Metric.ball_subset_closedBall this)).1
  let Φ : OpenPartialHomeomorph ℝ N := (L.toHomeomorph.toOpenPartialHomeomorph.trans u).trans e.symm
  have hs : Φ.source = univ := by
    ext x
    simp only [Φ, OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage, mem_univ, iff_true]
    refine ⟨⟨trivial, ?_⟩, hu _⟩
    rw [OpenPartialHomeomorph.univBall_source]; trivial
  refine ⟨Φ, Φ.isOpenEmbedding hs, ?_⟩
  change e.symm (u (L 0)) = q
  rw [map_zero, OpenPartialHomeomorph.univBall_apply_zero]
  exact e.left_inv (mem_chart_source F q)

theorem ctbl_const {D : ℝ → ℝ} (hD : Continuous D) (hc : (range D).Countable) (x y : ℝ) : D x = D y := by
  have key : ∀ x y, ¬ D x < D y := by
    intro x y h
    have h1 : Icc (D x) (D y) ⊆ range D :=
      (isPreconnected_range hD).ordConnected.out ⟨x, rfl⟩ ⟨y, rfl⟩
    have h3 := (hc.mono h1).measure_zero MeasureTheory.volume
    rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at h3
    linarith
  exact le_antisymm (not_lt.1 (key y x)) (not_lt.1 (key x y))

theorem sin_sq (h : ℝ ≃ₜ ℝ) (hs : ∀ x, Real.sin (h x) = Real.sin x) : ∃ c, ∀ x, h (h x) = x + c := by
  have hk : ∀ x, ∃ k : ℤ, h x - x = 2 * k * Real.pi ∨ h x + x = (2 * k + 1) * Real.pi := fun x => by
    obtain ⟨k, hk⟩ := Real.sin_eq_sin_iff.1 (hs x).symm
    refine ⟨k, hk.imp (fun h => by rw [h]; ring) (fun h => by rw [h]; ring)⟩
  have c1 : (range fun k : ℤ => (2 * k : ℝ) * Real.pi).Countable := countable_range _
  have c2 : (range fun k : ℤ => (2 * k + 1 : ℝ) * Real.pi).Countable := countable_range _
  rcases h.continuous.strictMono_of_inj h.injective with hm | hm
  · have hi : Function.Injective fun x => h x + x := (hm.add strictMono_id).injective
    have hB := c2.preimage hi
    have hr : (range fun x => h x - x).Countable := by
      refine (c1.union (hB.image fun x => h x - x)).mono ?_
      rintro _ ⟨x, rfl⟩
      obtain ⟨k, hk | hk⟩ := hk x
      · exact Or.inl ⟨k, hk.symm⟩
      · exact Or.inr ⟨x, ⟨k, hk.symm⟩, rfl⟩
    have hc := ctbl_const (h.continuous.sub continuous_id) hr
    refine ⟨2 * (h 0 - 0), fun x => ?_⟩
    have a1 := hc x 0
    have a2 := hc (h x) 0
    simp only [Pi.sub_apply, id] at a1 a2
    linarith
  · have hi : Function.Injective fun x => h x - x := by
      have : StrictAnti fun x => h x - x := fun a b hab => by
        have := hm hab; simp only; linarith
      exact this.injective
    have hB := c1.preimage hi
    have hr : (range fun x => h x + x).Countable := by
      refine (c2.union (hB.image fun x => h x + x)).mono ?_
      rintro _ ⟨x, rfl⟩
      obtain ⟨k, hk | hk⟩ := hk x
      · exact Or.inr ⟨x, ⟨k, hk.symm⟩, rfl⟩
      · exact Or.inl ⟨k, hk.symm⟩
    have hc := ctbl_const (h.continuous.add continuous_id) hr
    refine ⟨0, fun x => ?_⟩
    have a1 := hc x (h x)
    simp only [Pi.add_apply, id] at a1
    linarith

/-- transport of invariance groups -/
def conjE {M X : Type*} [TopologicalSpace M] [TopologicalSpace X] (θ : M ≃ₜ X) (f : C(X, ℝ)) (f' : C(M, ℝ))
    (hf : ∀ x, f' x = f (θ x)) : InvarianceGroup f ≃* InvarianceGroup f' where
  toFun h := ⟨(θ.trans h.1).trans θ.symm, fun x => by
    rw [hf, hf]
    change f (θ (θ.symm (h.1 (θ x)))) = _
    rw [θ.apply_symm_apply]; exact h.2 _⟩
  invFun h := ⟨(θ.symm.trans h.1).trans θ, fun x => by
    change f (θ (h.1 (θ.symm x))) = _
    rw [← hf]
    have := h.2 (θ.symm x)
    rw [show f' (h.1 (θ.symm x)) = f' (θ.symm x) from this, hf, θ.apply_symm_apply]⟩
  left_inv h := by apply Subtype.ext; ext x; simp
  right_inv h := by apply Subtype.ext; ext x; simp
  map_mul' a b := by
    apply Subtype.ext; ext x
    change θ.symm (a.1 (b.1 (θ x))) = θ.symm (a.1 (θ (θ.symm (b.1 (θ x)))))
    rw [θ.apply_symm_apply]

theorem mono_id {k : ℝ ≃ₜ ℝ} (hk : StrictMono k) {G : ℝ → ℝ} (hG : Continuous G) (hGk : ∀ t, G (k t) = G t) {c : ℝ}
    (hc : ∀ ε > 0, ∃ R, ∀ t, R < |t| → |G t - c| < ε)
    (hnc : ∀ a b : ℝ, a < b → ∀ d, ¬ ∀ t ∈ Ioo a b, G t = d) (t : ℝ) : k t = t := by
  have key : ∀ (k : ℝ ≃ₜ ℝ), StrictMono k → (∀ t, G (k t) = G t) → ∀ t, ¬ t < k t := by
    intro k hk hGk t ht
    have hGn : ∀ n s, G (k^[n] s) = G s := by
      intro n
      induction n with
      | zero => intro s; rfl
      | succ n ih => intro s; rw [Function.iterate_succ_apply, ih, hGk]
    have hmon : Monotone fun n => k^[n] t := monotone_nat_of_le_succ fun n => by
      rw [Function.iterate_succ_apply]; exact (hk.monotone.iterate n) ht.le
    have hsq : ∀ s ∈ Ioo t (k t), ∀ n, k^[n] t ≤ k^[n] s ∧ k^[n] s ≤ k^[n + 1] t := fun s hs n => by
      rw [Function.iterate_succ_apply]
      exact ⟨(hk.monotone.iterate n) hs.1.le, (hk.monotone.iterate n) hs.2.le⟩
    rcases tendsto_atTop_of_monotone hmon with h | ⟨l, h⟩
    · refine hnc t (k t) ht c fun s hs => ?_
      by_contra hne
      obtain ⟨R, hR⟩ := hc |G s - c| (abs_pos.2 (sub_ne_zero.2 hne))
      obtain ⟨n, hn⟩ := (h.eventually_gt_atTop (max R 0)).exists
      have h1 : R < |k^[n] s| :=
        ((le_max_left R 0).trans_lt hn).trans_le ((hsq s hs n).1.trans (le_abs_self _))
      have := hR _ h1
      rw [hGn] at this
      exact lt_irrefl _ this
    · refine hnc t (k t) ht (G l) fun s hs => ?_
      have h1 : Filter.Tendsto (fun n => k^[n] s) Filter.atTop (𝓝 l) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le h (h.comp (Filter.tendsto_add_atTop_nat 1))
          (fun n => (hsq s hs n).1) (fun n => (hsq s hs n).2)
      have h2 := (hG.tendsto l).comp h1
      simp only [Function.comp_def, hGn] at h2
      exact tendsto_nhds_unique tendsto_const_nhds h2
  refine le_antisymm (not_lt.1 (fun h => ?_)) (not_lt.1 fun h => ?_)
  · exact key k hk hGk t h
  · refine key k.symm (fun a b hab => ?_) (fun s => ?_) (k t) (by rw [k.symm_apply_apply]; exact h)
    · by_contra h'
      have := hk.monotone (not_lt.1 h')
      rw [k.apply_symm_apply, k.apply_symm_apply] at this
      linarith
    · have := hGk (k.symm s); rw [k.apply_symm_apply] at this; exact this.symm

variable {N : Type*} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [ConnectedSpace N] [CompactSpace N]
  [LocallyConnectedSpace N]

/-- dynamics on a component of an open set on whose complement `g` is constant -/
theorem comp_dyn (hN : Arcy N) (g : C(N, ℝ)) (hg : ∀ O : Set N, IsOpen O → O.Nonempty → ∀ d, ¬ ∀ x ∈ O, g x = d)
    {U : Set N} (hU : IsOpen U) (hUne : U ≠ univ) {c : ℝ} (hc : ∀ x ∉ U, g x = c) {y : N} (hy : y ∈ U)
    (K : N ≃ₜ N) (hKg : ∀ x, g (K x) = g x) (hK : ∀ x, x ∈ connectedComponentIn U y ↔ K x ∈ connectedComponentIn U y) :
    (∀ x ∈ connectedComponentIn U y, K (K x) = x) ∧
    ((∃ O : Set N, IsOpen O ∧ O.Nonempty ∧ O ⊆ connectedComponentIn U y ∧ ∀ x ∈ O, K x = x) →
      ∀ x ∈ connectedComponentIn U y, K x = x) := by
  set J := connectedComponentIn U y with hJ
  have hJo : IsOpen J := hU.connectedComponentIn
  have hJU : J ⊆ U := connectedComponentIn_subset _ _
  have hyJ : y ∈ J := mem_connectedComponentIn hy
  have hJp : IsPreconnected J := isPreconnected_connectedComponentIn
  -- closure points in U belong to J
  have hcl : ∀ x ∈ closure J, x ∈ U → x ∈ J := by
    intro x hx hxU
    obtain ⟨z, hz, hzJ⟩ := mem_closure_iff.1 hx _ hU.connectedComponentIn (mem_connectedComponentIn hxU)
    have h1 := connectedComponentIn_eq hz
    have h2 := connectedComponentIn_eq hzJ
    rw [hJ, h2, ← h1]; exact mem_connectedComponentIn hxU
  haveI : ConnectedSpace J := isConnected_iff_connectedSpace.1 ⟨⟨y, hyJ⟩, hJp⟩
  have hnc : ¬ CompactSpace J := by
    intro h
    have h1 : IsClosed J := (isCompact_iff_compactSpace.2 h).isClosed
    rcases isClopen_iff.1 (⟨h1, hJo⟩ : IsClopen J) with h | h
    · rw [h] at hyJ; exact hyJ
    · exact hUne (eq_univ_of_univ_subset (h ▸ hJU))
  obtain ⟨θ⟩ := line (arcy_open hN hJo) hnc
  let θ' : ℝ → N := fun t => θ t
  have hθ' : IsOpenEmbedding θ' := hJo.isOpenEmbedding_subtypeVal.comp θ.isOpenEmbedding
  let k : ℝ ≃ₜ ℝ := (θ.trans (K.subtype hK)).trans θ.symm
  have hk : ∀ t, θ' (k t) = K (θ' t) := fun t => by
    change ((θ (θ.symm (K.subtype hK (θ t))) : J) : N) = _
    rw [θ.apply_symm_apply]; rfl
  have hG : Continuous fun t => g (θ' t) := g.continuous.comp hθ'.continuous
  have hGk : ∀ t, g (θ' (k t)) = g (θ' t) := fun t => by rw [hk, hKg]
  have hce : ∀ ε > 0, ∃ R, ∀ t, R < |t| → |g (θ' t) - c| < ε := by
    intro ε hε
    have h1 : IsClosed {x | ε ≤ |g x - c|} := isClosed_le continuous_const (g.continuous.sub continuous_const).abs
    have h2 : IsCompact (closure J ∩ {x | ε ≤ |g x - c|}) := (isClosed_closure.inter h1).isCompact
    have h3 : closure J ∩ {x | ε ≤ |g x - c|} ⊆ J := fun x hx => hcl x hx.1 (by
      by_contra h
      have := hx.2
      rw [mem_ofPred_eq, hc x h, sub_self, abs_zero] at this
      linarith)
    have h4 : IsCompact (θ' ⁻¹' (closure J ∩ {x | ε ≤ |g x - c|})) := by
      rw [hθ'.isEmbedding.isCompact_iff, image_preimage_eq_of_subset]
      · exact h2
      · intro x hx; exact ⟨θ.symm ⟨x, h3 hx⟩, by simp [θ']⟩
    obtain ⟨R, hR⟩ := h4.isBounded.subset_closedBall 0
    refine ⟨R, fun t ht => ?_⟩
    by_contra h
    have := hR (show t ∈ θ' ⁻¹' (closure J ∩ {x | ε ≤ |g x - c|}) from ⟨subset_closure (θ t).2, not_lt.1 h⟩)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
    linarith
  have hnl : ∀ a b : ℝ, a < b → ∀ d, ¬ ∀ t ∈ Ioo a b, g (θ' t) = d := by
    intro a b hab d h
    refine hg (θ' '' Ioo a b) (hθ'.isOpenMap _ isOpen_Ioo) ((nonempty_Ioo.2 hab).image _) d ?_
    rintro _ ⟨t, ht, rfl⟩; exact h t ht
  have hsur : ∀ x ∈ J, ∃ t, θ' t = x := fun x hx => ⟨θ.symm ⟨x, hx⟩, by simp [θ']⟩
  have hmid := fun hm => mono_id (k := k) hm hG hGk hce hnl
  constructor
  · intro x hx
    obtain ⟨t, rfl⟩ := hsur x hx
    rw [← hk, ← hk]
    rcases k.continuous.strictMono_of_inj k.injective with hm | hm
    · rw [hmid hm, hmid hm]
    · have := mono_id (k := k.trans k) (fun a b hab => hm (hm hab)) hG
        (fun t => by change g (θ' (k (k t))) = _; rw [hGk, hGk]) hce hnl t
      exact congrArg θ' this
  · rintro ⟨O, hO, ⟨z, hz⟩, hOJ, hOf⟩ x hx
    obtain ⟨t, rfl⟩ := hsur x hx
    rw [← hk]
    rcases k.continuous.strictMono_of_inj k.injective with hm | hm
    · rw [hmid hm]
    · exfalso
      obtain ⟨s, rfl⟩ := hsur z (hOJ hz)
      obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (hO.preimage hθ'.continuous) s hz
      have f : ∀ u, θ' u ∈ O → k u = u := fun u hu => hθ'.injective (by rw [hk, hOf _ hu])
      have h1 := f s hz
      have h2 := f (s + ε / 2) (hb (by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith))
      have h3 := hm (show s < s + ε / 2 by linarith)
      rw [h1, h2] at h3; linarith

theorem finite_order (hN : Arcy N) (g : C(N, ℝ)) (hg : ∀ O : Set N, IsOpen O → O.Nonempty → ∀ d, ¬ ∀ x ∈ O, g x = d)
    (h : InvarianceGroup g) : ∃ n : ℕ, 0 < n ∧ h ^ n = 1 := by
  obtain ⟨x0⟩ := (inferInstance : Nonempty N)
  set c := g x0 with hcdef
  set U : Set N := {x | g x ≠ c} with hUdef
  have hU : IsOpen U := isOpen_ne_fun g.continuous continuous_const
  have hU1 : U ≠ univ := fun h => (h ▸ mem_univ x0 : x0 ∈ U) rfl
  have hUc : ∀ x ∉ U, g x = c := fun x hx => not_not.1 hx
  obtain ⟨y0, hy0⟩ : U.Nonempty := by
    by_contra h'
    rw [not_nonempty_iff_eq_empty] at h'
    exact hg univ isOpen_univ univ_nonempty c fun x _ => hUc x (by rw [h']; exact notMem_empty x)
  have hUi : ∀ (k : InvarianceGroup g) x, x ∈ U → k.1 x ∈ U := fun k x hx => by
    change g (k.1 x) ≠ c; rw [show g (k.1 x) = g x from k.2 x]; exact hx
  -- a recurrence
  obtain ⟨k, hk, hky⟩ : ∃ k : ℕ, 0 < k ∧ (h ^ k).1 y0 ∈ connectedComponentIn U y0 := by
    let a : ℕ → N := fun n => (h ^ n).1 y0
    have hA : IsCompact {x | |g y0 - c| ≤ |g x - c|} :=
      (isClosed_le continuous_const (g.continuous.sub continuous_const).abs).isCompact
    obtain ⟨p, hp, φ, hφ, hlim⟩ := hA.tendsto_subseq (x := a) fun n => by
      change |g y0 - c| ≤ |g ((h ^ n).1 y0) - c|
      rw [show g ((h ^ n).1 y0) = g y0 from (h ^ n).2 y0]
    have hpU : p ∈ U := fun hpc => by
      have : |g y0 - c| ≤ |g p - c| := hp
      rw [hpc, sub_self, abs_zero] at this
      exact hy0 (sub_eq_zero.1 (abs_nonpos_iff.1 this))
    have hev := hlim.eventually (hU.connectedComponentIn.mem_nhds (mem_connectedComponentIn hpU))
    obtain ⟨m, hm⟩ := Filter.eventually_atTop.1 hev
    have h1 := hm m le_rfl
    have h2 := hm (m + 1) (Nat.le_succ m)
    have hlt : φ m < φ (m + 1) := hφ (Nat.lt_succ_self m)
    refine ⟨φ (m + 1) - φ m, by omega, ?_⟩
    have h3 : IsPreconnected (((h ^ φ m)⁻¹).1 '' connectedComponentIn U p) :=
      isPreconnected_connectedComponentIn.image _ ((h ^ φ m)⁻¹).1.continuous.continuousOn
    have h4 : ((h ^ φ m)⁻¹).1 '' connectedComponentIn U p ⊆ U := by
      rintro _ ⟨x, hx, rfl⟩; exact hUi _ _ (connectedComponentIn_subset _ _ hx)
    refine h3.subset_connectedComponentIn (x := y0) ⟨_, h1, ?_⟩ h4 ⟨_, h2, ?_⟩
    · change ((h ^ φ m)⁻¹ * h ^ φ m : InvarianceGroup g).1 y0 = y0
      rw [inv_mul_cancel]; rfl
    · change ((h ^ φ m)⁻¹ * h ^ φ (m + 1) : InvarianceGroup g).1 y0 = _
      congr 2
      rw [inv_mul_eq_iff_eq_mul, ← pow_add]; congr 1; omega
  -- invariance of components
  have inv : ∀ (V : Set N) (K : InvarianceGroup g), (∀ x, x ∈ V → K.1 x ∈ V) → (∀ x, x ∈ V → (K⁻¹).1 x ∈ V) →
      ∀ y ∈ V, ∀ z ∈ connectedComponentIn V y, K.1 z ∈ connectedComponentIn V y →
      ∀ x, x ∈ connectedComponentIn V y ↔ K.1 x ∈ connectedComponentIn V y := by
    intro V K h1 h2 y hy z hz hKz
    have gen : ∀ K : InvarianceGroup g, (∀ x, x ∈ V → K.1 x ∈ V) → ∀ z ∈ connectedComponentIn V y,
        K.1 z ∈ connectedComponentIn V y → ∀ x ∈ connectedComponentIn V y, K.1 x ∈ connectedComponentIn V y := by
      intro K h1 z hz hKz x hx
      have h3 : IsPreconnected (K.1 '' connectedComponentIn V y) :=
        isPreconnected_connectedComponentIn.image _ K.1.continuous.continuousOn
      have h4 : K.1 '' connectedComponentIn V y ⊆ V := by
        rintro _ ⟨x, hx, rfl⟩; exact h1 _ (connectedComponentIn_subset _ _ hx)
      have h5 := h3.subset_connectedComponentIn ⟨z, hz, rfl⟩ h4
      rw [← connectedComponentIn_eq hKz] at h5
      exact h5 ⟨x, hx, rfl⟩
    intro x
    refine ⟨gen K h1 z hz hKz x, fun hx => ?_⟩
    have e : ∀ x, (K⁻¹).1 (K.1 x) = x := fun x => K.1.symm_apply_apply x
    have := gen K⁻¹ h2 _ hKz (by rw [e]; exact hz) _ hx
    rwa [e] at this
  have hKJ := inv U (h ^ k) (hUi _) (hUi _) y0 hy0 y0 (mem_connectedComponentIn hy0) hky
  have hsq := (comp_dyn hN g hg hU hU1 hUc hy0 (h ^ k).1 (h ^ k).2 hKJ).1
  set J := connectedComponentIn U y0 with hJ
  have hJo : IsOpen J := hU.connectedComponentIn
  have hyJ : y0 ∈ J := mem_connectedComponentIn hy0
  set H := h ^ k * h ^ k with hH
  have hHJ : ∀ x ∈ J, H.1 x = x := hsq
  refine ⟨k + k, by omega, ?_⟩
  rw [pow_add, ← hH]
  apply Subtype.ext
  ext y
  change H.1 y = y
  by_cases hyy : y = y0
  · rw [hyy]; exact hHJ _ hyJ
  -- second pass
  have hV : IsOpen ({y0}ᶜ : Set N) := isOpen_compl_singleton
  have hHy : H.1 y0 = y0 := hHJ _ hyJ
  have hHy' : (H⁻¹).1 y0 = y0 := by
    have : (H⁻¹).1 (H.1 y0) = y0 := H.1.symm_apply_apply y0
    rwa [hHy] at this
  have hyV : y ∈ ({y0}ᶜ : Set N) := hyy
  set J' := connectedComponentIn ({y0}ᶜ : Set N) y with hJ'
  have hJ'o : IsOpen J' := hV.connectedComponentIn
  have hyJ' : y ∈ J' := mem_connectedComponentIn hyV
  have hclo : y0 ∈ closure J' := by
    by_contra hno
    have h1 : IsClosed J' := by
      rw [← closure_subset_iff_isClosed]
      intro x hx
      have hxV : x ∈ ({y0}ᶜ : Set N) := by rintro rfl; exact hno hx
      obtain ⟨z, hz, hzJ⟩ := mem_closure_iff.1 hx _ hV.connectedComponentIn (mem_connectedComponentIn hxV)
      rw [hJ', connectedComponentIn_eq hzJ, ← connectedComponentIn_eq hz]; exact mem_connectedComponentIn hxV
    rcases isClopen_iff.1 (⟨h1, hJ'o⟩ : IsClopen J') with h | h
    · rw [h] at hyJ'; exact hyJ'
    · exact (connectedComponentIn_subset _ _ (h ▸ mem_univ y0 : y0 ∈ J')) rfl
  obtain ⟨z, hz, hzJ'⟩ := mem_closure_iff.1 hclo J hJo hyJ
  have hVi : ∀ K : InvarianceGroup g, K.1 y0 = y0 → ∀ x, x ∈ ({y0}ᶜ : Set N) → K.1 x ∈ ({y0}ᶜ : Set N) :=
    fun K hK x hx h' => hx (K.1.injective ((show K.1 x = y0 from h').trans hK.symm))
  have hHJ' := inv _ H (hVi H hHy) (hVi _ hHy') y hyV z hzJ' (by rw [hHJ z hz]; exact hzJ')
  exact (comp_dyn hN g hg hV (fun h' => (h' ▸ mem_univ y0 : y0 ∈ ({y0}ᶜ : Set N)) rfl) (c := g y0)
    (fun x hx => by rw [not_not.1 hx]) hyV H.1 H.2 hHJ').2
    ⟨J ∩ J', hJo.inter hJ'o, ⟨z, hz, hzJ'⟩, inter_subset_right, fun x hx => hHJ x hx.1⟩ y hyJ'

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Nontrivial F]

omit [SecondCountableTopology N] [ConnectedSpace N] [CompactSpace N] [LocallyConnectedSpace N] in
theorem no_plateau [ChartedSpace F N] (g : C(N, ℝ)) (hcomm : ∀ a b : InvarianceGroup g, Commute (a ^ 2) (b ^ 2))
    (O : Set N) (hO : IsOpen O) (hne : O.Nonempty) (d : ℝ) : ¬ ∀ x ∈ O, g x = d := by
  intro h
  have hOL : O ⊆ Lvl g d := interior_maximal h hO
  obtain ⟨a, ha, ha'⟩ := tor F hO hne
  have hinj : Function.Injective (MonoidHom.id (N ≃ₜ N)) := fun _ _ h => h
  have sq : ∀ a : N ≃ₜ N, a ^ 12 ≠ 1 → a ^ 2 ≠ 1 := fun a ha h => ha (by
    rw [show 12 = 2 * 6 by rfl, pow_mul, h, one_pow])
  have hsp : ∀ (a : N ≃ₜ N) (O : Set N), (∀ x ∉ O, a x = x) → spt (MonoidHom.id (N ≃ₜ N)) (a ^ 2) ⊆ O := fun a O ha =>
    spt_pow (fun x hx => by by_contra h; exact hx (ha x h)) 2
  obtain ⟨x, hx⟩ := exists_moved hinj (sq a ha')
  obtain ⟨W, hW, hxW, hWO, hoff⟩ := exists_off hx hO (hsp a O ha hx)
  obtain ⟨b, hb, hb'⟩ := tor F hW ⟨x, hxW⟩
  refine not_comm (hsp b W hb) (exists_moved hinj (sq b hb')) hoff ?_
  have h1 := hcomm ⟨a, inv_of_supp (c := d) fun x hx => ha x fun h => hx (hOL h)⟩
    ⟨b, inv_of_supp (c := d) fun x hx => hb x fun h => hx (hOL (hWO h))⟩
  exact congrArg Subtype.val h1.eq

theorem sin_no {ι : Type*} [Group ι] (e : InvarianceGroup (⟨Real.sin, Real.continuous_sin⟩ : C(ℝ, ℝ)) ≃* ι) :
    (∀ a b : ι, Commute (a ^ 2) (b ^ 2)) ∧ ∃ τ : ι, ∀ n : ℕ, 0 < n → τ ^ n ≠ 1 := by
  constructor
  · intro a b
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    rw [← map_pow, ← map_pow]
    refine Commute.map ?_ e
    obtain ⟨c, hc⟩ := sin_sq a.1 a.2
    obtain ⟨d, hd⟩ := sin_sq b.1 b.2
    apply Subtype.ext
    ext x
    rw [pow_two, pow_two]
    change a.1 (a.1 (b.1 (b.1 x))) = b.1 (b.1 (a.1 (a.1 x)))
    rw [hc, hd, hc, hd]; ring
  · let τ : InvarianceGroup (⟨Real.sin, Real.continuous_sin⟩ : C(ℝ, ℝ)) :=
      ⟨Homeomorph.addRight (2 * Real.pi), fun x => Real.sin_add_two_pi x⟩
    have hτ : ∀ n : ℕ, ∀ x, (τ ^ n).1 x = x + n * (2 * Real.pi) := by
      intro n
      induction n with
      | zero => intro x; simp
      | succ n ih =>
        intro x
        rw [pow_succ]
        change (τ ^ n).1 (x + 2 * Real.pi) = _
        rw [ih]; push_cast; ring
    refine ⟨e τ, fun n hn h => ?_⟩
    rw [← map_pow] at h
    have h1 : τ ^ n = 1 := e.injective (by rw [h, map_one])
    have h2 := hτ n 0
    rw [h1] at h2
    have h3 : (0 : ℝ) < n * (2 * Real.pi) := by
      have : (0 : ℝ) < n := by exact_mod_cast hn
      positivity
    have h4 : ((1 : InvarianceGroup (⟨Real.sin, Real.continuous_sin⟩ : C(ℝ, ℝ))).1 : ℝ ≃ₜ ℝ) 0 = 0 := rfl
    rw [h4] at h2
    linarith

end OneDim

theorem main (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Nontrivial F]
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ConnectedSpace M] [ChartedSpace E M]
    {N : Type*} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [ConnectedSpace N] [ChartedSpace F N]
    (hMN : ¬ Nonempty (M ≃ₜ N)) :
    ∃ f₀ : C(M, ℝ), ∀ g : C(N, ℝ), ¬ Nonempty (InvarianceGroup f₀ ≃* InvarianceGroup g) := by
  by_cases hd : Module.finrank ℝ E = 1 ∧ Module.finrank ℝ F = 1 ∧ ¬ CompactSpace M
  swap
  · refine ⟨0, ?_⟩
    rintro g ⟨φ⟩
    rcases core E F g ((constE M).symm.trans φ) with h | h
    · exact hMN h
    · exact hd h
  obtain ⟨hE, hF, hMc⟩ := hd
  obtain ⟨θ⟩ := line (arcy_of_charted E hE M) hMc
  have hN := arcy_of_charted F hF N
  by_cases hNc : CompactSpace N
  swap
  · obtain ⟨θ'⟩ := line hN hNc
    exact absurd ⟨θ.symm.trans θ'⟩ hMN
  refine ⟨⟨fun x => Real.sin (θ.symm x), Real.continuous_sin.comp θ.symm.continuous⟩, ?_⟩
  rintro g ⟨φ⟩
  obtain ⟨h1, τ, h2⟩ := sin_no ((conjE θ.symm ⟨Real.sin, Real.continuous_sin⟩
    ⟨fun x => Real.sin (θ.symm x), Real.continuous_sin.comp θ.symm.continuous⟩ (fun x => rfl)).trans φ)
  haveI : LocallyConnectedSpace N := ChartedSpace.locallyConnectedSpace F N
  obtain ⟨n, hn, hn'⟩ := finite_order hN g (no_plateau F g h1) τ
  exact h2 n hn hn'

end SB166

open ScottishBook166

theorem solution
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    {N : Type*} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [ConnectedSpace N]
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    (hMN : ¬ Nonempty (M ≃ₜ N)) :
    ∃ f₀ : C(M, ℝ), ∀ g : C(N, ℝ),
      ¬ Nonempty (InvarianceGroup f₀ ≃* InvarianceGroup g) := by
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact SB166.main (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n)) hMN
