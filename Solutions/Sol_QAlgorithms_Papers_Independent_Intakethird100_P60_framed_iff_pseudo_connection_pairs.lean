import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P60

open CategoryTheory
open QAlgorithms.Papers.Independent.Intakethird100.P60

universe u v w x

set_option backward.isDefEq.respectTransparency false

namespace P60Aux

/-! ### The vertical category of horizontal arrows and squares -/

/-- A horizontal arrow with its frame. -/
structure Ob {V : Type u} [Category.{v} V] (D : DoubleData.{u,v,w,x} V) where
  l : V
  r : V
  h : D.H l r

/-- A square with its two vertical frames. -/
structure Sq {V : Type u} [Category.{v} V] (D : DoubleData.{u,v,w,x} V) (X Y : Ob D) where
  fl : X.l ⟶ Y.l
  fr : X.r ⟶ Y.r
  c : D.Cell fl fr X.h Y.h

section
variable {V : Type u} [Category.{v} V] {D : DoubleData.{u,v,w,x} V}

theorem Sq.ext' {X Y : Ob D} {F G : Sq D X Y} (h1 : F.fl = G.fl) (h2 : F.fr = G.fr)
    (h3 : HEq F.c G.c) : F = G := by
  obtain ⟨a, b, c⟩ := F
  obtain ⟨a', b', c'⟩ := G
  dsimp only at h1 h2 h3
  subst h1; subst h2
  rw [eq_of_heq h3]

/-- The category of squares under vertical composition. -/
@[reducible] def sqCat (hD : DoubleCoherence D) : Category (Ob D) where
  Hom X Y := Sq D X Y
  id X := ⟨𝟙 _, 𝟙 _, D.idCell X.h⟩
  comp F G := ⟨F.fl ≫ G.fl, F.fr ≫ G.fr, D.vcomp F.c G.c⟩
  id_comp _ := Sq.ext' (Category.id_comp _) (Category.id_comp _) (hD.vidLeft _)
  comp_id _ := Sq.ext' (Category.comp_id _) (Category.comp_id _) (hD.vidRight _)
  assoc _ _ _ := Sq.ext' (Category.assoc _ _ _) (Category.assoc _ _ _) (hD.vassoc _ _ _)

/-- The object of a horizontal arrow. -/
@[reducible] def S {A B : V} (M : D.H A B) : Ob D := ⟨A, B, M⟩

/-- The morphism of a square. -/
abbrev m {A B C E : V} {f : A ⟶ C} {g : B ⟶ E} {M : D.H A B} {N : D.H C E}
    (a : D.Cell f g M N) : Sq D (S M) (S N) := ⟨f, g, a⟩

theorem m_inj {A B C E : V} {f : A ⟶ C} {g : B ⟶ E} {M : D.H A B} {N : D.H C E}
    {a b : D.Cell f g M N} (h : m a = m b) : a = b := by
  injection h

theorem m_heq {A B C E : V} {f f' : A ⟶ C} {g g' : B ⟶ E} {M : D.H A B} {N : D.H C E}
    {a : D.Cell f g M N} {b : D.Cell f' g' M N} (hf : f = f') (hg : g = g') :
    m a = m b ↔ HEq a b := by
  subst hf; subst hg
  exact ⟨fun h => heq_of_eq (m_inj h), fun h => by rw [eq_of_heq h]⟩

/-- Partial horizontal composition. -/
def hc {A B C A' B' C' : V} {M : D.H A B} {N : D.H B C} {P : D.H A' B'} {Q : D.H B' C'}
    (F : Sq D (S M) (S P)) (G : Sq D (S N) (S Q)) (h : F.fr = G.fl) :
    Sq D (S (D.mul M N)) (S (D.mul P Q)) :=
  ⟨F.fl, G.fr, D.hcomp F.c (cast (by rw [h]) G.c)⟩

theorem hc_m {A B C A' B' C' : V} {M : D.H A B} {N : D.H B C} {P : D.H A' B'} {Q : D.H B' C'}
    {f : A ⟶ A'} {g : B ⟶ B'} {k : C ⟶ C'} (a : D.Cell f g M P) (b : D.Cell g k N Q) :
    m (D.hcomp a b) = hc (m a) (m b) rfl := rfl

variable [hD : Fact (DoubleCoherence D)]

instance : Category (Ob D) := sqCat hD.out

/-- Left frame. -/
def fL {X Y : Ob D} (F : X ⟶ Y) : X.l ⟶ Y.l := Sq.fl F
/-- Right frame. -/
def fR {X Y : Ob D} (F : X ⟶ Y) : X.r ⟶ Y.r := Sq.fr F

@[simp] theorem fL_comp {X Y Z : Ob D} (F : X ⟶ Y) (G : Y ⟶ Z) : fL (F ≫ G) = fL F ≫ fL G := rfl
@[simp] theorem fR_comp {X Y Z : Ob D} (F : X ⟶ Y) (G : Y ⟶ Z) : fR (F ≫ G) = fR F ≫ fR G := rfl
@[simp] theorem fL_id (X : Ob D) : fL (𝟙 X) = 𝟙 X.l := rfl
@[simp] theorem fR_id (X : Ob D) : fR (𝟙 X) = 𝟙 X.r := rfl

/-- The morphism of a square. -/
def mm {A B C E : V} {f : A ⟶ C} {g : B ⟶ E} {M : D.H A B} {N : D.H C E}
    (a : D.Cell f g M N) : S M ⟶ S N := m a

@[simp] theorem fL_mm {A B C E : V} {f : A ⟶ C} {g : B ⟶ E} {M : D.H A B} {N : D.H C E}
    (a : D.Cell f g M N) : fL (mm a) = f := rfl
@[simp] theorem fR_mm {A B C E : V} {f : A ⟶ C} {g : B ⟶ E} {M : D.H A B} {N : D.H C E}
    (a : D.Cell f g M N) : fR (mm a) = g := rfl

theorem mm_inj {A B C E : V} {f : A ⟶ C} {g : B ⟶ E} {M : D.H A B} {N : D.H C E}
    {a b : D.Cell f g M N} : mm a = mm b ↔ a = b := ⟨m_inj, fun h => by rw [h]⟩

theorem mm_heq {A B C E : V} {f f' : A ⟶ C} {g g' : B ⟶ E} {M : D.H A B} {N : D.H C E}
    {a : D.Cell f g M N} {b : D.Cell f' g' M N} (hf : f = f') (hg : g = g') :
    mm a = mm b ↔ HEq a b := m_heq hf hg

theorem mm_vcomp {A B C E F G : V} {f : A ⟶ C} {g : B ⟶ E} {h : C ⟶ F} {k : E ⟶ G}
    {M : D.H A B} {N : D.H C E} {P : D.H F G} (a : D.Cell f g M N) (b : D.Cell h k N P) :
    mm (D.vcomp a b) = mm a ≫ mm b := rfl

theorem mm_id {A B : V} (M : D.H A B) : mm (D.idCell M) = 𝟙 (S M) := rfl

theorem mm_seq {A B : V} {M N P : D.H A B}
    (a : D.Cell (𝟙 A) (𝟙 B) M N) (b : D.Cell (𝟙 A) (𝟙 B) N P) :
    mm (D.seq a b) = mm a ≫ mm b := by
  refine Sq.ext' (Category.id_comp _).symm (Category.id_comp _).symm ?_
  unfold DoubleData.seq
  exact cast_heq _ _

/-- Horizontal composition of squares with matching middle frames. -/
def hh {A B C A' B' C' : V} {M : D.H A B} {N : D.H B C} {P : D.H A' B'} {Q : D.H B' C'}
    (F : S M ⟶ S P) (G : S N ⟶ S Q) (h : fR F = fL G) :
    S (D.mul M N) ⟶ S (D.mul P Q) := hc F G h

theorem mm_hcomp {A B C A' B' C' : V} {M : D.H A B} {N : D.H B C} {P : D.H A' B'}
    {Q : D.H B' C'} {f : A ⟶ A'} {g : B ⟶ B'} {k : C ⟶ C'}
    (a : D.Cell f g M P) (b : D.Cell g k N Q) :
    mm (D.hcomp a b) = hh (mm a) (mm b) rfl := rfl

section
variable {A B C A' B' C' A'' B'' C'' : V} {M : D.H A B} {N : D.H B C} {P : D.H A' B'}
    {Q : D.H B' C'} {M' : D.H A'' B''} {N' : D.H B'' C''}

@[simp] theorem fL_hh (F : S M ⟶ S P) (G : S N ⟶ S Q) (h : fR F = fL G) :
    fL (hh F G h) = fL F := rfl
@[simp] theorem fR_hh (F : S M ⟶ S P) (G : S N ⟶ S Q) (h : fR F = fL G) :
    fR (hh F G h) = fR G := rfl

@[reassoc] theorem hh_comp (F : S M ⟶ S P) (G : S N ⟶ S Q) (h : fR F = fL G)
    (F' : S P ⟶ S M') (G' : S Q ⟶ S N') (h' : fR F' = fL G') :
    hh F G h ≫ hh F' G' h' = hh (F ≫ F') (G ≫ G') (by simp [h, h']) := by
  obtain ⟨a, b, c⟩ := F
  obtain ⟨a₁, b₁, c₁⟩ := G
  obtain ⟨a', b', c'⟩ := F'
  obtain ⟨a₁', b₁', c₁'⟩ := G'
  change b = a₁ at h
  change b' = a₁' at h'
  subst h; subst h'
  exact Sq.ext' rfl rfl (heq_of_eq (hD.out.interchange c c₁ c' c₁'))

theorem hh_id (M : D.H A B) (N : D.H B C) : hh (𝟙 (S M)) (𝟙 (S N)) rfl = 𝟙 (S (D.mul M N)) :=
  Sq.ext' rfl rfl (heq_of_eq (hD.out.hid M N))

theorem hh_congr {F F' : S M ⟶ S P} {G G' : S N ⟶ S Q} (h : fR F = fL G)
    (e : F = F') (e' : G = G') : hh F G h = hh F' G' (by rw [← e, ← e', h]) := by
  subst e; subst e'; rfl
end

/-- Unit square. -/
def un {A B : V} (f : A ⟶ B) : S (D.unit A) ⟶ S (D.unit B) := mm (D.unitCell f)

@[simp] theorem fL_un {A B : V} (f : A ⟶ B) : fL (un (D := D) f) = f := rfl
@[simp] theorem fR_un {A B : V} (f : A ⟶ B) : fR (un (D := D) f) = f := rfl
theorem un_id (A : V) : un (D := D) (𝟙 A) = 𝟙 _ := by
  unfold un; rw [hD.out.unitId]; rfl
theorem un_comp {A B C : V} (f : A ⟶ B) (g : B ⟶ C) :
    un (D := D) (f ≫ g) = un f ≫ un g := by
  unfold un; rw [hD.out.unitComp]; rfl

/-- Left unitor. -/
def lam {A B : V} (M : D.H A B) : S (D.mul (D.unit A) M) ≅ S M where
  hom := mm (D.left M)
  inv := mm (D.leftInv M)
  hom_inv_id := by rw [← mm_seq, hD.out.leftIsoLeft]; rfl
  inv_hom_id := by rw [← mm_seq, hD.out.leftIsoRight]; rfl

/-- Right unitor. -/
def rho {A B : V} (M : D.H A B) : S (D.mul M (D.unit B)) ≅ S M where
  hom := mm (D.right M)
  inv := mm (D.rightInv M)
  hom_inv_id := by rw [← mm_seq, hD.out.rightIsoLeft]; rfl
  inv_hom_id := by rw [← mm_seq, hD.out.rightIsoRight]; rfl

/-- Associator. -/
def alp {A B C E : V} (M : D.H A B) (N : D.H B C) (P : D.H C E) :
    S (D.mul (D.mul M N) P) ≅ S (D.mul M (D.mul N P)) where
  hom := mm (D.assoc M N P)
  inv := mm (D.assocInv M N P)
  hom_inv_id := by rw [← mm_seq, hD.out.assocIsoLeft]; rfl
  inv_hom_id := by rw [← mm_seq, hD.out.assocIsoRight]; rfl

section
variable {A B C E : V} (M : D.H A B) (N : D.H B C) (P : D.H C E)
@[simp] theorem fL_lam : fL (lam M).hom = 𝟙 _ := rfl
@[simp] theorem fR_lam : fR (lam M).hom = 𝟙 _ := rfl
@[simp] theorem fL_lam' : fL (lam M).inv = 𝟙 _ := rfl
@[simp] theorem fR_lam' : fR (lam M).inv = 𝟙 _ := rfl
@[simp] theorem fL_rho : fL (rho M).hom = 𝟙 _ := rfl
@[simp] theorem fR_rho : fR (rho M).hom = 𝟙 _ := rfl
@[simp] theorem fL_rho' : fL (rho M).inv = 𝟙 _ := rfl
@[simp] theorem fR_rho' : fR (rho M).inv = 𝟙 _ := rfl
@[simp] theorem fL_alp : fL (alp M N P).hom = 𝟙 _ := rfl
@[simp] theorem fR_alp : fR (alp M N P).hom = 𝟙 _ := rfl
@[simp] theorem fL_alp' : fL (alp M N P).inv = 𝟙 _ := rfl
@[simp] theorem fR_alp' : fR (alp M N P).inv = 𝟙 _ := rfl
end

@[reassoc] theorem lam_nat {A B C E : V} {M : D.H A B} {N : D.H C E} (F : S M ⟶ S N) (f : A ⟶ C)
    (h : f = fL F) : hh (un f) F h ≫ (lam N).hom = (lam M).hom ≫ F := by
  obtain ⟨a, b, c⟩ := F
  change f = a at h
  subst h
  exact Sq.ext' ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm) (hD.out.leftNatural c)

@[reassoc] theorem rho_nat {A B C E : V} {M : D.H A B} {N : D.H C E} (F : S M ⟶ S N) (f : B ⟶ E)
    (h : fR F = f) : hh F (un f) h ≫ (rho N).hom = (rho M).hom ≫ F := by
  obtain ⟨a, b, c⟩ := F
  change b = f at h
  subst h
  exact Sq.ext' ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm) (hD.out.rightNatural c)

@[reassoc] theorem lam_nat' {A B C E : V} {M : D.H A B} {N : D.H C E} (F : S M ⟶ S N) (f : A ⟶ C)
    (h : f = fL F) : (lam M).inv ≫ hh (un f) F h = F ≫ (lam N).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, ← lam_nat F f h, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

@[reassoc] theorem rho_nat' {A B C E : V} {M : D.H A B} {N : D.H C E} (F : S M ⟶ S N) (f : B ⟶ E)
    (h : fR F = f) : (rho M).inv ≫ hh F (un f) h = F ≫ (rho N).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, ← rho_nat F f h, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

section
variable {A B C E F G I J : V} {M : D.H A B} {N : D.H B C} {P : D.H C E}
    {Q : D.H F G} {R : D.H G I} {T : D.H I J}
@[reassoc] theorem alp_nat (X : S M ⟶ S Q) (Y : S N ⟶ S R) (Z : S P ⟶ S T)
    (h : fR X = fL Y) (h' : fR Y = fL Z) :
    hh (hh X Y h) Z h' ≫ (alp Q R T).hom = (alp M N P).hom ≫ hh X (hh Y Z h') h := by
  obtain ⟨a, b, c⟩ := X
  obtain ⟨a₁, b₁, c₁⟩ := Y
  obtain ⟨a₂, b₂, c₂⟩ := Z
  change b = a₁ at h
  change b₁ = a₂ at h'
  subst h; subst h'
  exact Sq.ext' ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm) (hD.out.assocNatural c c₁ c₂)

@[reassoc] theorem alp_nat' (X : S M ⟶ S Q) (Y : S N ⟶ S R) (Z : S P ⟶ S T)
    (h : fR X = fL Y) (h' : fR Y = fL Z) :
    hh X (hh Y Z h') h ≫ (alp Q R T).inv = (alp M N P).inv ≫ hh (hh X Y h) Z h' := by
  rw [Iso.eq_inv_comp, ← Category.assoc, ← alp_nat X Y Z h h', Category.assoc, Iso.hom_inv_id,
    Category.comp_id]
end

@[reassoc] theorem tri {A B C : V} (M : D.H A B) (N : D.H B C) :
    (alp M (D.unit B) N).hom ≫ hh (𝟙 (S M)) (lam N).hom rfl =
      hh (rho M).hom (𝟙 (S N)) rfl := by
  have := congrArg mm (hD.out.triangle M N)
  rw [mm_seq] at this
  exact this

theorem pent {A B C E F : V} (M : D.H A B) (N : D.H B C) (P : D.H C E) (Q : D.H E F) :
    hh (alp M N P).hom (𝟙 (S Q)) rfl ≫ (alp M (D.mul N P) Q).hom ≫
      hh (𝟙 (S M)) (alp N P Q).hom rfl =
    (alp (D.mul M N) P Q).hom ≫ (alp M N (D.mul P Q)).hom := by
  have := congrArg mm (hD.out.pentagon M N P Q)
  rw [mm_seq, mm_seq, mm_seq, Category.assoc] at this
  exact this

theorem hh_un_inj {A B : V} {M N : D.H A B} {F G : S M ⟶ S N} (hF : 𝟙 A = fL F) (hG : 𝟙 A = fL G)
    (e : hh (𝟙 (S (D.unit A))) F hF = hh (𝟙 (S (D.unit A))) G hG) : F = G := by
  have h1 := lam_nat F (𝟙 A) hF
  have h2 := lam_nat G (𝟙 A) hG
  rw [← cancel_epi (lam M).hom, ← h1, ← h2]
  congr 1
  exact (hh_congr _ (un_id A) rfl).trans (e.trans (hh_congr _ (un_id A) rfl).symm)

theorem hh_inj_un {A B : V} {M N : D.H A B} {F G : S M ⟶ S N} (hF : fR F = 𝟙 B) (hG : fR G = 𝟙 B)
    (e : hh F (𝟙 (S (D.unit B))) hF = hh G (𝟙 (S (D.unit B))) hG) : F = G := by
  have h1 := rho_nat F (𝟙 B) hF
  have h2 := rho_nat G (𝟙 B) hG
  rw [← cancel_epi (rho M).hom, ← h1, ← h2]
  congr 1
  exact (hh_congr _ rfl (un_id B)).trans (e.trans (hh_congr _ rfl (un_id B)).symm)

theorem hh_epi {A B C : V} {M P : D.H A B} (N : D.H B C) {F : S M ⟶ S P} {F' : S P ⟶ S M}
    (h : fR F = 𝟙 B) (h' : fR F' = 𝟙 B) (e : F' ≫ F = 𝟙 _) : Epi (hh F (𝟙 (S N)) h) := by
  have : hh F' (𝟙 (S N)) h' ≫ hh F (𝟙 (S N)) h = 𝟙 _ := by
    rw [hh_comp, hh_congr _ e (Category.comp_id _)]; exact hh_id _ _
  exact SplitEpi.epi ⟨_, this⟩

theorem hh_epi' {A B C : V} (N : D.H A B) {M P : D.H B C} {F : S M ⟶ S P} {F' : S P ⟶ S M}
    (h : 𝟙 B = fL F) (h' : 𝟙 B = fL F') (e : F' ≫ F = 𝟙 _) : Epi (hh (𝟙 (S N)) F h) := by
  have : hh (𝟙 (S N)) F' h' ≫ hh (𝟙 (S N)) F h = 𝟙 _ := by
    rw [hh_comp, hh_congr _ (Category.comp_id _) e]; exact hh_id _ _
  exact SplitEpi.epi ⟨_, this⟩

/-- Kelly's left unit coherence. -/
theorem kelly1 {A B C : V} (M : D.H A B) (N : D.H B C) :
    (alp (D.unit A) M N).hom ≫ (lam (D.mul M N)).hom = hh (lam M).hom (𝟙 (S N)) rfl := by
  apply hh_un_inj (by simp) (by simp)
  have := hh_epi N (F := (alp (D.unit A) (D.unit A) M).hom) (F' := (alp (D.unit A) (D.unit A) M).inv)
    rfl rfl (Iso.inv_hom_id _)
  rw [← cancel_epi (hh (alp (D.unit A) (D.unit A) M).hom (𝟙 (S N)) rfl ≫
    (alp (D.unit A) (D.mul (D.unit A) M) N).hom)]
  have e1 : hh (𝟙 (S (D.unit A))) ((alp (D.unit A) M N).hom ≫ (lam (D.mul M N)).hom) (by simp) =
      hh (𝟙 _) (alp (D.unit A) M N).hom rfl ≫ hh (𝟙 (S (D.unit A))) (lam (D.mul M N)).hom rfl := by
    rw [hh_comp]; exact hh_congr _ (Category.comp_id _).symm rfl
  rw [e1, Category.assoc]
  have p := pent (D.unit A) (D.unit A) M N
  have p' := congrArg (· ≫ hh (𝟙 (S (D.unit A))) (lam (D.mul M N)).hom rfl) p
  simp only [Category.assoc] at p'
  rw [p', tri, Category.assoc, ← alp_nat (𝟙 _) (lam M).hom (𝟙 (S N)) rfl rfl, hh_comp_assoc,
    hh_congr _ (tri _ M) rfl, hh_congr _ rfl (Category.comp_id _),
    ← hh_congr (F := hh (rho (D.unit A)).hom (𝟙 (S M)) rfl) (by simp) rfl rfl,
    alp_nat (rho (D.unit A)).hom (𝟙 (S M)) (𝟙 (S N)) rfl rfl]
  congr 1
  exact hh_congr _ rfl (hh_id M N).symm

/-- Kelly's right unit coherence. -/
theorem kelly2 {A B C : V} (M : D.H A B) (N : D.H B C) :
    (alp M N (D.unit C)).hom ≫ hh (𝟙 (S M)) (rho N).hom rfl = (rho (D.mul M N)).hom := by
  apply hh_inj_un (by simp) (by simp)
  rw [← cancel_mono (alp M N (D.unit C)).hom]
  have e1 : hh ((alp M N (D.unit C)).hom ≫ hh (𝟙 (S M)) (rho N).hom rfl)
      (𝟙 (S (D.unit C))) (by simp) =
      hh (alp M N (D.unit C)).hom (𝟙 _) rfl ≫
        hh (hh (𝟙 (S M)) (rho N).hom rfl) (𝟙 (S (D.unit C))) rfl := by
    rw [hh_comp]; exact hh_congr _ rfl (Category.comp_id _).symm
  have e2 : hh (𝟙 (S M)) (hh (rho N).hom (𝟙 (S (D.unit C))) rfl) rfl =
      hh (𝟙 (S M)) (alp N (D.unit C) (D.unit C)).hom rfl ≫
        hh (𝟙 (S M)) (hh (𝟙 (S N)) (lam (D.unit C)).hom rfl) rfl := by
    rw [hh_comp]; exact hh_congr _ (Category.comp_id _).symm (tri _ _).symm
  have p := congrArg (· ≫ hh (𝟙 (S M)) (hh (𝟙 (S N)) (lam (D.unit C)).hom rfl) rfl)
    (pent M N (D.unit C) (D.unit C))
  simp only [Category.assoc] at p
  rw [e1, Category.assoc, alp_nat (𝟙 (S M)) (rho N).hom (𝟙 _) rfl rfl, e2, p,
    ← alp_nat (𝟙 (S M)) (𝟙 (S N)) (lam (D.unit C)).hom rfl rfl, ← tri, Category.assoc]
  congr 2
  exact hh_congr _ (hh_id M N) rfl

theorem lam_unit (A : V) : (lam (D.unit A)).hom = (rho (D.unit A)).hom := by
  apply hh_inj_un (by simp) (by simp)
  rw [← kelly1, ← tri]
  congr 1
  have h := lam_nat (lam (D.unit A)).hom (𝟙 A) rfl
  rw [cancel_mono] at h
  rw [← h]
  exact hh_congr _ (un_id A) rfl

theorem lam_unit' (A : V) : (lam (D.unit A)).inv = (rho (D.unit A)).inv := by
  have h : lam (D.unit A) = rho (D.unit A) := Iso.ext (lam_unit A)
  rw [h]

/-! ### Companions and conjoints in the category of squares -/

theorem comp_v {A B : V} {f : A ⟶ B} {M : D.H A B} (c : Companion D f M) :
    mm c.unit ≫ mm c.counit = un f :=
  (mm_heq (Category.id_comp f) (Category.comp_id f)).2 c.vertical

theorem comp_h {A B : V} {f : A ⟶ B} {M : D.H A B} (c : Companion D f M) :
    (lam M).inv ≫ hh (mm c.unit) (mm c.counit) rfl ≫ (rho M).hom = 𝟙 _ := by
  have := congrArg mm c.horizontal
  rw [mm_seq, mm_seq, Category.assoc] at this
  exact this

theorem conj_v {A B : V} {f : A ⟶ B} {N : D.H B A} (c : Conjoint D f N) :
    mm c.unit ≫ mm c.counit = un f :=
  (mm_heq (Category.comp_id f) (Category.id_comp f)).2 c.vertical

theorem conj_h {A B : V} {f : A ⟶ B} {N : D.H B A} (c : Conjoint D f N) :
    (rho N).inv ≫ hh (mm c.counit) (mm c.unit) rfl ≫ (lam N).hom = 𝟙 _ := by
  have := congrArg mm c.horizontal
  rw [mm_seq, mm_seq, Category.assoc] at this
  exact this

theorem comp_mk {A B : V} {f : A ⟶ B} {M : D.H A B} (q : S (D.unit A) ⟶ S M)
    (p : S M ⟶ S (D.unit B)) (q1 : fL q = 𝟙 A) (q2 : fR q = f) (p1 : fL p = f) (p2 : fR p = 𝟙 B)
    (h1 : q ≫ p = un f)
    (h2 : (lam M).inv ≫ hh q p (q2.trans p1.symm) ≫ (rho M).hom = 𝟙 _) :
    Nonempty (Companion D f M) := by
  obtain ⟨a, b, c⟩ := q
  obtain ⟨a', b', c'⟩ := p
  change a = _ at q1
  change b = _ at q2
  change a' = _ at p1
  change b' = _ at p2
  subst q1; subst q2; subst p1; subst p2
  refine ⟨⟨c', c, (mm_heq (Category.id_comp _) (Category.comp_id _)).1 h1, mm_inj.1 ?_⟩⟩
  rw [mm_seq, mm_seq, Category.assoc]
  exact h2

theorem conj_mk {A B : V} {f : A ⟶ B} {N : D.H B A} (q : S (D.unit A) ⟶ S N)
    (p : S N ⟶ S (D.unit B)) (q1 : fL q = f) (q2 : fR q = 𝟙 A) (p1 : fL p = 𝟙 B) (p2 : fR p = f)
    (h1 : q ≫ p = un f)
    (h2 : (rho N).inv ≫ hh p q (p2.trans q1.symm) ≫ (lam N).hom = 𝟙 _) :
    Nonempty (Conjoint D f N) := by
  obtain ⟨a, b, c⟩ := q
  obtain ⟨a', b', c'⟩ := p
  change a = _ at q1
  change b = _ at q2
  change a' = _ at p1
  change b' = _ at p2
  subst q1; subst q2; subst p1; subst p2
  refine ⟨⟨c', c, (mm_heq (Category.comp_id _) (Category.id_comp _)).1 h1, mm_inj.1 ?_⟩⟩
  rw [mm_seq, mm_seq, Category.assoc]
  exact h2

/-! ### Cartesian morphisms -/

/-- Joint cartesian morphisms. -/
def ICart {X Y : Ob D} (F : X ⟶ Y) : Prop :=
  ∀ (T : Ob D) (h : T.l ⟶ X.l) (k : T.r ⟶ X.r) (G : T ⟶ Y),
    fL G = h ≫ fL F → fR G = k ≫ fR F → ∃! C : T ⟶ X, fL C = h ∧ fR C = k ∧ C ≫ F = G

/-- Joint opcartesian morphisms. -/
def ICocart {X Y : Ob D} (F : X ⟶ Y) : Prop :=
  ∀ (T : Ob D) (h : Y.l ⟶ T.l) (k : Y.r ⟶ T.r) (G : X ⟶ T),
    fL G = fL F ≫ h → fR G = fR F ≫ k → ∃! C : Y ⟶ T, fL C = h ∧ fR C = k ∧ F ≫ C = G

theorem ICart.comp {X Y Z : Ob D} {F : X ⟶ Y} {G : Y ⟶ Z} (hF : ICart F) (hG : ICart G) :
    ICart (F ≫ G) := by
  intro T h k K h1 h2
  obtain ⟨C, ⟨c1, c2, c3⟩, cu⟩ := hG T (h ≫ fL F) (k ≫ fR F) K (by simpa using h1) (by simpa using h2)
  obtain ⟨E, ⟨e1, e2, e3⟩, eu⟩ := hF T h k C c1 c2
  refine ⟨E, ⟨e1, e2, by rw [← Category.assoc, e3, c3]⟩, ?_⟩
  rintro E' ⟨e1', e2', e3'⟩
  exact eu E' ⟨e1', e2', cu _ ⟨by simp [e1'], by simp [e2'], by rw [Category.assoc, e3']⟩⟩

theorem ICocart.comp {X Y Z : Ob D} {F : X ⟶ Y} {G : Y ⟶ Z} (hF : ICocart F) (hG : ICocart G) :
    ICocart (F ≫ G) := by
  intro T h k K h1 h2
  obtain ⟨C, ⟨c1, c2, c3⟩, cu⟩ := hF T (fL G ≫ h) (fR G ≫ k) K (by simpa using h1) (by simpa using h2)
  obtain ⟨E, ⟨e1, e2, e3⟩, eu⟩ := hG T h k C c1 c2
  refine ⟨E, ⟨e1, e2, by rw [Category.assoc, e3, c3]⟩, ?_⟩
  rintro E' ⟨e1', e2', e3'⟩
  exact eu E' ⟨e1', e2', cu _ ⟨by simp [e1'], by simp [e2'], by rw [← Category.assoc, e3']⟩⟩

theorem cart_iff {A B C E : V} {f : A ⟶ C} {g : B ⟶ E} {M : D.H A B} {N : D.H C E}
    (a : D.Cell f g M N) : IsCartesian D a ↔ ICart (mm a) := by
  constructor
  · rintro H ⟨P, Q, T⟩ h k ⟨g1, g2, G⟩ h1 h2
    change g1 = h ≫ f at h1
    change g2 = k ≫ g at h2
    subst h1; subst h2
    obtain ⟨c, hc, cu⟩ := H P Q h k T G
    refine ⟨mm c, ⟨rfl, rfl, congrArg mm hc⟩, ?_⟩
    rintro ⟨h', k', c'⟩ ⟨h1, h2, h3⟩
    change h' = h at h1
    change k' = k at h2
    subst h1; subst h2
    exact congrArg mm (cu c' (mm_inj.1 h3))
  · intro H P Q h k T b
    obtain ⟨⟨h', k', c⟩, ⟨h1, h2, h3⟩, cu⟩ := H (S T) h k (mm b) rfl rfl
    change h' = h at h1
    change k' = k at h2
    subst h1; subst h2
    refine ⟨c, mm_inj.1 h3, fun c' hc' => mm_inj.1 (cu (mm c') ⟨rfl, rfl, congrArg mm hc'⟩)⟩

theorem cocart_iff {A B C E : V} {f : A ⟶ C} {g : B ⟶ E} {M : D.H A B} {N : D.H C E}
    (a : D.Cell f g M N) : IsOpcartesian D a ↔ ICocart (mm a) := by
  constructor
  · rintro H ⟨P, Q, T⟩ h k ⟨g1, g2, G⟩ h1 h2
    change g1 = f ≫ h at h1
    change g2 = g ≫ k at h2
    subst h1; subst h2
    obtain ⟨c, hc, cu⟩ := H P Q h k T G
    refine ⟨mm c, ⟨rfl, rfl, congrArg mm hc⟩, ?_⟩
    rintro ⟨h', k', c'⟩ ⟨h1, h2, h3⟩
    change h' = h at h1
    change k' = k at h2
    subst h1; subst h2
    exact congrArg mm (cu c' (mm_inj.1 h3))
  · intro H P Q h k T b
    obtain ⟨⟨h', k', c⟩, ⟨h1, h2, h3⟩, cu⟩ := H (S T) h k (mm b) rfl rfl
    change h' = h at h1
    change k' = k at h2
    subst h1; subst h2
    refine ⟨c, mm_inj.1 h3, fun c' hc' => mm_inj.1 (cu (mm c') ⟨rfl, rfl, congrArg mm hc'⟩)⟩

theorem fib_of (H : ∀ (A B C E : V) (f : A ⟶ C) (g : B ⟶ E) (N : D.H C E),
    ∃ (M : D.H A B) (F : S M ⟶ S N), fL F = f ∧ fR F = g ∧ ICart F) : IsFrameFibration D := by
  intro A B C E f g N
  obtain ⟨M, ⟨f', g', a⟩, h1, h2, h3⟩ := H A B C E f g N
  change f' = f at h1
  change g' = g at h2
  subst h1; subst h2
  exact ⟨M, a, (cart_iff a).2 h3⟩

theorem opfib_of (H : ∀ (A B C E : V) (f : A ⟶ C) (g : B ⟶ E) (M : D.H A B),
    ∃ (N : D.H C E) (F : S M ⟶ S N), fL F = f ∧ fR F = g ∧ ICocart F) :
    IsFrameOpfibration D := by
  intro A B C E f g N
  obtain ⟨M, ⟨f', g', a⟩, h1, h2, h3⟩ := H A B C E f g N
  change f' = f at h1
  change g' = g at h2
  subst h1; subst h2
  exact ⟨M, a, (cocart_iff a).2 h3⟩

/-! ### Fibration or opfibration gives companions and conjoints -/

theorem comp_of_fib (H : IsFrameFibration D) : HasCompanions D := by
  intro A B f
  obtain ⟨M, a, ha⟩ := H A B B B f (𝟙 B) (D.unit B)
  rw [cart_iff] at ha
  refine ⟨M, ?_⟩
  obtain ⟨q, ⟨q1, q2, q3⟩, -⟩ := ha (S (D.unit A)) (𝟙 A) f (un f) (by simp) (by simp)
  refine comp_mk q (mm a) q1 q2 rfl rfl q3 ?_
  obtain ⟨z, -, zu⟩ := ha (S M) (𝟙 A) (𝟙 B) (mm a) (by simp) (by simp)
  refine (zu _ ⟨by simp [q1], by simp, ?_⟩).trans (zu _ ⟨rfl, rfl, Category.id_comp _⟩).symm
  rw [Category.assoc, Category.assoc, ← rho_nat (mm a) (𝟙 B) rfl, hh_comp_assoc,
    hh_congr (F' := un f) (G' := mm a) _ q3 (by rw [un_id, Category.comp_id]),
    ← lam_unit, lam_nat (mm a) f rfl, Iso.inv_hom_id_assoc]

theorem conj_of_fib (H : IsFrameFibration D) : HasConjoints D := by
  intro A B f
  obtain ⟨N, a, ha⟩ := H B A B B (𝟙 B) f (D.unit B)
  rw [cart_iff] at ha
  refine ⟨N, ?_⟩
  obtain ⟨q, ⟨q1, q2, q3⟩, -⟩ := ha (S (D.unit A)) f (𝟙 A) (un f) (by simp) (by simp)
  refine conj_mk q (mm a) q1 q2 rfl rfl q3 ?_
  obtain ⟨z, -, zu⟩ := ha (S N) (𝟙 B) (𝟙 A) (mm a) (by simp) (by simp)
  refine (zu _ ⟨by simp, by simp [q2], ?_⟩).trans (zu _ ⟨rfl, rfl, Category.id_comp _⟩).symm
  rw [Category.assoc, Category.assoc, ← lam_nat (mm a) (𝟙 B) rfl, hh_comp_assoc,
    hh_congr (F' := mm a) (G' := un f) _ (by rw [un_id, Category.comp_id]) q3,
    lam_unit, rho_nat (mm a) f rfl, Iso.inv_hom_id_assoc]

theorem comp_of_opfib (H : IsFrameOpfibration D) : HasCompanions D := by
  intro A B f
  obtain ⟨M, a, ha⟩ := H A A A B (𝟙 A) f (D.unit A)
  rw [cocart_iff] at ha
  refine ⟨M, ?_⟩
  obtain ⟨p, ⟨p1, p2, p3⟩, -⟩ := ha (S (D.unit B)) f (𝟙 B) (un f) (by simp) (by simp)
  refine comp_mk (mm a) p rfl rfl p1 p2 p3 ?_
  obtain ⟨z, -, zu⟩ := ha (S M) (𝟙 A) (𝟙 B) (mm a) (by simp) (by simp)
  refine (zu _ ⟨by simp, by simp [p2], ?_⟩).trans (zu _ ⟨rfl, rfl, Category.comp_id _⟩).symm
  rw [← lam_nat'_assoc (mm a) (𝟙 A) rfl, hh_comp_assoc,
    hh_congr (F' := mm a) (G' := un f) _ (by rw [un_id, Category.id_comp]) p3,
    rho_nat (mm a) f rfl, lam_unit', Iso.inv_hom_id_assoc]

theorem conj_of_opfib (H : IsFrameOpfibration D) : HasConjoints D := by
  intro A B f
  obtain ⟨N, a, ha⟩ := H A A B A f (𝟙 A) (D.unit A)
  rw [cocart_iff] at ha
  refine ⟨N, ?_⟩
  obtain ⟨p, ⟨p1, p2, p3⟩, -⟩ := ha (S (D.unit B)) (𝟙 B) f (un f) (by simp) (by simp)
  refine conj_mk (mm a) p rfl rfl p1 p2 p3 ?_
  obtain ⟨z, -, zu⟩ := ha (S N) (𝟙 B) (𝟙 A) (mm a) (by simp) (by simp)
  refine (zu _ ⟨by simp [p1], by simp, ?_⟩).trans (zu _ ⟨rfl, rfl, Category.comp_id _⟩).symm
  rw [← rho_nat'_assoc (mm a) (𝟙 A) rfl, hh_comp_assoc,
    hh_congr (F' := un f) (G' := mm a) _ p3 (by rw [un_id, Category.id_comp]),
    lam_nat (mm a) f rfl, ← lam_unit', Iso.inv_hom_id_assoc]

/-! ### Companions and conjoints give all lifts -/

theorem lam_mul_inv {A B C : V} (M : D.H A B) (N : D.H B C) : (lam (D.mul M N)).inv =
    hh (lam M).inv (𝟙 (S N)) rfl ≫ (alp (D.unit A) M N).hom := by
  rw [← cancel_mono (lam (D.mul M N)).hom, Iso.inv_hom_id, Category.assoc, kelly1, hh_comp,
    hh_congr _ (Iso.inv_hom_id _) (Category.comp_id _)]
  exact (hh_id _ _).symm

theorem rho_mul_inv {A B C : V} (M : D.H A B) (N : D.H B C) : (rho (D.mul M N)).inv =
    hh (𝟙 (S M)) (rho N).inv rfl ≫ (alp M N (D.unit C)).inv := by
  rw [← cancel_mono (rho (D.mul M N)).hom, Iso.inv_hom_id, Category.assoc, ← kelly2,
    Iso.inv_hom_id_assoc, hh_comp, hh_congr _ (Category.comp_id _) (Iso.inv_hom_id _)]
  exact (hh_id _ _).symm

theorem tri' {A B C : V} (M : D.H A B) (N : D.H B C) :
    (alp M (D.unit B) N).inv ≫ hh (rho M).hom (𝟙 (S N)) rfl =
      hh (𝟙 (S M)) (lam N).hom rfl := by
  rw [← tri, Iso.inv_hom_id_assoc]

theorem tri_inv {A B C : V} (M : D.H A B) (N : D.H B C) :
    hh (rho M).inv (𝟙 (S N)) rfl ≫ (alp M (D.unit B) N).hom =
      hh (𝟙 (S M)) (lam N).inv rfl := by
  have e : hh (𝟙 (S M)) (lam N).inv rfl ≫ hh (𝟙 (S M)) (lam N).hom rfl = 𝟙 _ := by
    rw [hh_comp, hh_congr _ (Category.comp_id _) (Iso.inv_hom_id _)]; exact hh_id _ _
  have e' : hh (𝟙 (S M)) (lam N).hom rfl ≫ hh (𝟙 (S M)) (lam N).inv rfl = 𝟙 _ := by
    rw [hh_comp, hh_congr _ (Category.comp_id _) (Iso.hom_inv_id _)]; exact hh_id _ _
  have : Mono (hh (𝟙 (S M)) (lam N).hom rfl) := SplitMono.mono ⟨_, e'⟩
  rw [← cancel_mono (hh (𝟙 (S M)) (lam N).hom rfl), e, Category.assoc, tri, hh_comp,
    hh_congr _ (Iso.inv_hom_id _) (Category.comp_id _)]
  exact hh_id _ _

theorem tri_inv' {A B C : V} (M : D.H A B) (N : D.H B C) :
    hh (𝟙 (S M)) (lam N).inv rfl ≫ (alp M (D.unit B) N).inv =
      hh (rho M).inv (𝟙 (S N)) rfl := by
  rw [← tri_inv, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Pullback along the left frame. -/
theorem cart_left {A B E : V} {f : A ⟶ B} {M : D.H A B} (c : Companion D f M) (N : D.H B E) :
    ICart (hh (mm c.counit) (𝟙 (S N)) rfl ≫ (lam N).hom) := by
  have zig : (lam (D.mul M N)).inv ≫ hh (mm c.unit)
      (hh (mm c.counit) (𝟙 (S N)) rfl ≫ (lam N).hom) (by simp) = 𝟙 _ := by
    have e : hh (mm c.unit) (hh (mm c.counit) (𝟙 (S N)) rfl ≫ (lam N).hom) (by simp) =
        hh (mm c.unit) (hh (mm c.counit) (𝟙 (S N)) rfl) rfl ≫
          hh (𝟙 (S M)) (lam N).hom rfl := by
      rw [hh_comp]; exact hh_congr _ (Category.comp_id _).symm rfl
    rw [lam_mul_inv, e, Category.assoc, ← alp_nat_assoc (mm c.unit) (mm c.counit) (𝟙 _) rfl rfl,
      tri, hh_comp, hh_comp, hh_congr (F' := 𝟙 _) (G' := 𝟙 _) _ (comp_h c) (by simp)]
    exact hh_id _ _
  rintro ⟨P, Q, T⟩ h k G h1 h2
  have h1' : fL G = h ≫ f := by simpa using h1
  have h2' : fR G = k := by simpa using h2
  refine ⟨(lam T).inv ≫ hh (un h ≫ mm c.unit) G (by simp [h1']), ⟨by simp, by simp [h2'], ?_⟩, ?_⟩
  · rw [Category.assoc, hh_comp_assoc, hh_congr (F' := un (h ≫ f)) (G' := G) _
      (by rw [Category.assoc, comp_v, un_comp]) (Category.comp_id _), lam_nat G _ h1'.symm,
      Iso.inv_hom_id_assoc]
  · rintro C ⟨c1, c2, c3⟩
    subst c3
    rw [← hh_comp (un h) C c1.symm (mm c.unit) _ (by simp), lam_nat'_assoc C h c1.symm, zig,
      Category.comp_id]

/-- Pullback along the right frame. -/
theorem cart_right {B E C : V} {g : B ⟶ E} {K : D.H E B} (c : Conjoint D g K) (N : D.H C E) :
    ICart (hh (𝟙 (S N)) (mm c.counit) rfl ≫ (rho N).hom) := by
  have zig : (rho (D.mul N K)).inv ≫ hh (hh (𝟙 (S N)) (mm c.counit) rfl ≫ (rho N).hom)
      (mm c.unit) (by simp) = 𝟙 _ := by
    have e : hh (hh (𝟙 (S N)) (mm c.counit) rfl ≫ (rho N).hom) (mm c.unit) (by simp) =
        hh (hh (𝟙 (S N)) (mm c.counit) rfl) (mm c.unit) rfl ≫
          hh (rho N).hom (𝟙 (S K)) rfl := by
      rw [hh_comp]; exact hh_congr _ rfl (Category.comp_id _).symm
    rw [rho_mul_inv, e, Category.assoc, ← alp_nat'_assoc (𝟙 _) (mm c.counit) (mm c.unit) rfl rfl,
      tri', hh_comp, hh_comp, hh_congr (F' := 𝟙 _) (G' := 𝟙 _) _ (by simp) (conj_h c)]
    exact hh_id _ _
  rintro ⟨P, Q, T⟩ h k G h1 h2
  have h1' : fL G = h := by simpa using h1
  have h2' : fR G = k ≫ g := by simpa using h2
  refine ⟨(rho T).inv ≫ hh G (un k ≫ mm c.unit) (by simp [h2']), ⟨by simp [h1'], by simp, ?_⟩, ?_⟩
  · rw [Category.assoc, hh_comp_assoc, hh_congr (F' := G) (G' := un (k ≫ g)) _
      (Category.comp_id _) (by rw [Category.assoc, conj_v, un_comp]), rho_nat G _ h2',
      Iso.inv_hom_id_assoc]
  · rintro C ⟨c1, c2, c3⟩
    subst c3
    rw [← hh_comp C (un k) c2 _ (mm c.unit) (by simp), rho_nat'_assoc C k c2, zig,
      Category.comp_id]

/-- Pushforward along the left frame. -/
theorem cocart_left {A B C : V} {f : A ⟶ C} {K : D.H C A} (c : Conjoint D f K) (M : D.H A B) :
    ICocart ((lam M).inv ≫ hh (mm c.unit) (𝟙 (S M)) rfl) := by
  have zig : hh (mm c.counit) ((lam M).inv ≫ hh (mm c.unit) (𝟙 (S M)) rfl) (by simp) ≫
      (lam (D.mul K M)).hom = 𝟙 _ := by
    have e : hh (mm c.counit) ((lam M).inv ≫ hh (mm c.unit) (𝟙 (S M)) rfl) (by simp) =
        hh (𝟙 (S K)) (lam M).inv rfl ≫ hh (mm c.counit) (hh (mm c.unit) (𝟙 (S M)) rfl) rfl := by
      rw [hh_comp]; exact hh_congr _ (Category.id_comp _).symm rfl
    rw [e, ← tri_inv, Category.assoc, Category.assoc,
      ← alp_nat_assoc (mm c.counit) (mm c.unit) (𝟙 _) rfl rfl,
      kelly1, hh_comp, hh_comp, hh_congr (F' := 𝟙 _) (G' := 𝟙 _) _ (conj_h c) (by simp)]
    exact hh_id _ _
  rintro ⟨P, Q, T⟩ h k G h1 h2
  have h1' : fL G = f ≫ h := by simpa using h1
  have h2' : fR G = k := by simpa using h2
  refine ⟨hh (mm c.counit ≫ un h) G (by simp [h1']) ≫ (lam T).hom,
    ⟨by simp, by simp [h2'], ?_⟩, ?_⟩
  · rw [Category.assoc, hh_comp_assoc, hh_congr (F' := un (f ≫ h)) (G' := G) _
      (by rw [← Category.assoc, conj_v, un_comp]) (Category.id_comp _), lam_nat G _ h1'.symm,
      Iso.inv_hom_id_assoc]
  · rintro C ⟨c1, c2, c3⟩
    subst c3
    rw [← hh_comp (mm c.counit) _ (by simp) (un h) C c1.symm, Category.assoc,
      lam_nat C h c1.symm, reassoc_of% zig]

/-- Pushforward along the right frame. -/
theorem cocart_right {A B E : V} {g : B ⟶ E} {K : D.H B E} (c : Companion D g K) (M : D.H A B) :
    ICocart ((rho M).inv ≫ hh (𝟙 (S M)) (mm c.unit) rfl) := by
  have zig : hh ((rho M).inv ≫ hh (𝟙 (S M)) (mm c.unit) rfl) (mm c.counit) (by simp) ≫
      (rho (D.mul M K)).hom = 𝟙 _ := by
    have e : hh ((rho M).inv ≫ hh (𝟙 (S M)) (mm c.unit) rfl) (mm c.counit) (by simp) =
        hh (rho M).inv (𝟙 (S K)) rfl ≫ hh (hh (𝟙 (S M)) (mm c.unit) rfl) (mm c.counit) rfl := by
      rw [hh_comp]; exact hh_congr _ rfl (Category.id_comp _).symm
    rw [e, ← tri_inv', Category.assoc, Category.assoc,
      ← alp_nat'_assoc (𝟙 _) (mm c.unit) (mm c.counit) rfl rfl,
      ← kelly2, Iso.inv_hom_id_assoc, hh_comp, hh_comp, hh_congr (F' := 𝟙 _) (G' := 𝟙 _) _ (by simp) (comp_h c)]
    exact hh_id _ _
  rintro ⟨P, Q, T⟩ h k G h1 h2
  have h1' : fL G = h := by simpa using h1
  have h2' : fR G = g ≫ k := by simpa using h2
  refine ⟨hh G (mm c.counit ≫ un k) (by simp [h2']) ≫ (rho T).hom,
    ⟨by simp [h1'], by simp, ?_⟩, ?_⟩
  · rw [Category.assoc, hh_comp_assoc, hh_congr (F' := G) (G' := un (g ≫ k)) _
      (Category.id_comp _) (by rw [← Category.assoc, comp_v, un_comp]), rho_nat G _ h2',
      Iso.inv_hom_id_assoc]
  · rintro C ⟨c1, c2, c3⟩
    subst c3
    rw [← hh_comp _ (mm c.counit) (by simp) C (un k) c2, Category.assoc,
      rho_nat C k c2, reassoc_of% zig]

theorem fib_of_cc (h1 : HasCompanions D) (h2 : HasConjoints D) : IsFrameFibration D := by
  refine fib_of ?_
  intro A B C E f g N
  obtain ⟨M, ⟨c⟩⟩ := h1 A C f
  obtain ⟨K, ⟨j⟩⟩ := h2 B E g
  exact ⟨_, _, by simp, by simp, (cart_left c (D.mul N K)).comp (cart_right j N)⟩

theorem opfib_of_cc (h1 : HasCompanions D) (h2 : HasConjoints D) : IsFrameOpfibration D := by
  refine opfib_of ?_
  intro A B C E f g M
  obtain ⟨K, ⟨j⟩⟩ := h2 A C f
  obtain ⟨L, ⟨c⟩⟩ := h1 B E g
  exact ⟨_, _, by simp, by simp, (cocart_left j M).comp (cocart_right c (D.mul K M))⟩

theorem fib_iff : IsFrameFibration D ↔ HasCompanions D ∧ HasConjoints D :=
  ⟨fun h => ⟨comp_of_fib h, conj_of_fib h⟩, fun h => fib_of_cc h.1 h.2⟩

theorem opfib_iff : IsFrameOpfibration D ↔ HasCompanions D ∧ HasConjoints D :=
  ⟨fun h => ⟨comp_of_opfib h, conj_of_opfib h⟩, fun h => opfib_of_cc h.1 h.2⟩

theorem dual1 {A B : V} {f : A ⟶ B} {M : D.H A B} {N : D.H B A} (c : Companion D f M)
    (j : Conjoint D f N) :
    (lam M).inv ≫ hh (mm (baseCoevaluation D c j)) (𝟙 (S M)) rfl ≫ (alp M N M).hom ≫
      hh (𝟙 (S M)) (mm (baseEvaluation D c j)) rfl ≫ (rho M).hom = 𝟙 _ := by
  have e1 : mm (baseCoevaluation D c j) =
      (lam (D.unit A)).inv ≫ hh (mm c.unit) (mm j.unit) rfl := by
    unfold baseCoevaluation; rw [mm_seq]; rfl
  have e2 : mm (baseEvaluation D c j) =
      hh (mm j.counit) (mm c.counit) rfl ≫ (lam (D.unit B)).hom := by
    unfold baseEvaluation; rw [mm_seq]; rfl
  have a1 : hh (mm (baseCoevaluation D c j)) (𝟙 (S M)) rfl =
      hh (rho (D.unit A)).inv (𝟙 (S M)) rfl ≫ hh (hh (mm c.unit) (mm j.unit) rfl) (𝟙 (S M)) rfl := by
    rw [hh_comp]; exact hh_congr _ (by rw [e1, lam_unit']) (Category.comp_id _).symm
  have a2 : hh (mm c.unit) (hh (mm j.unit) (𝟙 (S M)) rfl) rfl ≫
      hh (𝟙 (S M)) (mm (baseEvaluation D c j)) rfl =
      hh (𝟙 _) (lam M).hom rfl ≫ hh (mm c.unit) (mm c.counit) rfl := by
    rw [hh_comp, hh_comp]
    refine hh_congr _ (by simp) ?_
    rw [e2, hh_comp_assoc, ← lam_nat (mm c.counit) f rfl]
    congr 1
    exact hh_congr _ (conj_v j) (Category.id_comp _)
  have b : hh (𝟙 (S (D.unit A))) (lam M).inv rfl ≫ hh (𝟙 (S (D.unit A))) (lam M).hom rfl =
      𝟙 _ := by
    rw [hh_comp, hh_congr _ (Category.comp_id _) (Iso.inv_hom_id _)]; exact hh_id _ _
  rw [a1, Category.assoc, alp_nat_assoc (mm c.unit) (mm j.unit) (𝟙 _) rfl rfl,
    reassoc_of% a2, reassoc_of% (tri_inv (D.unit A) M), reassoc_of% b]
  exact comp_h c

theorem dual2 {A B : V} {f : A ⟶ B} {M : D.H A B} {N : D.H B A} (c : Companion D f M)
    (j : Conjoint D f N) :
    (rho N).inv ≫ hh (𝟙 (S N)) (mm (baseCoevaluation D c j)) rfl ≫ (alp N M N).inv ≫
      hh (mm (baseEvaluation D c j)) (𝟙 (S N)) rfl ≫ (lam N).hom = 𝟙 _ := by
  have e1 : mm (baseCoevaluation D c j) =
      (lam (D.unit A)).inv ≫ hh (mm c.unit) (mm j.unit) rfl := by
    unfold baseCoevaluation; rw [mm_seq]; rfl
  have e2 : mm (baseEvaluation D c j) =
      hh (mm j.counit) (mm c.counit) rfl ≫ (rho (D.unit B)).hom := by
    unfold baseEvaluation; rw [mm_seq, ← lam_unit]; rfl
  have a1 : hh (𝟙 (S N)) (mm (baseCoevaluation D c j)) rfl =
      hh (𝟙 (S N)) (lam (D.unit A)).inv rfl ≫ hh (𝟙 (S N)) (hh (mm c.unit) (mm j.unit) rfl) rfl := by
    rw [hh_comp]; exact hh_congr _ (Category.comp_id _).symm e1
  have a2 : hh (hh (𝟙 (S N)) (mm c.unit) rfl) (mm j.unit) rfl ≫
      hh (mm (baseEvaluation D c j)) (𝟙 (S N)) rfl =
      hh (rho N).hom (𝟙 _) rfl ≫ hh (mm j.counit) (mm j.unit) rfl := by
    rw [hh_comp, hh_comp]
    refine hh_congr _ ?_ (by simp)
    rw [e2, hh_comp_assoc, ← rho_nat (mm j.counit) f rfl]
    congr 1
    exact hh_congr _ (Category.id_comp _) (comp_v c)
  have b : hh (rho N).inv (𝟙 (S (D.unit A))) rfl ≫ hh (rho N).hom (𝟙 (S (D.unit A))) rfl =
      𝟙 _ := by
    rw [hh_comp, hh_congr _ (Iso.inv_hom_id _) (Category.comp_id _)]; exact hh_id _ _
  rw [a1, Category.assoc, alp_nat'_assoc (𝟙 _) (mm c.unit) (mm j.unit) rfl rfl,
    reassoc_of% a2, reassoc_of% (tri_inv' N (D.unit A)), reassoc_of% b]
  exact conj_h j

theorem dual_pair {A B : V} {f : A ⟶ B} {M : D.H A B} {N : D.H B A} (c : Companion D f M)
    (j : Conjoint D f N) :
    IsDualPair D M N (baseCoevaluation D c j) (baseEvaluation D c j) := by
  constructor
  · rw [← mm_inj, mm_seq, mm_seq, mm_seq, mm_seq]
    simp only [Category.assoc]
    exact dual1 c j
  · rw [← mm_inj, mm_seq, mm_seq, mm_seq, mm_seq]
    simp only [Category.assoc]
    exact dual2 c j

end
end P60Aux

theorem solution {V : Type u} [Category.{v} V]
    (D : DoubleData.{u,v,w,x} V) (hD : DoubleCoherence D) :
    IsFramed D ↔ Nonempty (PseudoConnectionPair D) ∧ Nonempty (PseudoOpConnectionPair D) := by
  have : Fact (DoubleCoherence D) := ⟨hD⟩
  refine Iff.trans P60Aux.fib_iff (and_congr ⟨fun h => ?_, fun h => ?_⟩ ⟨fun h => ?_, fun h => ?_⟩)
  · exact ⟨⟨fun {A B} f => (h A B f).choose, fun {A B} f => (h A B f).choose_spec.some⟩⟩
  · obtain ⟨P⟩ := h
    exact fun A B f => ⟨P.arrow f, ⟨P.comparison f⟩⟩
  · exact ⟨⟨fun {A B} f => (h A B f).choose, fun {A B} f => (h A B f).choose_spec.some⟩⟩
  · obtain ⟨P⟩ := h
    exact fun A B f => ⟨P.arrow f, ⟨P.comparison f⟩⟩
