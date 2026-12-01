module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.E1.Induced

set_option maxSynthPendingDepth 3

/-!
# Abstract descent of group objects along a limit system

A `LimSys` axiomatizes the situation of EGA IV₃ 8.5.2 / Stacks 0EY1: categories `C i` (of finitely
presented objects over the `i`-th stage), base change functors `T h : C i ⥤ C j`, "pull back to the
limit" functors `P i : C i ⥤ E` with natural isomorphisms `T h ⋙ P j ≅ P i`, which are *eventually
full* and *eventually faithful*.  We show that a group object `G` of `E` all of whose finiteness
data come from a stage descends to a group object at a later stage.
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Functor.LaxMonoidal
  Functor.OplaxMonoidal

namespace KLOS.E1

universe uI uC vC uE vE

/-- A limit system (see the module docstring). -/
structure LimSys (E : Type uE) [Category.{vE} E] [CartesianMonoidalCategory E]
    (I : Type uI) [Preorder I] where
  C : I → Type uC
  [cat : ∀ i, Category.{vC} (C i)]
  [cart : ∀ i, CartesianMonoidalCategory (C i)]
  T : ∀ {i j : I}, i ≤ j → C i ⥤ C j
  [tm : ∀ {i j : I} (h : i ≤ j), (T h).Monoidal]
  P : ∀ i, C i ⥤ E
  [pm : ∀ i, (P i).Monoidal]
  comp : ∀ {i j : I} (h : i ≤ j), T h ⋙ P j ≅ P i
  Good : ∀ i, C i → Prop
  good_up : ∀ {i j : I} (h : i ≤ j) {X : C i}, Good i X → Good j ((T h).obj X)
  good_tensor : ∀ {i : I} {X Y : C i}, Good i X → Good i Y → Good i (X ⊗ Y)
  good_unit : ∀ i : I, Good i (𝟙_ (C i))
  full : ∀ {i : I} {X Y : C i}, Good i X → Good i Y → ∀ f : (P i).obj X ⟶ (P i).obj Y,
    ∃ (j : I) (h : i ≤ j) (g : (T h).obj X ⟶ (T h).obj Y),
      (comp h).hom.app X ≫ f = (P j).map g ≫ (comp h).hom.app Y
  faith : ∀ {i : I} {X Y : C i}, Good i X → Good i Y → ∀ f g : X ⟶ Y,
    (P i).map f = (P i).map g → ∃ (j : I) (h : i ≤ j), (T h).map f = (T h).map g

attribute [instance] LimSys.cat LimSys.cart LimSys.tm LimSys.pm

namespace LimSys

variable {E : Type uE} [Category.{vE} E] [CartesianMonoidalCategory E]
  {I : Type uI} [Preorder I] (S : LimSys.{uI, uC, vC, uE, vE} E I) (G : E) [GrpObj G]

/-- A model of `G` at a stage. -/
structure Mod where
  k : I
  X : S.C k
  good : S.Good k X
  β : (S.P k).obj X ≅ G

variable {S G}

/-- Base change of a model to a later stage. -/
abbrev Mod.up (M : S.Mod G) {j : I} (h : M.k ≤ j) : S.Mod G :=
  ⟨j, (S.T h).obj M.X, S.good_up h M.good, (S.comp h).app M.X ≪≫ M.β⟩

@[simp] lemma Mod.up_X (M : S.Mod G) {j : I} (h : M.k ≤ j) :
    (M.up h).X = (S.T h).obj M.X := rfl
@[simp] lemma Mod.up_k (M : S.Mod G) {j : I} (h : M.k ≤ j) : (M.up h).k = j := rfl

/-- Refinement of the unit. -/
def upOne (M : S.Mod G) {j : I} (h : M.k ≤ j) (o : 𝟙_ (S.C M.k) ⟶ M.X) :
    𝟙_ (S.C j) ⟶ (M.up h).X := ε (S.T h) ≫ (S.T h).map o
/-- Refinement of the multiplication. -/
def upMul (M : S.Mod G) {j : I} (h : M.k ≤ j) (m : M.X ⊗ M.X ⟶ M.X) :
    (M.up h).X ⊗ (M.up h).X ⟶ (M.up h).X := μ (S.T h) M.X M.X ≫ (S.T h).map m
/-- Refinement of the inverse. -/
def upInv (M : S.Mod G) {j : I} (h : M.k ≤ j) (i : M.X ⟶ M.X) : (M.up h).X ⟶ (M.up h).X :=
  (S.T h).map i

theorem Mod.rel1_up (M : S.Mod G) {j : I} (h : M.k ≤ j) {o : 𝟙_ (S.C M.k) ⟶ M.X}
    (ho : Rel1 o (S.P M.k) G M.β) : Rel1 (upOne M h o) (S.P j) G (M.up h).β :=
  Rel1.up o (S.P M.k) G M.β (S.T h) (S.P j) (S.comp h) ho

theorem Mod.rel2_up (M : S.Mod G) {j : I} (h : M.k ≤ j) {m : M.X ⊗ M.X ⟶ M.X}
    (hm : Rel2 m (S.P M.k) G M.β) : Rel2 (upMul M h m) (S.P j) G (M.up h).β :=
  Rel2.up (X := M.X) m (S.P M.k) G M.β (S.T h) (S.P j) (S.comp h) hm

theorem Mod.rel3_up (M : S.Mod G) {j : I} (h : M.k ≤ j) {i : M.X ⟶ M.X}
    (hi : Rel3 i (S.P M.k) G M.β) : Rel3 (upInv M h i) (S.P j) G (M.up h).β :=
  Rel3.up i (S.P M.k) G M.β (S.T h) (S.P j) (S.comp h) hi



theorem step_one (M : S.Mod G) :
    ∃ (j : I) (h : M.k ≤ j) (o : 𝟙_ (S.C j) ⟶ (M.up h).X), Rel1 o (S.P j) G (M.up h).β := by
  obtain ⟨j, h, g, hg⟩ := S.full (S.good_unit M.k) M.good
    (η (S.P M.k) ≫ MonObj.one (X := G) ≫ M.β.inv)
  refine ⟨j, h, ε (S.T h) ≫ g, ?_⟩
  have hu : ε (S.P j) ≫ (S.P j).map (ε (S.T h)) ≫ (S.comp h).hom.app (𝟙_ _) = ε (S.P M.k) := by
    have := NatTrans.IsMonoidal.unit (τ := (S.comp h).hom)
    simpa [Functor.LaxMonoidal.comp_ε] using this
  unfold Rel1
  simp only [Iso.trans_hom, Iso.app_hom, Functor.map_comp, Category.assoc, Mod.up_X]
  rw [← reassoc_of% hg, reassoc_of% hu]
  simp

theorem step_mul (M : S.Mod G) :
    ∃ (j : I) (h : M.k ≤ j) (m : (M.up h).X ⊗ (M.up h).X ⟶ (M.up h).X),
      Rel2 m (S.P j) G (M.up h).β := by
  obtain ⟨j, h, g, hg⟩ := S.full (S.good_tensor M.good M.good) M.good
    (δ (S.P M.k) M.X M.X ≫ (M.β.hom ⊗ₘ M.β.hom) ≫ MonObj.mul (X := G) ≫ M.β.inv)
  refine ⟨j, h, μ (S.T h) M.X M.X ≫ g, ?_⟩
  have hc := NatTrans.IsMonoidal.tensor (τ := (S.comp h).hom) M.X M.X
  have hc' : μ (S.P j) ((S.T h).obj M.X) ((S.T h).obj M.X) ≫ (S.P j).map (μ (S.T h) M.X M.X) ≫
      (S.comp h).hom.app (M.X ⊗ M.X) =
        ((S.comp h).hom.app M.X ⊗ₘ (S.comp h).hom.app M.X) ≫ μ (S.P M.k) M.X M.X := by
    rw [← hc]; simp [Functor.LaxMonoidal.comp_μ]
  unfold Rel2
  simp only [Iso.trans_hom, Iso.app_hom, Functor.map_comp, Category.assoc, Mod.up_X]
  rw [← reassoc_of% hg, reassoc_of% hc']
  simp [tensorHom_comp_tensorHom_assoc]

theorem step_inv (M : S.Mod G) :
    ∃ (j : I) (h : M.k ≤ j) (i : (M.up h).X ⟶ (M.up h).X), Rel3 i (S.P j) G (M.up h).β := by
  obtain ⟨j, h, g, hg⟩ := S.full M.good M.good
    (M.β.hom ≫ GrpObj.inv (X := G) ≫ M.β.inv)
  refine ⟨j, h, g, ?_⟩
  unfold Rel3
  simp only [Iso.trans_hom, Iso.app_hom, Category.assoc, Mod.up_X]
  rw [← reassoc_of% hg]
  simp


/-- Loose group data on a model, matching the group structure of `G`. -/
structure Dat (M : S.Mod G) where
  o : 𝟙_ (S.C M.k) ⟶ M.X
  m : M.X ⊗ M.X ⟶ M.X
  i : M.X ⟶ M.X
  r1 : Rel1 o (S.P M.k) G M.β
  r2 : Rel2 m (S.P M.k) G M.β
  r3 : Rel3 i (S.P M.k) G M.β

/-- Refinement of data. -/
def Dat.up {M : S.Mod G} (D : Dat M) {j : I} (h : M.k ≤ j) : Dat (M.up h) where
  o := upOne M h D.o
  m := upMul M h D.m
  i := upInv M h D.i
  r1 := M.rel1_up h D.r1
  r2 := M.rel2_up h D.r2
  r3 := M.rel3_up h D.r3

theorem exists_dat (M : S.Mod G) : ∃ (M' : S.Mod G), Nonempty (Dat M') := by
  obtain ⟨j1, h1, o, ho⟩ := step_one M
  obtain ⟨j2, h2, m, hm⟩ := step_mul (M.up h1)
  obtain ⟨j3, h3, i, hi⟩ := step_inv ((M.up h1).up h2)
  refine ⟨(((M.up h1).up h2).up h3), ⟨{
    o := upOne ((M.up h1).up h2) h3 (upOne (M.up h1) h2 o)
    m := upMul ((M.up h1).up h2) h3 (m)
    i := i
    r1 := Mod.rel1_up _ h3 (Mod.rel1_up _ h2 ho)
    r2 := Mod.rel2_up _ h3 hm
    r3 := hi }⟩⟩

variable {M : S.Mod G}

theorem Dat.ind_axioms (D : Dat M) :
    Ax1 (ε (S.P M.k) ≫ (S.P M.k).map D.o) (μ (S.P M.k) M.X M.X ≫ (S.P M.k).map D.m) ∧
    Ax2 (ε (S.P M.k) ≫ (S.P M.k).map D.o) (μ (S.P M.k) M.X M.X ≫ (S.P M.k).map D.m) ∧
    Ax3 (μ (S.P M.k) M.X M.X ≫ (S.P M.k).map D.m) ∧
    Ax4 (ε (S.P M.k) ≫ (S.P M.k).map D.o) (μ (S.P M.k) M.X M.X ≫ (S.P M.k).map D.m)
      ((S.P M.k).map D.i) ∧
    Ax5 (ε (S.P M.k) ≫ (S.P M.k).map D.o) (μ (S.P M.k) M.X M.X ≫ (S.P M.k).map D.m)
      ((S.P M.k).map D.i) := by
  have := axioms_of_iso M.β (ε (S.P M.k) ≫ (S.P M.k).map D.o)
    (μ (S.P M.k) M.X M.X ≫ (S.P M.k).map D.m) ((S.P M.k).map D.i)
    (by rw [Category.assoc]; exact D.r1) (by rw [Category.assoc]; exact D.r2) D.r3
  exact this

/-- The five axioms of `D` (as honest equations in the stage category). -/
def Dat.A (D : Dat M) : Prop :=
  Ax1 D.o D.m ∧ Ax2 D.o D.m ∧ Ax3 D.m ∧ Ax4 D.o D.m D.i ∧ Ax5 D.o D.m D.i

theorem Dat.up_ax1 {D : Dat M} {j : I} (h : M.k ≤ j) (hD : Ax1 D.o D.m) : Ax1 (D.up h).o (D.up h).m :=
  Ax1.ind (S.T h) hD
theorem Dat.up_ax2 {D : Dat M} {j : I} (h : M.k ≤ j) (hD : Ax2 D.o D.m) : Ax2 (D.up h).o (D.up h).m :=
  Ax2.ind (S.T h) hD
theorem Dat.up_ax3 {D : Dat M} {j : I} (h : M.k ≤ j) (hD : Ax3 D.m) : Ax3 (D.up h).m :=
  Ax3.ind (S.T h) hD
theorem Dat.up_ax4 {D : Dat M} {j : I} (h : M.k ≤ j) (hD : Ax4 D.o D.m D.i) :
    Ax4 (D.up h).o (D.up h).m (D.up h).i := Ax4.ind (S.T h) hD
theorem Dat.up_ax5 {D : Dat M} {j : I} (h : M.k ≤ j) (hD : Ax5 D.o D.m D.i) :
    Ax5 (D.up h).o (D.up h).m (D.up h).i := Ax5.ind (S.T h) hD

theorem Dat.ex_ax1 (D : Dat M) : ∃ (j : I) (h : M.k ≤ j), Ax1 (D.up h).o (D.up h).m := by
  obtain ⟨a1, -⟩ := D.ind_axioms
  have key := (ind_one_mul_iff (S.P M.k) D.o D.m).1 a1
  obtain ⟨j, h, hh⟩ := S.faith (S.good_tensor (S.good_unit _) M.good) M.good _ _ key
  exact ⟨j, h, (ind_one_mul_iff (S.T h) D.o D.m).2 hh⟩

theorem Dat.ex_ax2 (D : Dat M) : ∃ (j : I) (h : M.k ≤ j), Ax2 (D.up h).o (D.up h).m := by
  obtain ⟨-, a2, -⟩ := D.ind_axioms
  have key := (ind_mul_one_iff (S.P M.k) D.o D.m).1 a2
  obtain ⟨j, h, hh⟩ := S.faith (S.good_tensor M.good (S.good_unit _)) M.good _ _ key
  exact ⟨j, h, (ind_mul_one_iff (S.T h) D.o D.m).2 hh⟩

theorem Dat.ex_ax3 (D : Dat M) : ∃ (j : I) (h : M.k ≤ j), Ax3 (D.up h).m := by
  obtain ⟨-, -, a3, -⟩ := D.ind_axioms
  have key := (ind_mul_assoc_iff (S.P M.k) D.m).1 a3
  obtain ⟨j, h, hh⟩ := S.faith (S.good_tensor (S.good_tensor M.good M.good) M.good) M.good _ _ key
  exact ⟨j, h, (ind_mul_assoc_iff (S.T h) D.m).2 hh⟩

theorem Dat.ex_ax4 (D : Dat M) : ∃ (j : I) (h : M.k ≤ j), Ax4 (D.up h).o (D.up h).m (D.up h).i := by
  obtain ⟨-, -, -, a4, -⟩ := D.ind_axioms
  have key := (ind_left_inv_iff (S.P M.k) D.o D.m D.i).1 a4
  obtain ⟨j, h, hh⟩ := S.faith M.good M.good _ _ key
  exact ⟨j, h, (ind_left_inv_iff (S.T h) D.o D.m D.i).2 hh⟩

theorem Dat.ex_ax5 (D : Dat M) : ∃ (j : I) (h : M.k ≤ j), Ax5 (D.up h).o (D.up h).m (D.up h).i := by
  obtain ⟨-, -, -, -, a5⟩ := D.ind_axioms
  have key := (ind_right_inv_iff (S.P M.k) D.o D.m D.i).1 a5
  obtain ⟨j, h, hh⟩ := S.faith M.good M.good _ _ key
  exact ⟨j, h, (ind_right_inv_iff (S.T h) D.o D.m D.i).2 hh⟩


theorem Dat.exists_A (D : Dat M) : ∃ (M' : S.Mod G) (D' : Dat M'), D'.A := by
  obtain ⟨j1, h1, a1⟩ := D.ex_ax1
  obtain ⟨j2, h2, a2⟩ := (D.up h1).ex_ax2
  obtain ⟨j3, h3, a3⟩ := ((D.up h1).up h2).ex_ax3
  obtain ⟨j4, h4, a4⟩ := (((D.up h1).up h2).up h3).ex_ax4
  obtain ⟨j5, h5, a5⟩ := ((((D.up h1).up h2).up h3).up h4).ex_ax5
  refine ⟨_, (((((D.up h1).up h2).up h3).up h4).up h5), ?_⟩
  refine ⟨?_, ?_, ?_, ?_, a5⟩
  · exact Dat.up_ax1 h5 (Dat.up_ax1 h4 (Dat.up_ax1 h3 (Dat.up_ax1 h2 a1)))
  · exact Dat.up_ax2 h5 (Dat.up_ax2 h4 (Dat.up_ax2 h3 a2))
  · exact Dat.up_ax3 h5 (Dat.up_ax3 h4 a3)
  · exact Dat.up_ax4 h5 a4

/-- **Descent of a group object**: a model of `G` carries a group structure for which the
isomorphism `β` is compatible with the group structures. -/
theorem exists_grp (M₀ : S.Mod G) :
    ∃ (M : S.Mod G) (_ : GrpObj M.X),
      Rel1 (MonObj.one (X := M.X)) (S.P M.k) G M.β ∧
      Rel2 (MonObj.mul (X := M.X)) (S.P M.k) G M.β ∧
      Rel3 (GrpObj.inv (X := M.X)) (S.P M.k) G M.β := by
  obtain ⟨M₁, ⟨D₁⟩⟩ := exists_dat M₀
  obtain ⟨M, D, a1, a2, a3, a4, a5⟩ := D₁.exists_A
  letI : GrpObj M.X :=
    { one := D.o
      mul := D.m
      one_mul := a1
      mul_one := a2
      mul_assoc := a3
      inv := D.i
      left_inv := a4
      right_inv := a5 }
  exact ⟨M, inferInstance, D.r1, D.r2, D.r3⟩

end LimSys

end KLOS.E1
