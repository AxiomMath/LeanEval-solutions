module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.E1.Abstract
public import StacksFrontier.AlgebraicGeometry.AffineStageDescent.Basic
public import StacksFrontier.AlgebraicGeometry.LimitDescentFull.Fullness
public import StacksFrontier.AlgebraicGeometry.LimitDescent.Faithfulness

set_option maxSynthPendingDepth 3

/-!
# The limit system of finitely presented schemes over a cofiltered limit of schemes

For a directed system of schemes `D : Iᵒᵖ ⥤ Scheme` with affine transition maps and QCQS stages,
with limit cone `c`, the categories `Over (D i)`, base change functors and the base change
functors to the limit form a `LimSys` (Stacks 0EY1: eventually full and faithful on finitely
presented objects).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory

universe u

namespace KLOS.E1

open AlgebraicGeometry.LimitDescent

section

variable {I : Type u} [Preorder I] (D : Iᵒᵖ ⥤ Scheme.{u}) (c : Cone D)

/-- The comparison `P_j ∘ T_{ij} ≅ P_i` on objects. -/
def compObj {i j : I} (h : i ≤ j) (X : Over (D.obj (Opposite.op i))) :
    (Over.pullback (c.π.app (Opposite.op j))).obj ((Over.pullback (D.map (homOfLE h).op)).obj X) ≅
      (Over.pullback (c.π.app (Opposite.op i))).obj X :=
  bcCompIso D c (Opposite.op i) X (Over.mk (homOfLE h).op)

theorem compObj_hom_left_fst {i j : I} (h : i ≤ j) (X : Over (D.obj (Opposite.op i))) :
    (compObj D c h X).hom.left ≫ pullback.fst X.hom (c.π.app (Opposite.op i)) =
      pullback.fst ((Over.pullback (D.map (homOfLE h).op)).obj X).hom (c.π.app (Opposite.op j)) ≫
        pullback.fst X.hom (D.map (homOfLE h).op) :=
  bcCompIso_hom_left_fst D c (Opposite.op i) X (Over.mk (homOfLE h).op)


theorem compObj_naturality {i j : I} (h : i ≤ j) {X Y : Over (D.obj (Opposite.op i))} (f : X ⟶ Y) :
    (Over.pullback (c.π.app (Opposite.op j))).map ((Over.pullback (D.map (homOfLE h).op)).map f) ≫
        (compObj D c h Y).hom =
      (compObj D c h X).hom ≫ (Over.pullback (c.π.app (Opposite.op i))).map f := by
  have hu : (pullback.fst X.hom (D.map (homOfLE h).op) ≫ f.left) ≫ Y.hom =
      pullback.snd X.hom (D.map (homOfLE h).op) ≫ D.map (homOfLE h).op := by
    rw [Category.assoc, Over.w f]; exact pullback.condition
  have := bcCompIso_hom_comp D c (Opposite.op i) X (Over.mk (homOfLE h).op) Y
    (pullback.fst X.hom (D.map (homOfLE h).op) ≫ f.left) hu
    ((Over.pullback (c.π.app (Opposite.op i))).map f) (by
      simp only [Over.pullback_map_left, pullback.lift_fst]
      exact congrArg (· ≫ f.left) (bcπ_fst D c (Opposite.op i) X (Over.mk (homOfLE h).op)))
  have e : (Over.pullback (D.map (homOfLE h).op)).map f =
      Over.homMk (pullback.lift (pullback.fst X.hom (D.map (homOfLE h).op) ≫ f.left)
        (pullback.snd X.hom (D.map (homOfLE h).op)) hu) (pullback.lift_snd _ _ _) :=
    Over.OverMorphism.ext (by simp)
  rw [e]
  exact this.symm


/-- The comparison as a natural isomorphism of functors. -/
def compNatIso {i j : I} (h : i ≤ j) :
    Over.pullback (D.map (homOfLE h).op) ⋙ Over.pullback (c.π.app (Opposite.op j)) ≅
      Over.pullback (c.π.app (Opposite.op i)) :=
  NatIso.ofComponents (fun X => compObj D c h X) (fun f => compObj_naturality D c h f)

theorem eq_compObj_hom {i j : I} (h : i ≤ j) (X : Over (D.obj (Opposite.op i)))
    (α : (Over.pullback (c.π.app (Opposite.op j))).obj
        ((Over.pullback (D.map (homOfLE h).op)).obj X) ≅
      (Over.pullback (c.π.app (Opposite.op i))).obj X)
    (hα : α.hom.left ≫ pullback.fst X.hom (c.π.app (Opposite.op i)) =
      pullback.fst ((Over.pullback (D.map (homOfLE h).op)).obj X).hom (c.π.app (Opposite.op j)) ≫
        pullback.fst X.hom (D.map (homOfLE h).op)) :
    α.hom = (compObj D c h X).hom := by
  apply Over.OverMorphism.ext
  refine pullback.hom_ext (hα.trans (compObj_hom_left_fst D c h X).symm) ?_
  have h1 := Over.w α.hom
  have h2 := Over.w (compObj D c h X).hom
  simp only [Over.pullback_obj_hom] at h1 h2
  exact h1.trans h2.symm

variable [Nonempty I] [IsDirected I (· ≤ ·)]
  [∀ {a b : Iᵒᵖ} (t : a ⟶ b), IsAffineHom (D.map t)] (hc : IsLimit c)
  [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]

theorem compactSpace_of_fp {i : I} {X : Over (D.obj (Opposite.op i))}
    (hX : FinitePresentation X.hom) : CompactSpace X.left := by
  have := hX.2.1
  exact QuasiCompact.compactSpace_of_compactSpace X.hom

theorem quasiSeparatedSpace_of_fp {i : I} {X : Over (D.obj (Opposite.op i))}
    (hX : FinitePresentation X.hom) : QuasiSeparatedSpace X.left := by
  have := hX.2.2
  exact quasiSeparatedSpace_of_quasiSeparated X.hom


theorem fp_pullback {S T : Scheme.{u}} (g : T ⟶ S) {X : Over S}
    (hX : FinitePresentation X.hom) : FinitePresentation ((Over.pullback g).obj X).hom := by
  obtain ⟨h1, h2, h3⟩ := hX
  show FinitePresentation (pullback.snd X.hom g)
  exact ⟨inferInstance, inferInstance, inferInstance⟩

theorem fp_tensor {S : Scheme.{u}} {X Y : Over S} (hX : FinitePresentation X.hom)
    (hY : FinitePresentation Y.hom) : FinitePresentation (X ⊗ Y).hom := by
  obtain ⟨h1, h2, h3⟩ := hX
  obtain ⟨h4, h5, h6⟩ := hY
  show FinitePresentation (pullback.fst X.hom Y.hom ≫ X.hom)
  exact ⟨inferInstance, inferInstance, inferInstance⟩

theorem fp_unit (S : Scheme.{u}) : FinitePresentation (𝟙_ (Over S)).hom := by
  show FinitePresentation (𝟙 S)
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- The limit system of finitely presented schemes over the stages of a cofiltered limit. -/
def limSys : LimSys.{u, u + 1, u, u + 1, u} (Over c.pt) I where
  C i := Over (D.obj (Opposite.op i))
  T h := Over.pullback (D.map (homOfLE h).op)
  P i := Over.pullback (c.π.app (Opposite.op i))
  comp h := compNatIso D c h
  Good i X := FinitePresentation X.hom
  good_up h _ hX := fp_pullback _ hX
  good_tensor hX hY := fp_tensor hX hY
  good_unit i := fp_unit _
  full {i} X Y hX hY f := by
    have := compactSpace_of_fp D hX
    have := quasiSeparatedSpace_of_fp D hX
    have := compactSpace_of_fp D hY
    have := quasiSeparatedSpace_of_fp D hY
    obtain ⟨j, hij, g, α, β, hα, hβ, rel⟩ :=
      exists_morphism_after_baseChange_of_small D c hc i X Y inferInstance inferInstance inferInstance
        inferInstance hX.1 hY.1 f
    refine ⟨j, hij, g, ?_⟩
    have e1 := eq_compObj_hom D c hij X α hα
    have e2 := eq_compObj_hom D c hij Y β hβ
    rw [e1, e2] at rel
    exact rel
  faith {i} X Y hX hY f g hfg := by
    have := compactSpace_of_fp D hX
    have := quasiSeparatedSpace_of_fp D hX
    have := compactSpace_of_fp D hY
    have := quasiSeparatedSpace_of_fp D hY
    exact eventually_eq_of_baseChange_eq_of_small D c hc i X Y inferInstance inferInstance
      inferInstance inferInstance hX.1 hY.1 f g hfg


open CategoryTheory.Functor.LaxMonoidal in
/-- **Descent of a finitely presented group scheme along a cofiltered limit** (Stacks 01ZM, 0EY1,
applied to the multiplication, unit and inverse and the group axioms). -/
theorem exists_grp_model (hc : IsLimit c) (G : Over c.pt) [GrpObj G]
    (hG : FinitePresentation G.hom) :
    ∃ (k : I) (X : Over (D.obj (Opposite.op k))) (_ : GrpObj X)
      (β : (Over.pullback (c.π.app (Opposite.op k))).obj X ≅ G),
      FinitePresentation X.hom ∧
      Rel1 (MonObj.one (X := X)) (Over.pullback (c.π.app (Opposite.op k))) G β ∧
      Rel2 (MonObj.mul (X := X)) (Over.pullback (c.π.app (Opposite.op k))) G β ∧
      Rel3 (GrpObj.inv (X := X)) (Over.pullback (c.π.app (Opposite.op k))) G β := by
  obtain ⟨i, Xᵢ, hX, ⟨e⟩⟩ :=
    LimitDescent.exists_model_of_finitePresentation_of_essentiallySmall D c hc G hG
  let S := limSys D c hc
  let M₀ : S.Mod G := ⟨i.unop, Xᵢ, hX, e.symm⟩
  obtain ⟨M, g, r1, r2, r3⟩ := LimSys.exists_grp M₀
  exact ⟨M.k, M.X, g, M.β, M.good, r1, r2, r3⟩

end

end KLOS.E1

end
