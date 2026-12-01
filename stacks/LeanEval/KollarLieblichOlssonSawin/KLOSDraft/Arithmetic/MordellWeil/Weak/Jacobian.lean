module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Main
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Jacobian.Model
public import StacksFrontier.AlgebraicGeometry.Picard.CurveDegree
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.Defs
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Projective

set_option maxSynthPendingDepth 3

/-!
# `weak_mordell_weil` for curves, from the abelian-variety statement

Node `JAC`: for a pointed smooth projective geometrically irreducible curve `C` over a field `L`,
`Pic⁰(C) ≃+ J(L)` for the Jacobian `J`, an abelian variety over `L`.  In StacksDraft this is
`Stacks.PicardFunctor.jacobianGrp` with `jacobianPointsAddEquiv` (both over arbitrary fields) and
`isAbelianVariety_jacobian` (currently only over separably closed fields — the missing step is
geometric integrality over an arbitrary field, by base change to `L^sep`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.MordellWeil.Weak

/-- `A(L) = Hom_{Spec L}(Spec L, A)` agrees with `Hom(𝟙, A)`, as groups. -/
def ptsHomEquiv (L : Type u) [Field L] (J : Over (Spec (.of L))) [GrpObj J] :
    Pts J L ≃+ Additive (𝟙_ (Over (Spec (.of L))) ⟶ J) :=
  let e : 𝟙_ (Over (Spec (.of L))) ≅ ptsOver L L :=
    Over.isoMk (Iso.refl _) (by
      change 𝟙 _ ≫ Spec.map (CommRingCat.ofHom (algebraMap L L)) = 𝟙 _
      rw [Category.id_comp]; exact Stacks.Groupoids.specMap_algebraMap_self)
  { toFun := fun x => Additive.ofMul (e.hom ≫ Additive.toMul x)
    invFun := fun y => Additive.ofMul (e.inv ≫ Additive.toMul y)
    left_inv := fun x => by simp
    right_inv := fun y => by simp
    map_add' := fun x y => congrArg Additive.ofMul (MonObj.comp_mul e.hom _ _) }

/-- **(JAC)** `Pic⁰(C) ≃+ J(L)` with `J` an abelian variety over `L`. -/
theorem exists_abelianVariety_pic0 (L : Type u) [Field L] (C : Scheme.{u}) (f : C ⟶ Spec (.of L))
    [IsCurve L f] [IsProper f] [Smooth f] [GeometricallyIrreducible f] [IsProjectiveVariety L f]
    (hdim : topologicalKrullDim C ≤ 1) (σ : Spec (.of L) ⟶ C) (hσ : σ ≫ f = 𝟙 _) :
    ∃ (J : Over (Spec (.of L))) (_ : GrpObj J) (_ : IsCommMonObj J) (_ : IsAbelianVariety L J),
      Nonempty (picardDegreeZero L f hdim ≃+ Pts J L) := by
  obtain ⟨J, _, _, _, ⟨h⟩⟩ := KLOS.MordellWeil.Jacobian.exists_abelianVariety_homPoints L C f hdim σ hσ
  exact ⟨J, inferInstance, inferInstance, inferInstance, ⟨h.symm.trans (ptsHomEquiv L J).symm⟩⟩

/-- Finiteness of `G/2G` is invariant under isomorphism. -/
theorem finite_quotient_two_of_addEquiv {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) (h : Finite (H ⧸ (nsmulAddMonoidHom (α := H) 2).range)) :
    Finite (G ⧸ (nsmulAddMonoidHom (α := G) 2).range) := by
  refine @Finite.of_equiv _ _ h (QuotientAddGroup.congr _ _ e.symm ?_).toEquiv
  ext x
  simp only [AddSubgroup.mem_map, AddMonoidHom.mem_range, nsmulAddMonoidHom_apply]
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨e.symm y, by simp [map_nsmul]⟩
  · rintro ⟨y, rfl⟩
    exact ⟨_, ⟨e y, rfl⟩, by simp [map_nsmul]⟩

/-- **Weak Mordell–Weil for pointed curves** (the statement of
`KLOS.MordellWeil.weak_mordell_weil`). -/
theorem weak_mordell_weil_of_av (L : Type u) [Field L] [NumberField L]
    (C : Scheme.{u}) (f : C ⟶ Spec (.of L)) [IsCurve L f] [IsProper f] [Smooth f]
    [GeometricallyIrreducible f] [IsProjectiveVariety L f]
    (hdim : topologicalKrullDim C ≤ 1) (σ : Spec (.of L) ⟶ C) (hσ : σ ≫ f = 𝟙 _) :
    Finite (picardDegreeZero L f hdim ⧸
      (nsmulAddMonoidHom (α := picardDegreeZero L f hdim) 2).range) := by
  obtain ⟨J, _, _, _, ⟨e⟩⟩ := exists_abelianVariety_pic0 L C f hdim σ hσ
  exact finite_quotient_two_of_addEquiv e (weak_mordell_weil_abelianVariety L J)

end KLOS.MordellWeil.Weak

end
