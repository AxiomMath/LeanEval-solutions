module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.Pless.Sheaf
public import StacksFrontier.AlgebraicGeometry.Picard.TorsionSmoothProjectiveCurve.DegreeIso
public import StacksFrontier.AlgebraicGeometry.Picard.Jacobian.DegreeZero.FibreDegree
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Compat.FunctorToTypes

set_option maxSynthPendingDepth 3

/-!
# `F⁰|_{K'} ≅ Pic⁰` of the pointed curve `C_{K'}` (L2)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.PicardFunctor Opposite

universe u

namespace KLOS.Neron.Spec.Pless

variable {K : Type u} [Field K] (B : BigFppfSite.{u}) {X : Scheme.{u}} (hX : B.Contains X)
  (hk : B.Contains (Spec (CommRingCat.of K))) (fb : B.obj hX ⟶ B.obj hk)
  [IsCurve K (B.inclusion.map fb)] [GeometricallyIrreducible (B.inclusion.map fb)]
  [Smooth (B.inclusion.map fb)] [IsProper (B.inclusion.map fb)]
  [IsProjectiveVariety K (B.inclusion.map fb)]
  {K' : Type u} [Field K'] [Algebra K K'] [FiniteDimensional K K']
  {X' : Scheme.{u}} (hX' : B.Contains X') (hk' : B.Contains (Spec (CommRingCat.of K')))
  (fb' : B.obj hX' ⟶ B.obj hk') (p : B.obj hX' ⟶ B.obj hX) (g : B.obj hk' ⟶ B.obj hk)
  (hg : B.inclusion.map g = Spec.map (CommRingCat.ofHom (algebraMap K K')))
  (hp : IsPullback (B.inclusion.map p) (B.inclusion.map fb') (B.inclusion.map fb)
    (B.inclusion.map g))
  [IsCurve K' (B.inclusion.map fb')] [GeometricallyIrreducible (B.inclusion.map fb')]
  [Smooth (B.inclusion.map fb')] [IsProper (B.inclusion.map fb')]
  [IsProjectiveVariety K' (B.inclusion.map fb')]
  (σ' : Spec (CommRingCat.of K') ⟶ X') (hσ' : σ' ≫ B.inclusion.map fb' = 𝟙 _)
  [(picardFunctor B hX' hk' fb').IsRepresentable]

section Fields

variable {L : Type u} [Field L] [Algebra K L] [Algebra K' L] [IsScalarTower K K' L]
  (hL : B.Contains (Spec (CommRingCat.of L)))

/-- The `K`-field object `Spec L` is the image of the `K'`-field object `Spec L`. -/
def fieldObjIso2 : fieldObj B hk L hL ≅ (Over.map g).obj (fieldObj B hk' L hL) :=
  Over.isoMk (Iso.refl _) (by
    apply B.inclusion.map_injective
    simp only [Functor.map_comp, Iso.refl_hom, Over.map_obj_hom]
    rw [B.inclusion.map_id, Category.id_comp, hg]
    change Spec.map (CommRingCat.ofHom (algebraMap K' L)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K K')) =
        Spec.map (CommRingCat.ofHom (algebraMap K L))
    rw [← Spec.map_comp]
    congr 1
    rw [IsScalarTower.algebraMap_eq K K' L]
    rfl)

include p hg hp σ' hσ' in
/-- Over a `K'`-algebra `L`, the curve `C_L` has an `L`-point. -/
theorem exists_point_of_K' :
    ∃ τ : Spec (CommRingCat.of L) ⟶ baseChange B hX hk fb (fieldObj B hk L hL),
      τ ≫ fieldCurve B hX hk fb L hL = 𝟙 _ := by
  have hw := hp.w
  have hcond : (Spec.map (CommRingCat.ofHom (algebraMap K' L)) ≫ σ' ≫ B.inclusion.map p) ≫
      B.inclusion.map fb = 𝟙 _ ≫ B.inclusion.map (fieldObj B hk L hL).hom := by
    rw [Category.assoc, Category.assoc, hw, ← Category.assoc σ', hσ', Category.id_comp, hg,
      Category.id_comp]
    change _ = Spec.map (CommRingCat.ofHom (algebraMap K L))
    rw [← Spec.map_comp]
    congr 1
    rw [IsScalarTower.algebraMap_eq K K' L]
    rfl
  exact ⟨pullback.lift _ (𝟙 _) hcond, pullback.lift_snd _ _ _⟩

/-- **Degree zero for the pointed curve `C_{K'}`, on field objects**: the class of
`z ∈ Pic(C'_L)` in `Pic_{C'/K'}(L)` has degree `0` iff `z` does. -/
theorem toPicardFunctorHom_mem_degreeZero_iff {L' : Type u} [Field L'] [Algebra K' L']
    (hL' : B.Contains (Spec (CommRingCat.of L')))
    (z : picardAt B hX' hk' fb' (fieldObj B hk' L' hL')) :
    toPicardFunctorHom B hX' hk' fb' (fieldObj B hk' L' hL') z ∈
        degreeZeroAddSubgroup B hX' hk' fb' σ' hσ' (fieldObj B hk' L' hL') ↔
      z ∈ picDegZero (fieldCurve B hX' hk' fb' L' hL') := by
  rw [KLOS.Neron.Spec.Pointed.mem_picDegZero_iff (fieldCurve B hX' hk' fb' L' hL')
    (topologicalKrullDim_fieldCurve_le B hX' hk' fb' L' hL')]
  have hne : Nonempty ((BigFppfOver.toScheme B (Spec (CommRingCat.of K')) hk').obj
      (fieldObj B hk' L' hL')) := inferInstanceAs (Nonempty (Spec (CommRingCat.of L')))
  have key : ∀ t, curveFibreDegree B hX' hk' fb' σ' hσ' (fieldObj B hk' L' hL')
      (toPicardFunctorHom B hX' hk' fb' (fieldObj B hk' L' hL') z) t =
      Stacks.Picard.ofSchemeDegree L' (fieldCurve B hX' hk' fb' L' hL')
        (topologicalKrullDim_fieldCurve_le B hX' hk' fb' L' hL') z := fun t => by
    rw [curveFibreDegree_fieldObj, picardFieldAddEquiv_toPicardFunctorHom,
      Stacks.Picard.picardDegree_picardModelAddEquiv]
    rfl
  constructor
  · intro h
    rw [← key hne.some]
    exact h hne.some
  · intro h t
    exact (key t).trans h

/-- The base change of the iso `fieldObjIso2` is an isomorphism of curves. -/
instance isIso_baseChangeMap_fieldObjIso2 :
    IsIso (Stacks.PicardFunctor.baseChangeMap B hX hk fb (fieldObjIso2 B hk hk' g hg hL).hom) :=
  ⟨Stacks.PicardFunctor.baseChangeMap B hX hk fb (fieldObjIso2 B hk hk' g hg hL).inv, by
    rw [← Stacks.PicardFunctor.baseChangeMap_comp, Iso.hom_inv_id, Stacks.PicardFunctor.baseChangeMap_id], by
    rw [← Stacks.PicardFunctor.baseChangeMap_comp, Iso.inv_hom_id, Stacks.PicardFunctor.baseChangeMap_id]⟩

theorem baseChangeMap_fieldObjIso2_proj :
    Stacks.PicardFunctor.baseChangeMap B hX hk fb (fieldObjIso2 B hk hk' g hg hL).hom ≫
        baseChangeProj B hX hk fb ((Over.map g).obj (fieldObj B hk' L hL)) =
      fieldCurve B hX hk fb L hL := by
  have h := (Stacks.PicardFunctor.baseChangeMap_isPullback_proj B hX hk fb
    (fieldObjIso2 B hk hk' g hg hL).hom).w
  rw [h]
  change _ ≫ B.inclusion.map (𝟙 _) = _
  rw [B.inclusion.map_id, Category.comp_id]

include p hg hp in
/-- The comparison `Pic(C'_L) → Pic(C_L)` between the `K'`-form and the `K`-form of the curve over
the field object `Spec L`. -/
def cKp : picardAt B hX' hk' fb' (fieldObj B hk' L hL) → picardAt B hX hk fb (fieldObj B hk L hL) :=
  fun z => picardMap B hX hk fb (fieldObjIso2 B hk hk' g hg hL).hom
    (KLOS.MordellWeil.Jacobian.picardEquivOfIso
      (KLOS.MordellWeil.Jacobian.baseChangeIso B hX hX' hk hk' fb fb' p g hp
        (fieldObj B hk' L hL)) z)

instance isIso_baseChangeMap_fieldObjIso2_inv :
    IsIso (Stacks.PicardFunctor.baseChangeMap B hX hk fb (fieldObjIso2 B hk hk' g hg hL).inv) :=
  ⟨Stacks.PicardFunctor.baseChangeMap B hX hk fb (fieldObjIso2 B hk hk' g hg hL).hom, by
    rw [← Stacks.PicardFunctor.baseChangeMap_comp, Iso.inv_hom_id, Stacks.PicardFunctor.baseChangeMap_id], by
    rw [← Stacks.PicardFunctor.baseChangeMap_comp, Iso.hom_inv_id, Stacks.PicardFunctor.baseChangeMap_id]⟩

theorem curveFibreDegree_toPicardFunctorHom_fieldObj (z : picardAt B hX' hk' fb' (fieldObj B hk' L hL))
    (t : (BigFppfOver.toScheme B (Spec (CommRingCat.of K')) hk').obj (fieldObj B hk' L hL)) :
    curveFibreDegree B hX' hk' fb' σ' hσ' (fieldObj B hk' L hL)
      (toPicardFunctorHom B hX' hk' fb' (fieldObj B hk' L hL) z) t =
    Stacks.Picard.ofSchemeDegree L (fieldCurve B hX' hk' fb' L hL)
      (topologicalKrullDim_fieldCurve_le B hX' hk' fb' L hL) z := by
  rw [curveFibreDegree_fieldObj, picardFieldAddEquiv_toPicardFunctorHom,
    Stacks.Picard.picardDegree_picardModelAddEquiv]
  rfl

include p hg hp in
/-- Degrees match under the identification `Pic(C'_L) ≅ Pic(C_L)`. -/
theorem ofSchemeDegree_transport (y : picardAt B hX hk fb (fieldObj B hk L hL)) :
    Stacks.Picard.ofSchemeDegree L (fieldCurve B hX' hk' fb' L hL)
      (topologicalKrullDim_fieldCurve_le B hX' hk' fb' L hL)
      ((KLOS.MordellWeil.Jacobian.picardEquivOfIso
        (KLOS.MordellWeil.Jacobian.baseChangeIso B hX hX' hk hk' fb fb' p g hp
          (fieldObj B hk' L hL))).symm
        (picardMap B hX hk fb (fieldObjIso2 B hk hk' g hg hL).inv y)) =
    Stacks.Picard.ofSchemeDegree L (fieldCurve B hX hk fb L hL)
      (topologicalKrullDim_fieldCurve_le B hX hk fb L hL) y := by
  set e := fieldObjIso2 B hk hk' g hg hL
  set iso := KLOS.MordellWeil.Jacobian.baseChangeIso B hX hX' hk hk' fb fb' p g hp
    (fieldObj B hk' L hL)
  let φ := iso.hom ≫ Stacks.PicardFunctor.baseChangeMap B hX hk fb e.inv
  have hφ : φ ≫ fieldCurve B hX hk fb L hL = fieldCurve B hX' hk' fb' L hL := by
    have h1 := (Stacks.PicardFunctor.baseChangeMap_isPullback_proj B hX hk fb e.inv).w
    have h2 : e.inv.left = 𝟙 _ := rfl
    have h3 : iso.hom ≫ Stacks.PicardFunctor.baseChangeProj B hX hk fb
        ((Over.map g).obj (fieldObj B hk' L hL)) = fieldCurve B hX' hk' fb' L hL :=
      KLOS.MordellWeil.Jacobian.pasteIso_hom_snd hp _
    simp only [φ, Category.assoc]
    rw [show Stacks.PicardFunctor.baseChangeProj B hX hk fb (fieldObj B hk L hL) =
      fieldCurve B hX hk fb L hL from rfl] at h1
    rw [h1]
    have h4 : B.inclusion.map e.inv.left = 𝟙 _ := by rw [h2]; exact B.inclusion.map_id _
    rw [h4]; erw [Category.comp_id]
    exact h3
  haveI : IsProper (φ ≫ fieldCurve B hX hk fb L hL) := by rw [hφ]; infer_instance
  have key := Stacks.Picard.ofSchemeDegree_schemePullbackClass_of_isIso L
    (fieldCurve B hX hk fb L hL) φ (topologicalKrullDim_fieldCurve_le B hX hk fb L hL)
    (topologicalKrullDim_fieldCurve_le B hX' hk' fb' L hL) y
  rw [Stacks.Picard.ofSchemeDegree_congr_structureMap L hφ] at key
  rw [← key]
  congr 1
  change Stacks.Picard.schemePullbackClass iso.hom
    (Stacks.Picard.schemePullbackClass (Stacks.PicardFunctor.baseChangeMap B hX hk fb e.inv) y) = _
  rw [Stacks.Picard.schemePullbackClass_comp]

include p hg hp in
/-- **The fibre degree of the transported class at a field point equals the degree on `C_L`.** -/
theorem curveFibreDegree_bcIso_field (T' : BigFppfOver B (Spec (CommRingCat.of K')) hk')
    (x' : fieldObj B hk' L hL ⟶ T')
    (ξ : (picardFunctor B hX hk fb).obj (op ((Over.map g).obj T')))
    (y : picardAt B hX hk fb (fieldObj B hk L hL))
    (hy : toPicardFunctorHom B hX hk fb (fieldObj B hk L hL) y =
      (picardFunctor B hX hk fb).map
        ((fieldObjIso2 B hk hk' g hg hL).hom ≫ (Over.map g).map x').op ξ)
    (t0 : (BigFppfOver.toScheme B (Spec (CommRingCat.of K')) hk').obj (fieldObj B hk' L hL)) :
    curveFibreDegree B hX' hk' fb' σ' hσ' T'
      ((bcIso B hX hX' hk hk' fb fb' p g hp).hom.app (op T') ξ) (B.inclusion.map x'.left t0) =
    Stacks.Picard.ofSchemeDegree L (fieldCurve B hX hk fb L hL)
      (topologicalKrullDim_fieldCurve_le B hX hk fb L hL) y := by
  set e := fieldObjIso2 B hk hk' g hg hL
  have h1 : curveFibreDegree B hX' hk' fb' σ' hσ' T'
      ((bcIso B hX hX' hk hk' fb fb' p g hp).hom.app (op T') ξ) (B.inclusion.map x'.left t0) =
      curveFibreDegree B hX' hk' fb' σ' hσ' (fieldObj B hk' L hL)
        ((picardFunctor B hX' hk' fb').map x'.op
          ((bcIso B hX hX' hk hk' fb fb' p g hp).hom.app (op T') ξ)) t0 :=
    (fibreDegree_map B hX' hk' fb' σ' hσ' _ x' _ t0).symm
  have hnat : (picardFunctor B hX' hk' fb').map x'.op
      ((bcIso B hX hX' hk hk' fb fb' p g hp).hom.app (op T') ξ) =
      (bcIso B hX hX' hk hk' fb fb' p g hp).hom.app (op (fieldObj B hk' L hL))
        ((picardFunctor B hX hk fb).map ((Over.map g).map x').op ξ) :=
    (ConcreteCategory.congr_hom
      ((bcIso B hX hX' hk hk' fb fb' p g hp).hom.naturality x'.op) ξ).symm
  have hζ : (picardFunctor B hX hk fb).map ((Over.map g).map x').op ξ =
      (picardFunctor B hX hk fb).map e.inv.op
        (toPicardFunctorHom B hX hk fb (fieldObj B hk L hL) y) := by
    rw [hy, ← FunctorToTypes.map_comp_apply, ← op_comp, Iso.inv_hom_id_assoc]
  have hnat2 := toPicardFunctor_app_naturality B hX hk fb e.inv y
  have hζ2 : (picardFunctor B hX hk fb).map ((Over.map g).map x').op ξ =
      toPicardFunctorHom B hX hk fb ((Over.map g).obj (fieldObj B hk' L hL))
        (picardMap B hX hk fb e.inv y) := by
    rw [hζ]; exact hnat2.symm
  rw [h1, hnat, hζ2, bcIso_hom_app_toPicardFunctorHom,
    curveFibreDegree_toPicardFunctorHom_fieldObj]
  exact ofSchemeDegree_transport B hX hk fb hX' hk' fb' p g hg hp hL y

end Fields


section Points

include hg in
/-- A `K`-field point of `(Over.map g) T'` comes from a `K'`-field point of `T'`. -/
theorem exists_descent_fieldPoint (T' : BigFppfOver B (Spec (CommRingCat.of K')) hk')
    (L : Type u) [Field L] [Algebra K L] (hL : B.Contains (Spec (CommRingCat.of L)))
    (x : fieldObj B hk L hL ⟶ (Over.map g).obj T') :
    ∃ (_ : Algebra K' L) (_ : IsScalarTower K K' L) (x' : fieldObj B hk' L hL ⟶ T'),
      x = (fieldObjIso2 B hk hk' g hg hL).hom ≫ (Over.map g).map x' := by
  have hw : B.inclusion.map x.left ≫ B.inclusion.map T'.hom ≫ B.inclusion.map g =
      B.inclusion.map (fieldObj B hk L hL).hom := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg _ (Over.w x)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : K' →+* L,
      B.inclusion.map x.left ≫ B.inclusion.map T'.hom = Spec.map (CommRingCat.ofHom ρ) :=
    ⟨(Scheme.Spec.preimage (B.inclusion.map x.left ≫ B.inclusion.map T'.hom)).unop.hom, by
      simpa [CommRingCat.ofHom_hom] using
        (Scheme.Spec.map_preimage (B.inclusion.map x.left ≫ B.inclusion.map T'.hom)).symm⟩
  letI : Algebra K' L := ρ.toAlgebra
  have htower : IsScalarTower K K' L := by
    refine IsScalarTower.of_algebraMap_eq (fun a => ?_)
    have h2 : Spec.map (CommRingCat.ofHom ρ) ≫ Spec.map (CommRingCat.ofHom (algebraMap K K')) =
        Spec.map (CommRingCat.ofHom (algebraMap K L)) := by
      rw [← hρ, ← hg, Category.assoc]
      exact hw
    have h3 : (CommRingCat.ofHom (algebraMap K K')) ≫ CommRingCat.ofHom ρ =
        CommRingCat.ofHom (algebraMap K L) := by
      apply Spec.map_injective
      rw [Spec.map_comp]
      exact h2
    exact (congrArg (fun f => f.hom a) h3).symm
  refine ⟨inferInstance, htower, Over.homMk x.left (by
    apply B.inclusion.map_injective
    rw [Functor.map_comp, hρ]
    rfl), ?_⟩
  apply Over.OverMorphism.ext
  rfl

/-- Every point `t` of a `K'`-scheme `T'` of the site is the image of a field point
`Spec L → T'` with `L` a `K'`-field (and a `K`-field through `K'`), `Spec L` in the site. -/
theorem exists_fieldPoint_of_point (T' : BigFppfOver B (Spec (CommRingCat.of K')) hk')
    (t : (BigFppfOver.toScheme B (Spec (CommRingCat.of K')) hk').obj T') :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : Algebra K' L) (_ : IsScalarTower K K' L)
      (hL : B.Contains (Spec (CommRingCat.of L))) (x' : fieldObj B hk' L hL ⟶ T')
      (t0 : (BigFppfOver.toScheme B (Spec (CommRingCat.of K')) hk').obj (fieldObj B hk' L hL)),
      B.inclusion.map x'.left t0 = t := by
  classical
  let Y : Scheme.{u} := B.inclusion.obj T'.left
  let L : Type u := Y.residueField t
  have hL : B.Contains (Spec (CommRingCat.of L)) :=
    BigFppfSite.residueField_spec_contains B T'.left.property t
  let q : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K') :=
    Y.fromSpecResidueField t ≫ B.inclusion.map T'.hom
  obtain ⟨ρ, hρ⟩ : ∃ ρ : K' →+* L, q = Spec.map (CommRingCat.ofHom ρ) :=
    ⟨(Scheme.Spec.preimage q).unop.hom, by
      simpa [CommRingCat.ofHom_hom] using (Scheme.Spec.map_preimage q).symm⟩
  letI : Algebra K' L := ρ.toAlgebra
  letI : Algebra K L := (ρ.comp (algebraMap K K')).toAlgebra
  haveI : IsScalarTower K K' L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let x' : fieldObj B hk' L hL ⟶ T' :=
    Over.homMk (ObjectProperty.homMk (Y.fromSpecResidueField t)) (by
      apply ObjectProperty.hom_ext
      exact hρ)
  haveI : Nonempty (Spec (CommRingCat.of L)) := inferInstance
  obtain ⟨t0⟩ := this
  exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, hL, x', t0,
    Scheme.fromSpecResidueField_apply _ _⟩

end Points

include p hg hp σ' hσ' in
/-- Degree zero on `(Over.map g) T'` is equivalent to fibre degree zero for the transported class. -/
theorem isDegZero_iff_curveFibreDegree (T' : BigFppfOver B (Spec (CommRingCat.of K')) hk')
    (ξ : (picardFunctor B hX hk fb).obj (op ((Over.map g).obj T'))) :
    IsDegZero B hX hk fb ((Over.map g).obj T') ξ ↔
      ∀ t, curveFibreDegree B hX' hk' fb' σ' hσ' T'
        ((bcIso B hX hX' hk hk' fb fb' p g hp).hom.app (op T') ξ) t = 0 := by
  constructor
  · intro h t
    obtain ⟨L, _, _, _, _, hL, x', t0, ht0⟩ := exists_fieldPoint_of_point (K := K) B hk' T' t
    subst ht0
    obtain ⟨y, hy0, hy⟩ := h L hL ((fieldObjIso2 B hk hk' g hg hL).hom ≫ (Over.map g).map x')
      (exists_point_of_K' B hX hk fb hX' hk' fb' p g hg hp σ' hσ' hL)
    rw [curveFibreDegree_bcIso_field B hX hk fb hX' hk' fb' p g hg hp σ' hσ' hL T' x' ξ y hy t0]
    exact (KLOS.Neron.Spec.Pointed.mem_picDegZero_iff (fieldCurve B hX hk fb L hL)
      (topologicalKrullDim_fieldCurve_le B hX hk fb L hL) y).1 hy0
  · intro hall L _ _ hL x hτ
    obtain ⟨_, _, x', rfl⟩ := exists_descent_fieldPoint B hk hk' g hg T' L hL x
    obtain ⟨y, hy⟩ := surjective_toPicardFunctorHom_of_pointed B hX hk fb hL hτ.choose hτ.choose_spec
      ((picardFunctor B hX hk fb).map
        ((fieldObjIso2 B hk hk' g hg hL).hom ≫ (Over.map g).map x').op ξ)
    refine ⟨y, ?_, hy⟩
    obtain ⟨t0⟩ : Nonempty ((BigFppfOver.toScheme B (Spec (CommRingCat.of K')) hk').obj
        (fieldObj B hk' L hL)) := inferInstanceAs (Nonempty (Spec (CommRingCat.of L)))
    have := hall (B.inclusion.map x'.left t0)
    rw [curveFibreDegree_bcIso_field B hX hk fb hX' hk' fb' p g hg hp σ' hσ' hL T' x' ξ y hy t0]
      at this
    exact (KLOS.Neron.Spec.Pointed.mem_picDegZero_iff (fieldCurve B hX hk fb L hL)
      (topologicalKrullDim_fieldCurve_le B hX hk fb L hL) y).2 this


include p hg hp σ' hσ' in
/-- **(L2) `F⁰` restricted to `K'`-schemes is the degree-zero functor of the pointed curve
`C_{K'}`.**  Under the base change isomorphism `Pic_{C/K}|_{K'} ≅ Pic_{C_{K'}/K'}`
(`bcIso`, compatible with the maps from `Pic(X_T)` by `bcIso_hom_app_toPicardFunctorHom`), a class
`ξ ∈ Pic_{C/K}(T')` for a `K'`-scheme `T'` is of degree `0` at all field points `x : Spec L → T'` with
`C_L` pointed iff its image has fibre degree `0` at every point of `T'`
(`isDegZero_iff_curveFibreDegree`). -/
theorem degZeroFunctor_baseChange_iso :
    Nonempty (((Over.map g).op ⋙ degZeroFunctor B hX hk fb) ≅
      (curveDegreeSubfunctor B hX' hk' fb' σ' hσ' 0).toFunctor) := by
  refine ⟨NatIso.ofComponents (fun T' => Equiv.toIso
    { toFun := fun a => ⟨(bcIso B hX hX' hk hk' fb fb' p g hp).hom.app T' a.1,
        fun t => (isDegZero_iff_curveFibreDegree B hX hk fb hX' hk' fb' p g hg hp σ' hσ'
          T'.unop a.1).1 a.2 t⟩
      invFun := fun b => ⟨(bcIso B hX hX' hk hk' fb fb' p g hp).inv.app T' b.1,
        (isDegZero_iff_curveFibreDegree B hX hk fb hX' hk' fb' p g hg hp σ' hσ'
          T'.unop _).2 (fun t => by
            have h2 : (bcIso B hX hX' hk hk' fb fb' p g hp).hom.app T'
                ((bcIso B hX hX' hk hk' fb fb' p g hp).inv.app T' b.1) = b.1 := by
              change ((bcIso B hX hX' hk hk' fb fb' p g hp).inv.app T' ≫
                (bcIso B hX hX' hk hk' fb fb' p g hp).hom.app T') b.1 = b.1
              rw [Iso.inv_hom_id_app]; rfl
            rw [h2]
            exact b.2 t)⟩
      left_inv := fun a => Subtype.ext (by
        change ((bcIso B hX hX' hk hk' fb fb' p g hp).hom.app T' ≫
          (bcIso B hX hX' hk hk' fb fb' p g hp).inv.app T') a.1 = a.1
        rw [Iso.hom_inv_id_app]; rfl)
      right_inv := fun b => Subtype.ext (by
        change ((bcIso B hX hX' hk hk' fb fb' p g hp).inv.app T' ≫
          (bcIso B hX hX' hk hk' fb fb' p g hp).hom.app T') b.1 = b.1
        rw [Iso.inv_hom_id_app]; rfl) }) ?_⟩
  intro T' U f
  apply ConcreteCategory.hom_ext
  intro a
  refine Subtype.ext ?_
  have hn := ConcreteCategory.congr_hom
    ((bcIso B hX hX' hk hk' fb fb' p g hp).hom.naturality f) a.1
  exact hn


end KLOS.Neron.Spec.Pless

end
