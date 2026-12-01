module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.IrredThrough
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.ReducedSub
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.AbelianSubvariety

set_option maxSynthPendingDepth 3

/-!
# The set of points killed by a homomorphism

For a homomorphism `f : B ⟶ J` of group objects (`J` separated), `kerSet f = f⁻¹(e)` is a closed
subset of `B` whose rational points form a subgroup.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.AV.Poincare

variable {L : Type u} [Field L] [IsAlgClosed L] {B J : Ob L} [GrpObj B] [GrpObj J]
  (f : B ⟶ J)

/-- `f⁻¹(e)` as a subset of `B`. -/
def kerSet : Set B.left := f.left ⁻¹' Set.range η[J].left

variable {f}

theorem range_subset_kerSet_of_comp_eq_one {X : Ob L} (g : X ⟶ B) (h : g ≫ f = 1) :
    Set.range g.left ⊆ kerSet f := by
  rintro _ ⟨x, rfl⟩
  have h1 : (g ≫ f).left = (toUnit X ≫ η[J]).left := by
    rw [h, CategoryTheory.Hom.one_def]
  refine ⟨(toUnit X).left x, ?_⟩
  have := congrArg (fun m : X.left ⟶ J.left => m x) h1
  exact this.symm

theorem comp_eq_one_of_range_subset [IsSeparated J.hom] (x : 𝟙_ (Ob L) ⟶ B)
    (hx : Set.range x.left ⊆ kerSet f) : x ≫ f = 1 := by
  obtain ⟨s, hs⟩ := hx ⟨IsLocalRing.closedPoint L, rfl⟩
  have h1 : (x ≫ f).left ≫ J.hom = 𝟙 _ := Over.w _
  have h2 : (1 : 𝟙_ (Ob L) ⟶ J).left ≫ J.hom = 𝟙 _ := Over.w _
  refine Over.OverMorphism.ext (section_ext J.hom _ _ h1 h2 ?_)
  have e : (1 : 𝟙_ (Ob L) ⟶ J).left (IsLocalRing.closedPoint L) = η[J].left s := by
    rw [CategoryTheory.Hom.one_def]
    show η[J].left ((toUnit (𝟙_ (Ob L))).left _) = _
    congr 1
    exact @Subsingleton.elim (Spec (.of L)) inferInstance _ _
  rw [e, hs]
  rfl

instance isClosedImmersion_unit_left [IsSeparated J.hom] : IsClosedImmersion η[J].left := by
  have h : η[J].left ≫ J.hom = 𝟙 _ := by simpa using Over.w η[J]
  haveI : IsClosedImmersion (η[J].left ≫ J.hom) := by rw [h]; infer_instance
  exact IsClosedImmersion.of_comp η[J].left J.hom

theorem isClosed_kerSet [IsSeparated J.hom] : IsClosed (kerSet f) :=
  (isClosedImmersion_unit_left (J := J)).isClosedEmbedding.isClosed_range.preimage f.left.continuous

variable [IsAbelianVariety L B]

theorem isRatSubgroup_kerSet [IsSeparated J.hom] [IsMonHom f] : IsRatSubgroup B (kerSet f) where
  isClosed := isClosed_kerSet
  one := range_subset_kerSet_of_comp_eq_one _ (by rw [MonObj.one_comp])
  mul x y hx hy := by
    refine range_subset_kerSet_of_comp_eq_one _ ?_
    rw [MonObj.mul_comp, comp_eq_one_of_range_subset x hx, comp_eq_one_of_range_subset y hy,
      mul_one]
  inv x hx := by
    refine range_subset_kerSet_of_comp_eq_one _ ?_
    rw [GrpObj.inv_comp, comp_eq_one_of_range_subset x hx, inv_one]

variable [IsCommMonObj B]

/-- The reduced subscheme on a maximal irreducible subset through `0` of a closed subset with
subgroup points is an abelian subvariety with image exactly `C`. -/
theorem exists_abelianSubvariety_range_eq {T C : Set B.left} (hT : IsRatSubgroup B T)
    (hC : MaxIrr B T C) :
    ∃ (Y : Ob L) (_ : GrpObj Y) (_ : IsCommMonObj Y) (_ : IsAbelianVariety L Y) (j : Y ⟶ B)
      (_ : IsMonHom j), IsClosedImmersion j.left ∧ Set.range j.left = C := by
  set Y := redSub C hC.isClosed with hY
  set j := redSubι C hC.isClosed with hj
  obtain ⟨zY, hzY⟩ := exists_zero hC
  obtain ⟨ψ, hψ⟩ := exists_div hT hC
  haveI : Mono j.left := inferInstanceAs (Mono (redIdeal B C hC.isClosed).subschemeι)
  haveI : Mono j := Over.mono_of_mono_left j
  have hone : ∀ X : Ob L, ∃ c : X ⟶ Y, c ≫ j = 1 := fun X =>
    ⟨toUnit X ≫ zY, by rw [Category.assoc, hzY]; simp⟩
  have hdiv : ∀ (X : Ob L) (a b : X ⟶ Y), ∃ c : X ⟶ Y, c ≫ j = (a ≫ j) * (b ≫ j)⁻¹ :=
    fun X a b => ⟨lift a b ≫ ψ, by
      rw [Category.assoc, hψ]; simp only [MonObj.comp_mul, GrpObj.comp_inv, Category.assoc]
      rw [lift_fst_assoc, lift_snd_assoc]⟩
  have hinv : ∀ (X : Ob L) (a : X ⟶ Y), ∃ c : X ⟶ Y, c ≫ j = (a ≫ j)⁻¹ := fun X a => by
    obtain ⟨c, hc⟩ := hdiv X (toUnit X ≫ zY) a
    exact ⟨c, by rw [hc, Category.assoc, hzY]; simp⟩
  have hmul : ∀ (X : Ob L) (a b : X ⟶ Y), ∃ c : X ⟶ Y, c ≫ j = (a ≫ j) * (b ≫ j) := by
    intro X a b
    obtain ⟨b', hb'⟩ := hinv X b
    obtain ⟨c, hc⟩ := hdiv X a b'
    exact ⟨c, by rw [hc, hb']; simp⟩
  obtain ⟨hgrp, hmon⟩ := exists_grpObj_isMonHom j hmul hone hinv
  letI := hgrp
  haveI := hmon
  haveI hcomm : IsCommMonObj Y := ⟨by
    rw [← cancel_mono j, Category.assoc, IsMonHom.mul_hom, ← Category.assoc,
      ← BraidedCategory.braiding_naturality, Category.assoc, IsCommMonObj.mul_comm]⟩
  haveI hav : IsAbelianVariety L Y :=
    { toIsProperVariety := isProperVariety_redSub hC.isClosed hC.isIrreducible
      toGeometricallyIntegral := geometricallyIntegral_redSub hC.isClosed hC.isIrreducible }
  refine ⟨Y, hgrp, hcomm, hav, j, hmon, inferInstanceAs (IsClosedImmersion
    (redIdeal B C hC.isClosed).subschemeι), range_redSubι C hC.isClosed⟩

theorem comp_eq_one_of_range_subset_of_isReduced [IsSeparated J.hom] {X : Ob L}
    [IsReduced X.left] (g : X ⟶ B) (hg : Set.range g.left ⊆ kerSet f) : g ≫ f = 1 := by
  obtain ⟨h, hh⟩ := exists_lift_of_isClosedImmersion η[J].left (g ≫ f).left (by
    rintro _ ⟨x, rfl⟩
    exact hg ⟨x, rfl⟩)
  have h2 : η[J].left ≫ J.hom = 𝟙 _ := by simpa using Over.w η[J]
  have h3 : h = X.hom := by
    have := congrArg (fun m => m ≫ J.hom) hh
    simp only [Category.assoc, h2, Category.comp_id] at this
    rw [this]; exact Over.w (g ≫ f)
  refine Over.OverMorphism.ext ?_
  rw [CategoryTheory.Hom.one_def]
  show _ = X.hom ≫ η[J].left
  rw [← hh, h3]

end KLOS.AV.Poincare

end
