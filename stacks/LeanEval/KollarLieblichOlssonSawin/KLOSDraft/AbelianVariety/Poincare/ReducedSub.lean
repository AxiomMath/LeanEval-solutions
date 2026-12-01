module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.IrredThrough
public import StacksFrontier.AlgebraicGeometry.Curves.LinearSystemScheme.CurveFacts
public import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.LeftInvariantModel
public import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.ReductionSubgroupGlue

set_option maxSynthPendingDepth 3

/-!
# The reduced closed subscheme on an irreducible closed subset of an abelian variety

For `C ⊆ A` closed and irreducible, `redSub C` is the closed subscheme of `A` with the reduced
structure on `C`, as an object over `Spec L`; it is an integral proper variety, geometrically
integral since `L` is algebraically closed.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.AV.Poincare

variable {L : Type u} [Field L] [IsAlgClosed L] (A : Ob L) [GrpObj A] [IsAbelianVariety L A]

/-- The ideal sheaf of a closed subset. -/
def redIdeal (C : Set A.left) (hC : IsClosed C) : Scheme.IdealSheafData A.left :=
  Scheme.IdealSheafData.vanishingIdeal (⟨C, hC⟩ : TopologicalSpace.Closeds A.left)

variable {A}

/-- The reduced closed subscheme on `C`, over `Spec L`. -/
def redSub (C : Set A.left) (hC : IsClosed C) : Ob L :=
  Over.mk ((redIdeal A C hC).subschemeι ≫ A.hom)

/-- The inclusion `redSub C ⟶ A`. -/
def redSubι (C : Set A.left) (hC : IsClosed C) : redSub C hC ⟶ A :=
  Over.homMk (redIdeal A C hC).subschemeι rfl

theorem redSub_left (C : Set A.left) (hC : IsClosed C) :
    (redSub C hC).left = (redIdeal A C hC).subscheme := rfl

theorem range_redSubι (C : Set A.left) (hC : IsClosed C) :
    Set.range (redSubι C hC).left = C := by
  show Set.range (redIdeal A C hC).subschemeι = C
  rw [Scheme.IdealSheafData.range_subschemeι]
  exact Scheme.IdealSheafData.coe_support_vanishingIdeal ⟨C, hC⟩

instance (C : Set A.left) (hC : IsClosed C) : IsClosedImmersion (redSubι C hC).left :=
  inferInstanceAs (IsClosedImmersion (redIdeal A C hC).subschemeι)

instance (C : Set A.left) (hC : IsClosed C) : IsReduced (redSub C hC).left :=
  Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal ⟨C, hC⟩

theorem irreducibleSpace_redSub {C : Set A.left} (hC : IsClosed C) (hirr : IsIrreducible C) :
    IrreducibleSpace (redSub C hC).left := by
  have hemb := (redSubι C hC).left.isClosedEmbedding.isEmbedding
  haveI : IrreducibleSpace ↥(Set.range (redSubι C hC).left) := by
    have := Subtype.irreducibleSpace hirr
    rwa [← range_redSubι C hC] at this
  exact hemb.toHomeomorph.irreducibleSpace_iff.mpr this

theorem isIntegral_redSub {C : Set A.left} (hC : IsClosed C) (hirr : IsIrreducible C) :
    IsIntegral (redSub C hC).left := by
  haveI := irreducibleSpace_redSub hC hirr
  exact isIntegral_of_irreducibleSpace_of_isReduced _

instance (C : Set A.left) (hC : IsClosed C) : LocallyOfFiniteType (redSub C hC).hom :=
  inferInstanceAs (LocallyOfFiniteType ((redIdeal A C hC).subschemeι ≫ A.hom))

instance (C : Set A.left) (hC : IsClosed C) : IsSeparated (redSub C hC).hom :=
  inferInstanceAs (IsSeparated ((redIdeal A C hC).subschemeι ≫ A.hom))

instance (C : Set A.left) (hC : IsClosed C) : QuasiCompact (redSub C hC).hom :=
  inferInstanceAs (QuasiCompact ((redIdeal A C hC).subschemeι ≫ A.hom))

instance (C : Set A.left) (hC : IsClosed C) : IsProper (redSub C hC).hom :=
  inferInstanceAs (IsProper ((redIdeal A C hC).subschemeι ≫ A.hom))

theorem isProperVariety_redSub {C : Set A.left} (hC : IsClosed C) (hirr : IsIrreducible C) :
    IsProperVariety L (redSub C hC).hom := by
  haveI := isIntegral_redSub hC hirr
  exact { }

theorem geometricallyIntegral_redSub {C : Set A.left} (hC : IsClosed C) (hirr : IsIrreducible C) :
    GeometricallyIntegral (redSub C hC).hom := by
  haveI := isProperVariety_redSub hC hirr
  exact Stacks.LinearSystemScheme.geometricallyIntegral L _

section Group

open CartesianMonoidalCategory

/-- `C` is an irreducible closed subset of `T` through `0`, maximal with these properties. -/
structure MaxIrr (A : Ob L) [GrpObj A] (T C : Set A.left) : Prop where
  isClosed : IsClosed C
  isIrreducible : IsIrreducible C
  zero_mem : ratPt A 1 ∈ C
  subset : C ⊆ T
  maximal : ∀ E : Set A.left, IsIrreducible E → E ⊆ T → C ⊆ E → E ⊆ C

variable {T C : Set A.left}

theorem range_comp_redSubι_subset (hC : MaxIrr A T C) {X : Ob L} (x : X ⟶ redSub C hC.isClosed) :
    Set.range (x ≫ redSubι C hC.isClosed).left ⊆ C := by
  refine Set.Subset.trans ?_ (range_redSubι C hC.isClosed).le
  rintro _ ⟨a, rfl⟩
  exact ⟨x.left a, rfl⟩

theorem exists_zero (hC : MaxIrr A T C) :
    ∃ z : 𝟙_ (Ob L) ⟶ redSub C hC.isClosed, z ≫ redSubι C hC.isClosed = 1 := by
  have hr : Set.range (1 : 𝟙_ (Ob L) ⟶ A).left ⊆ Set.range (redSubι C hC.isClosed).left := by
    rw [range_redSubι, range_rat_left]
    simpa using hC.zero_mem
  haveI : IsReduced (𝟙_ (Ob L)).left := inferInstanceAs (IsReduced (Spec (.of L)))
  obtain ⟨g, hg⟩ := exists_lift_of_isClosedImmersion (redSubι C hC.isClosed).left
    (1 : 𝟙_ (Ob L) ⟶ A).left hr
  refine ⟨Over.homMk g ?_, Over.OverMorphism.ext hg⟩
  have h1 := Over.w (redSubι C hC.isClosed)
  have h2 := rat_left_comp_hom A (1 : 𝟙_ (Ob L) ⟶ A)
  rw [← hg, Category.assoc] at h2
  simpa using h2

/-- The division map `(x, y) ↦ x y⁻¹` of `A` restricted to `C × C` lands in `C`, so it factors
through the reduced subscheme `C`. -/
theorem exists_div (hT : IsRatSubgroup A T) (hC : MaxIrr A T C) :
    ∃ ψ : redSub C hC.isClosed ⊗ redSub C hC.isClosed ⟶ redSub C hC.isClosed,
      ψ ≫ redSubι C hC.isClosed =
        (fst _ _ ≫ redSubι C hC.isClosed) * (snd _ _ ≫ redSubι C hC.isClosed)⁻¹ := by
  set Y := redSub C hC.isClosed with hY
  set j := redSubι C hC.isClosed with hj
  haveI : IsIntegral Y.left := isIntegral_redSub hC.isClosed hC.isIrreducible
  haveI : IsIntegral (Y ⊗ Y).left := inferInstance
  haveI : IrreducibleSpace (Y ⊗ Y).left := inferInstance
  haveI : LocallyOfFiniteType (Y ⊗ Y).hom := by
    change LocallyOfFiniteType (pullback.fst Y.hom Y.hom ≫ Y.hom)
    infer_instance
  obtain ⟨zY, hzY⟩ := exists_zero hC
  let φ : Y ⊗ Y ⟶ A := (fst Y Y ≫ j) * (snd Y Y ≫ j)⁻¹
  have hRT : ∀ s ∈ (Set.univ : Set (Y ⊗ Y).left), φ.left s ∈ T := by
    refine image_subset_of_forall_rationalPoint (Y ⊗ Y).hom A.hom φ.left (Over.w φ) Set.univ
      isClosed_univ T hT.isClosed ?_
    intro t ht _
    let u : 𝟙_ (Ob L) ⟶ Y ⊗ Y := ofSection (Y ⊗ Y) t ht
    have e : t ≫ φ.left = (u ≫ φ).left := rfl
    have e2 : u ≫ φ = ((u ≫ fst Y Y) ≫ j) * ((u ≫ snd Y Y) ≫ j)⁻¹ := by
      simp only [φ, MonObj.comp_mul, GrpObj.comp_inv, Category.assoc]
    rw [e, e2]
    exact hT.mul _ _ (hC.subset.trans' (range_comp_redSubι_subset hC _))
      (hT.inv _ (hC.subset.trans' (range_comp_redSubι_subset hC _)))
  have hRT' : Set.range φ.left ⊆ T := by
    rintro _ ⟨s, rfl⟩
    exact hRT s trivial
  have hP2 : lift (𝟙 Y) (toUnit Y ≫ zY) ≫ φ = j := by
    simp only [φ, MonObj.comp_mul, GrpObj.comp_inv, Category.assoc]
    rw [lift_fst_assoc, lift_snd_assoc, Category.id_comp, Category.assoc, hzY]
    simp
  have hCR : C ⊆ Set.range φ.left := by
    intro c hc
    rw [← range_redSubι C hC.isClosed] at hc
    obtain ⟨z, rfl⟩ := hc
    refine ⟨(lift (𝟙 Y) (toUnit Y ≫ zY)).left z, ?_⟩
    exact congrArg (fun f : Y ⟶ A => f.left z) hP2
  have hirrR : IsIrreducible (Set.range φ.left) := by
    have := (IrreducibleSpace.isIrreducible_univ (Y ⊗ Y).left).image φ.left
      φ.left.continuous.continuousOn
    rwa [Set.image_univ] at this
  have hRC : Set.range φ.left ⊆ C :=
    subset_closure.trans (hC.maximal _ hirrR.closure
      (closure_minimal hRT' hT.isClosed) (hCR.trans subset_closure))
  haveI : IsReduced (Y ⊗ Y).left := inferInstance
  obtain ⟨ψ', hψ'⟩ := exists_lift_of_isClosedImmersion j.left φ.left
    (by rw [hj, range_redSubι]; exact hRC)
  refine ⟨Over.homMk ψ' ?_, Over.OverMorphism.ext hψ'⟩
  calc ψ' ≫ Y.hom = ψ' ≫ j.left ≫ A.hom := rfl
    _ = φ.left ≫ A.hom := by rw [← Category.assoc, hψ']
    _ = (Y ⊗ Y).hom := Over.w φ

end Group

end KLOS.AV.Poincare

end
