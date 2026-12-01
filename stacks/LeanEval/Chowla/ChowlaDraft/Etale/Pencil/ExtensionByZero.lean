module

public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.ULABase
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.ExtensionByZeroBase
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.MorphismInstances
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.CoverTriangle
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionUnboundedDirectImage
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Torsion.TorsionCohomologySingle
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmoothBaseChange.CurveHigherDegreeClasses
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.LowerShriekCompactification
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleDerivedSectionsRestriction
public import StacksFrontier.Algebra.Homology.HomotopyCategory.ExactFunctorHomology
public import StacksFrontier.CategoryTheory.Sites.Point.UniverseChangeFiber
public import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryCompQh

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Existence of `j_! L` inside `D(X_ét)` (abelian sheaves)

For an open immersion `j : U ⟶ X` and `L : D(U_ét)` we construct `K = j_! L` as the derived functor of the
abelian-sheaf extension by zero `Stacks.EtaleCohomology.extensionByZero`, and show it satisfies
`ChowlaDraft.Pencil.IsExtensionByZero j K L`, is `≥ m` when `L` is, and has torsion cohomology
sheaves when `L` has.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology

attribute [local instance] HasDerivedCategory.standard isGrothendieckAbelian_sheaf_smallEtale_objectUniverse

universe u

namespace ChowlaDraft.Pencil

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]

/-- An exact functor of abelian categories preserves `IsGE` on derived categories. -/
theorem isGE_mapDerivedCategory_obj {A B : Type*} [Category A] [Abelian A] [HasDerivedCategory A]
    [Category B] [Abelian B] [HasDerivedCategory B] (F : A ⥤ B) [F.Additive]
    [Limits.PreservesFiniteLimits F] [Limits.PreservesFiniteColimits F]
    (L : DerivedCategory A) (m : ℤ) (hL : L.IsGE m) : (F.mapDerivedCategory.obj L).IsGE m := by
  rw [DerivedCategory.isGE_iff] at hL ⊢
  intro i hi
  exact Limits.IsZero.of_iso (Functor.map_isZero F (hL i hi))
    (((F.mapDerivedCategoryHomologyIso i).app L))

/-- **Existence of `j_! L` in `D(X_ét)`** with `IsExtensionByZero`, bounded below and torsion cohomology
sheaves whenever `L` is. -/
theorem exists_isExtensionByZero (L : smallEtaleDerivedCategory U) (m : ℤ) (hLm : L.IsGE m)
    (hLt : Stacks.Torsion.torsionCohomologyProperty.{u + 1} U.smallEtaleTopology L) :
    ∃ K : smallEtaleDerivedCategory X, IsExtensionByZero j K L ∧ K.IsGE m ∧
      Stacks.Torsion.torsionCohomologyProperty.{u + 1} X.smallEtaleTopology K :=
  ⟨(derivedExtensionByZeroAb j).obj L, isExtensionByZero_derivedExtensionByZeroAb j L,
    isGE_mapDerivedCategory_obj _ L m hLm,
    torsionCohomologyProperty_extensionByZero_mapDerivedCategory.{u, 0} j L hLt⟩

section Kummer

variable (X' : Scheme.{u}) (n : ℕ)

/-- The constant sheaf `ℤ/n` is killed by `n`, hence torsion for `n > 0`. -/
theorem torsionCohomologyProperty_smallEtaleConstantZModComplex (hn : 0 < n) :
    Stacks.Torsion.torsionCohomologyProperty.{u + 1} X'.smallEtaleTopology
      (smallEtaleConstantZModComplex X' n) := by
  refine Stacks.Torsion.torsionCohomologyProperty_singleFunctor (J := X'.smallEtaleTopology) _ ?_
  refine Stacks.EtaleCohomology.torsionSheafProperty_of_pos_nsmul_id_eq_zero (n := n) hn ?_
  rw [← (constantSheaf X'.smallEtaleTopology Ab.{u + 1}).map_id, ← Functor.map_nsmul]
  have h : n • 𝟙 (AddCommGrpCat.of (ULift.{u + 1} (ZMod n))) = 0 := by
    ext a
    have : (n • a : ULift.{u + 1} (ZMod n)) = 0 := by
      apply ULift.ext
      simp
    simpa using this
  rw [h]
  exact Functor.map_zero _ _ _

instance isGE_smallEtaleConstantZModComplex : (smallEtaleConstantZModComplex X' n).IsGE 0 := by
  unfold smallEtaleConstantZModComplex smallEtaleConstantComplexAb
  infer_instance

end Kummer

section KummerSheafComplex

variable {A : Type u} [CommRing A] (G : A) (ℓ : ℕ)

instance isGE_kummerSheafComplex : (kummerSheafComplex G ℓ).IsGE 0 := by
  unfold kummerSheafComplex
  infer_instance

/-- The Kummer sheaf complex has torsion cohomology sheaves (it is a sheaf of `ℤ/ℓ`-modules in
degree `0`; compare `torsionCohomologyProperty_smallEtaleConstantZModComplex`). -/
theorem torsionCohomologyProperty_kummerSheafComplex [Fact ℓ.Prime] :
    Stacks.Torsion.torsionCohomologyProperty.{u + 1}
      (Spec (CommRingCat.of A)).smallEtaleTopology (kummerSheafComplex G ℓ) := by
  refine Stacks.Torsion.torsionCohomologyProperty_singleFunctor
    (J := (Spec (CommRingCat.of A)).smallEtaleTopology) _ ?_
  exact Stacks.EtaleCohomology.torsionSheafProperty_of_pos_nsmul_id_eq_zero (n := ℓ)
    (Fact.out : ℓ.Prime).pos (nsmul_id_forgetZMod_eq_zero ℓ _ _)

end KummerSheafComplex

section KummerPushforward

variable {A : Type u} [CommRing A] (G : A) (ℓ : ℕ)

instance isGE_kummerPushforward : (kummerPushforward G ℓ).IsGE 0 := by
  have : (smallEtaleConstantZModComplex (Spec (CommRingCat.of (QuadraticCover.Ring G))) ℓ).IsGE 0 :=
    inferInstance
  exact Stacks.DerivedFunctor.isGE_totalRightDerived_obj
    (smallEtalePushforwardAb (QuadraticCover.coverHom G)) _ 0

/-- The pushforward along the Kummer (quadratic) cover satisfies `Stacks.Torsion.torsionCohomologyProperty` on the small étale site of `Spec A`. -/
theorem torsionCohomologyProperty_kummerPushforward [Fact ℓ.Prime] :
    Stacks.Torsion.torsionCohomologyProperty.{u + 1}
      (Spec (CommRingCat.of A)).smallEtaleTopology (kummerPushforward G ℓ) := by
  have h1 := isGE_smallEtaleConstantZModComplex (Spec (CommRingCat.of (QuadraticCover.Ring G))) ℓ
  have h2 := torsionCohomologyProperty_smallEtaleConstantZModComplex
    (Spec (CommRingCat.of (QuadraticCover.Ring G))) ℓ (Fact.out : ℓ.Prime).pos
  have hf := QuadraticCover.isFinite_coverHom G
  have hp : IsProper (QuadraticCover.coverHom G) := inferInstance
  have : QuasiCompact (QuadraticCover.coverHom G) := quasiCompact_of_isProper _
  have : QuasiSeparated (QuadraticCover.coverHom G) :=
    haveI := isSeparated_of_isProper (QuadraticCover.coverHom G)
    quasiSeparated_of_isSeparated _
  exact torsionCohomologyProperty_smallEtaleDerivedPushforwardAb (QuadraticCover.coverHom G)
    (smallEtaleConstantZModComplex (Spec (CommRingCat.of (QuadraticCover.Ring G))) ℓ) (0 : ℤ) h1 h2

end KummerPushforward

end ChowlaDraft.Pencil
