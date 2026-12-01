module

public import StacksFrontier.AlgebraicGeometry.Curves.NodalUnramifiedArbitraryField
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.FieldValuedPointCount
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.Defs
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

set_option maxSynthPendingDepth 3

/-!
# A smooth curve over a field of characteristic `0` has a point over a finite Galois extension (R1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.MordellWeil.Small

theorem exists_closed_point {K : Type u} [Field K] {C : Scheme.{u}} (f : C ⟶ Spec (.of K))
    [IsCurve K f] : ∃ x : C, IsClosed ({x} : Set C) := by
  have : JacobsonSpace C := LocallyOfFiniteType.jacobsonSpace f
  obtain ⟨x, hx⟩ : (closedPoints C).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h
    have := closure_closedPoints (X := C)
    rw [h, closure_empty] at this
    exact Set.empty_ne_univ this
  exact ⟨x, hx⟩

theorem exists_galois_algHom (K : Type u) [Field K] [CharZero K] (E : Type u) [Field E]
    [Algebra K E] [FiniteDimensional K E] :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : FiniteDimensional K L) (_ : IsGalois K L),
      Nonempty (E →ₐ[K] L) := by
  letI : Algebra K (AlgebraicClosure E) := inferInstance
  haveI : IsScalarTower K E (AlgebraicClosure E) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.IsAlgebraic K (AlgebraicClosure E) :=
    Algebra.IsAlgebraic.trans K E (AlgebraicClosure E)
  haveI : Algebra.IsSeparable K (AlgebraicClosure E) :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  haveI : Normal K (AlgebraicClosure E) := inferInstance
  refine ⟨↥(IntermediateField.normalClosure K E (AlgebraicClosure E)), inferInstance,
    inferInstance, normalClosure.is_finiteDimensional K E (AlgebraicClosure E), ?_,
    ⟨(normalClosure.algHomEquiv (F := K) (K := E) (L := AlgebraicClosure E)).symm
      (IsScalarTower.toAlgHom K _ _)⟩⟩
  haveI : IsAlgClosure K (AlgebraicClosure E) := ⟨inferInstance, inferInstance⟩
  haveI : IsGalois K (AlgebraicClosure E) := IsAlgClosure.isGalois K _
  exact IsGalois.normalClosure K E (AlgebraicClosure E)

theorem exists_finite_galois_point' (K : Type u) [Field K] [CharZero K] (C : Scheme.{u})
    (f : C ⟶ Spec (.of K)) [IsCurve K f] [Smooth f] :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : FiniteDimensional K L) (_ : IsGalois K L),
      ∃ σ : Spec (.of L) ⟶ pullback f (Spec.map (CommRingCat.ofHom (algebraMap K L))),
        σ ≫ pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap K L))) = 𝟙 _ := by
  obtain ⟨x, hx⟩ := exists_closed_point f
  letI : Algebra K (C.residueField x) := (fieldToResidue f x).hom.toAlgebra
  haveI : Module.Finite K (C.residueField x) := Stacks.Curves.module_finite_fieldToResidue f x hx
  obtain ⟨L, _, _, _, _, ⟨φ⟩⟩ := exists_galois_algHom K (C.residueField x)
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  have key : fieldToResidue f x ≫ CommRingCat.ofHom φ.toRingHom =
      CommRingCat.ofHom (algebraMap K L) := by
    ext c
    exact φ.commutes c
  have ha := (Stacks.EtaleCohomology.fromSpecResidueField_comp_eq_iff f L x
    (CommRingCat.ofHom φ.toRingHom)).2 key
  exact ⟨pullback.lift _ (𝟙 _) ha, pullback.lift_snd _ _ ha⟩

end KLOS.MordellWeil.Small

end
