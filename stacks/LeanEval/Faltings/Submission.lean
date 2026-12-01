import Mathlib
import LeanEval.Faltings.Helpers
import LeanEval.Faltings.ChallengeDeps
import LeanEval.Faltings.Mordell.FunctionField.Adele.Basic
import LeanEval.Faltings.Mordell.FunctionField.Adele.Embedding
import LeanEval.Faltings.Mordell.FunctionField.Genus
import LeanEval.Faltings.Mordell.FunctionField.Place.Basic
import LeanEval.Faltings.Mordell.FunctionField.Place.Poles
import LeanEval.Faltings.Mordell.MordellConjecture.FunctionField

set_option maxSynthPendingDepth 3

namespace Submission

open _root_.LeanEval
open _root_.LeanEval.AlgebraicGeometry
open _root_.LeanEval.AlgebraicGeometry.Faltings
open _root_.LeanEval.AlgebraicGeometry.Faltings.BundledFunctionField
open _root_.LeanEval.AlgebraicGeometry.Faltings.Place
open _root_.LeanEval.AlgebraicGeometry.Faltings.ValuationSubalgebra
namespace LeanEval.AlgebraicGeometry.Faltings

variable (K F : Type*) [Field K] [Field F] [Algebra K F]

variable (v : Place K F)

instance : HasMemOrInvMem v where
  mem_or_inv_mem := v.mem_or_inv_mem'

instance : Algebra v F := inferInstanceAs (Algebra v.toSubalgebra F)
instance : IsScalarTower K v F := inferInstanceAs (IsScalarTower K v.toSubalgebra F)
instance : IsFractionRing v F := inferInstanceAs (IsFractionRing v.toValuationSubring F)

end LeanEval.AlgebraicGeometry.Faltings

end Submission

namespace Faltings.LeanEval

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

def placeEquiv : _root_.LeanEval.AlgebraicGeometry.Faltings.Place K F ≃ Faltings.Place K F where
  toFun v := { v.toSubalgebra, v.toValuationSubring with ne_top := v.ne_top }
  invFun w :=
    { toValuationSubalgebra := { w.toSubalgebra, w.toValuationSubring with }
      ne_top := w.ne_top }
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem mem_placeEquiv {v : _root_.LeanEval.AlgebraicGeometry.Faltings.Place K F} {x : F} :
    x ∈ (placeEquiv v).toSubalgebra ↔ x ∈ v :=
  Iff.rfl

end Faltings.LeanEval

namespace Faltings.LeanEval

open _root_.LeanEval.AlgebraicGeometry.Faltings (BundledFunctionField integralAdele)

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

def valuationRingEquiv (v : _root_.LeanEval.AlgebraicGeometry.Faltings.Place K F) :
    v ≃+* (placeEquiv v).toValuationSubring where
  toFun x := ⟨x.1, x.2⟩
  invFun y := ⟨y.1, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

noncomputable def residueFieldLinearEquiv
    (v : _root_.LeanEval.AlgebraicGeometry.Faltings.Place K F) :
    IsLocalRing.ResidueField v ≃ₗ[K] (placeEquiv v).ResidueField where
  __ := IsLocalRing.ResidueField.mapEquiv (valuationRingEquiv v)
  map_smul' c a := by
    rw [Algebra.smul_def, Algebra.smul_def]
    exact map_mul (IsLocalRing.ResidueField.mapEquiv (valuationRingEquiv v)) _ _

theorem rank_residueField_eq_one_iff (v : _root_.LeanEval.AlgebraicGeometry.Faltings.Place K F) :
    Module.rank K (IsLocalRing.ResidueField v) = 1 ↔ (placeEquiv v).IsDegreeOne := by
  rw [Faltings.Place.IsDegreeOne, (residueFieldLinearEquiv v).rank_eq]

variable (K F) in
noncomputable def adeleLinearEquiv :
    _root_.LeanEval.AlgebraicGeometry.Faltings.Adele K F ≃ₗ[K] Faltings.Adele K F where
  toFun a := ⟨fun w ↦ a (placeEquiv.symm w),
    placeEquiv.symm.injective.tendsto_cofinite.eventually a.2⟩
  invFun α := ⟨fun v ↦ α (placeEquiv v), placeEquiv.injective.tendsto_cofinite.eventually α.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem adeleLinearEquiv_apply (a : _root_.LeanEval.AlgebraicGeometry.Faltings.Adele K F)
    (w : Faltings.Place K F) : adeleLinearEquiv K F a w = a (placeEquiv.symm w) :=
  rfl

@[simp]
theorem adeleLinearEquiv_symm_apply (α : Faltings.Adele K F)
    (v : _root_.LeanEval.AlgebraicGeometry.Faltings.Place K F) :
    (adeleLinearEquiv K F).symm α v = α (placeEquiv v) :=
  rfl

variable (K F) in
theorem map_integralAdele :
    (integralAdele K F).map (adeleLinearEquiv K F : _ →ₗ[K] Faltings.Adele K F) =
      Faltings.Adele.integral K F := by
  ext α
  refine ⟨?_, fun hα ↦ ⟨(adeleLinearEquiv K F).symm α, fun v ↦ hα (placeEquiv v),
    (adeleLinearEquiv K F).apply_symm_apply α⟩⟩
  rintro ⟨a, ha, rfl⟩ w
  exact ha (placeEquiv.symm w)

theorem finite_setOf_rank_residueField_eq_one
    (h : {w : Faltings.Place K F | w.IsDegreeOne}.Finite) :
    {v : _root_.LeanEval.AlgebraicGeometry.Faltings.Place K F |
      Module.rank K (IsLocalRing.ResidueField v) = 1}.Finite := by
  refine (h.preimage placeEquiv.injective.injOn).subset fun v hv ↦ ?_
  exact (rank_residueField_eq_one_iff v).mp hv

end Faltings.LeanEval

namespace Submission

open _root_.LeanEval
open _root_.LeanEval.AlgebraicGeometry
open _root_.LeanEval.AlgebraicGeometry.Faltings
open _root_.LeanEval.AlgebraicGeometry.Faltings.BundledFunctionField
open _root_.LeanEval.AlgebraicGeometry.Faltings.Place
open _root_.LeanEval.AlgebraicGeometry.Faltings.ValuationSubalgebra
namespace LeanEval.AlgebraicGeometry.Faltings

variable (K F : Type*) [Field K] [Field F] [Algebra K F]

variable {F}

theorem finite_setOf_place_notMem [BundledFunctionField K F] (x : F) :
    {v : Place K F | x ∉ v}.Finite :=
  (_root_.Faltings.Place.finite_setOf_notMem x).preimage
    _root_.Faltings.LeanEval.placeEquiv.injective.injOn

variable (F)

open scoped RestrictedProduct

open RestrictedProduct

variable {F}

def Adele.principal [BundledFunctionField K F] : F →+* Adele K F where
  toFun x := ⟨fun _ ↦ x, finite_setOf_place_notMem K x⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

variable (F)

instance [BundledFunctionField K F] : Algebra F (Adele K F) where
  smul x a := ⟨x • a, (Adele.principal K x * a).2⟩
  algebraMap := Adele.principal K
  commutes' _ _ := mul_comm ..
  smul_def' _ _ := rfl

instance [BundledFunctionField K F] : IsScalarTower K F (Adele K F) :=
  .of_algebraMap_eq fun _ ↦ rfl

noncomputable def genus [BundledFunctionField K F] : ℕ := Module.finrank K
  (Adele K F ⧸ integralAdele K F ⊔ (IsScalarTower.toAlgHom K F _).toLinearMap.range)

end LeanEval.AlgebraicGeometry.Faltings

end Submission

namespace Faltings.LeanEval

open _root_.LeanEval.AlgebraicGeometry.Faltings (BundledFunctionField integralAdele)

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

variable (K F) in
theorem map_range_toAlgHom [BundledFunctionField K F] :
    (LinearMap.range (IsScalarTower.toAlgHom K F
        (_root_.LeanEval.AlgebraicGeometry.Faltings.Adele K F)).toLinearMap).map
      (adeleLinearEquiv K F : _ →ₗ[K] Faltings.Adele K F) = Faltings.Adele.principal K F := by
  obtain ⟨ι, hι, hrange⟩ := Faltings.Adele.exists_algHom_range_eq_principal K F
  have hcomp : (adeleLinearEquiv K F : _ →ₗ[K] Faltings.Adele K F) ∘ₗ
      (IsScalarTower.toAlgHom K F
        (_root_.LeanEval.AlgebraicGeometry.Faltings.Adele K F)).toLinearMap =
      ι.toLinearMap :=
    LinearMap.ext fun x ↦ RestrictedProduct.ext _ _ fun w ↦ (hι x w).symm
  rw [← LinearMap.range_comp, hcomp, ← hrange]
  ext α
  simp

variable (K F) in
theorem genus_eq [BundledFunctionField K F] :
    Submission.LeanEval.AlgebraicGeometry.Faltings.genus K F = Faltings.genus K F :=
  (Submodule.Quotient.equiv _ _ (adeleLinearEquiv K F) (by
    rw [Submodule.map_sup, map_integralAdele, map_range_toAlgHom])).finrank_eq

end Faltings.LeanEval

namespace Submission

open _root_.LeanEval
open _root_.LeanEval.AlgebraicGeometry
open _root_.LeanEval.AlgebraicGeometry.Faltings
open _root_.LeanEval.AlgebraicGeometry.Faltings.BundledFunctionField
open _root_.LeanEval.AlgebraicGeometry.Faltings.Place
open _root_.LeanEval.AlgebraicGeometry.Faltings.ValuationSubalgebra
namespace LeanEval.AlgebraicGeometry.Faltings

variable (K F : Type*) [Field K] [Field F] [Algebra K F]

theorem faltings [NumberField K] [BundledFunctionField K F] (h : 2 ≤ genus K F) :
    {v : Place K F | Module.rank K (IsLocalRing.ResidueField v) = 1}.Finite :=
  _root_.Faltings.LeanEval.finite_setOf_rank_residueField_eq_one
    (_root_.Faltings.finite_setOf_place_isDegreeOne
      (_root_.Faltings.LeanEval.genus_eq K F ▸ h))

end LeanEval.AlgebraicGeometry.Faltings

end Submission
