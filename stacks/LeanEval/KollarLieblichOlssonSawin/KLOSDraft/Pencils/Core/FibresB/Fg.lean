module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Defs
public import StacksFrontier.AlgebraicGeometry.Varieties.FunctionFieldEquivalence.FunctionField
public import StacksCore.FieldTheory.AlgebraicClosure

set_option maxSynthPendingDepth 3

/-!
# Finite generation of the function field and of pencil fields (cluster P-core)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.FibresB

variable {X : Scheme.{u}} [IsIntegral X] {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

namespace Fg

theorem essFiniteType_of_trdeg_one {k K : Type*} [Field k] [Field K] [Algebra k K]
    [Algebra.EssFiniteType k K] {F : IntermediateField k K} (hF : Algebra.trdeg k F = 1) :
    Algebra.EssFiniteType k F := by
  obtain ⟨ι, x, hs⟩ := exists_isTranscendenceBasis' k F
  have hcard : Cardinal.mk ι = 1 := by
    have := hs.cardinalMk_eq_trdeg
    rw [hF] at this
    exact this
  haveI : Finite ι := Cardinal.lt_aleph0_iff_finite.mp (by rw [hcard]; exact Cardinal.one_lt_aleph0)
  let E : IntermediateField k F := IntermediateField.adjoin k (Set.range x)
  have hE : Algebra.EssFiniteType k E :=
    (IntermediateField.essFiniteType_iff).mpr (IntermediateField.fg_adjoin_of_finite (Set.finite_range x))
  haveI : Algebra.IsAlgebraic E F := hs.isAlgebraic_field
  haveI : Algebra.EssFiniteType E K := Algebra.EssFiniteType.of_comp k E K
  haveI : FiniteDimensional E (algebraicClosure E K) :=
    finiteDimensional_algebraicClosure_of_essFiniteType E K
  let φ : F →ₐ[E] algebraicClosure E K :=
    (IsScalarTower.toAlgHom E F K).codRestrict (algebraicClosure E K).toSubalgebra fun y =>
      (mem_algebraicClosure_iff).mpr (Algebra.IsAlgebraic.isAlgebraic (R := E) y).algebraMap
  haveI : Module.Finite E F :=
    Module.Finite.of_injective φ.toLinearMap (fun a b h => by
      apply (algebraMap F K).injective
      exact congrArg (fun z : algebraicClosure E K => (z : K)) h)
  haveI : Algebra.EssFiniteType E F := inferInstance
  exact Algebra.EssFiniteType.comp k E F

end Fg

/-- `K(X)` is finitely generated over `k` (`X` is of finite type over `k`). -/
theorem essFiniteType_functionField (hX : NPVar X k f) :
    letI := functionFieldAlgebra f
    Algebra.EssFiniteType k X.functionField := by
  haveI := hX.isProper
  haveI : IsVariety k f := { }
  let V : Variety k := ⟨X, f⟩
  have h := varietyFunctionField_essFiniteType V
  have e : functionFieldAlgebra f = varietyFunctionFieldAlgebra V := by
    rw [varietyFunctionFieldAlgebra_eq_germToFunctionField]
    rfl
  rw [e]
  exact h

/-- A subfield `k ⊆ F ⊆ K(X)` of transcendence degree one is finitely generated over `k`
(`F` is algebraic over `k(a)` for a transcendental `a`, and the algebraic closure of `k(a)` in the
finitely generated extension `K(X)` is finite over `k(a)`: `module_finite_algebraicClosure_of_fg`,
Stacks 037J). -/
theorem essFiniteType_pencilField (hX : NPVar X k f) (F : PencilField f) (hF : F.IsPencil f) :
    letI := functionFieldAlgebra f
    Algebra.EssFiniteType k F := by
  letI := functionFieldAlgebra f
  haveI := essFiniteType_functionField hX
  exact Fg.essFiniteType_of_trdeg_one hF

end KLOS.FibresB

end
