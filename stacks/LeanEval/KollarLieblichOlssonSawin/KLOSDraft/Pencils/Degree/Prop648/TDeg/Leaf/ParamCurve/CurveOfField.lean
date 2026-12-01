module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Defs
public import StacksFrontier.AlgebraicGeometry.Curves.FunctionFieldCategories

set_option maxSynthPendingDepth 3

/-!
# A finitely generated field of transcendence degree one is the function field of a normal projective curve (Stacks 0BY1)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS.Pencil.ParamCurve

/-- **Stacks 0BY1.**  A finitely generated field extension `K/k` of transcendence degree one is
the function field of a normal projective curve over `k`. -/
theorem exists_normalProjectiveCurve (k : Type u) [Field k] (K : Type u) [Field K] [Algebra k K]
    (hK : Algebra.EssFiniteType k K) (htr : Algebra.trdeg k K = 1) :
    ∃ (Γ : Scheme.{u}) (p : Γ ⟶ Spec (.of k)) (h : IsCurve k p), IsProjectiveMorphism p ∧
      IsNormal Γ ∧ Nonempty (letI := h; letI := AlgebraicGeometry.functionFieldAlgebra k p;
        Γ.functionField ≃ₐ[k] K) := by
  let Fobj : FinitelyGeneratedFieldExtension k := ⟨CommAlgCat.of k K, ⟨Field.toIsField K, hK⟩⟩
  let V := affineModelOfFieldExtension Fobj
  have eK := affineModelFunctionFieldAlgEquivOver Fobj
  have hcurve : IsCurve k V.structureMap := (isCurve_iff_trdeg_functionField_eq_one V).2 (by
    exact eK.trdeg_eq.trans htr)
  let C0 : Curve k := ⟨V, hcurve⟩
  obtain ⟨N, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := normalProjectiveCurveToCurve k) C0
  have e1 := (functionFieldFunctor k).mapIso ((ObjectProperty.ι (Variety.IsCurveProperty k)).mapIso e)
  have e2 := ((ObjectProperty.ι _).mapIso e1.unop.symm)
  have e3 := CommAlgCat.algEquivOfIso e2
  haveI : IsCurve k N.obj.obj.hom := N.property.1
  refine ⟨N.obj.obj.left, N.obj.obj.hom, N.property.1, N.property.2.1, N.property.2.2, ?_⟩
  letI := AlgebraicGeometry.functionFieldAlgebra k N.obj.obj.hom
  let Nvar : Variety k := { toScheme := N.obj.obj.left, structureMap := N.obj.obj.hom }
  refine ⟨AlgEquiv.ofRingEquiv (f := (e3.trans eK).toRingEquiv) (fun a => ?_)⟩
  have h := (e3.trans eK).commutes a
  have h2 : algebraMap k N.obj.obj.left.functionField a = functionFieldAlgebraMap Nvar a :=
    (DFunLike.congr_fun (functionFieldAlgebraMap_eq_germToFunctionField Nvar) a).symm
  rw [h2]
  exact h

end KLOS.Pencil.ParamCurve

end
