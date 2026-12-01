module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Extend
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceEval
public import StacksFrontier.AlgebraicGeometry.Curves.PrescribedLowCohomologyFieldExtension
public import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Normal

set_option maxSynthPendingDepth 3

/-!
# Helper lemmas for `curve_extend_generic` (C2b)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KLOS.Descent

universe u

namespace KLOS.Descent

/-- A morphism from a dense open of a normal curve over `L` to an abelian variety over `L`
extends to the whole curve. -/
theorem exists_extend_of_dense_open {L : Type u} [Field L]
    (C J : Over (Spec (.of L))) [GrpObj J] [IsAbelianVariety L J]
    [IsCurve L C.hom] [IsNormal C.left] (V : C.left.Opens) (hV : Dense (V : Set C.left))
    (φ : V.toScheme ⟶ J.left) (hφ : φ ≫ J.hom = V.ι ≫ C.hom) :
    ∃ Ψ : C ⟶ J, V.ι ≫ Ψ.left = φ := by
  let p : C.left.PartialMap J.left := ⟨V, hV, φ⟩
  haveI : p.IsOver (Spec (.of L)) := ⟨hφ⟩
  obtain ⟨Ψ, hΨ⟩ := KLOS.AV.exists_unique_hom_of_rationalMap_curve C J p.toRationalMap
  refine ⟨Ψ, ?_⟩
  have h1 : p.equiv Ψ.left.toPartialMap := by
    rw [← Scheme.PartialMap.toRationalMap_eq_iff]
    exact hΨ.1.symm
  haveI : IsSeparated (J.left ↘ Spec (.of L)) := inferInstanceAs (IsSeparated J.hom)
  have h2 := (Scheme.PartialMap.equiv_toPartialMap_iff_of_isSeparated (S := Spec (.of L))).1 h1
  exact h2.symm

variable {k : Type u} [Field k] (F : Type u) [Field F] [Algebra k F]

/-- Extension from the preimage of a nonempty open `U ⊆ C` to the whole base change `C_F`. -/
theorem exists_extend_baseChange
    (C : Over (Spec (CommRingCat.of k))) (hC1 : IsCurve k C.hom) (hC3 : Smooth C.hom)
    (hC4 : GeometricallyIrreducible C.hom)
    (J : Over (Spec (CommRingCat.of F))) [GrpObj J] [IsAbelianVariety F J]
    (U : C.left.Opens) (hU : Nonempty U)
    (φ : (pullback.fst C.hom (specStruct k F) ⁻¹ᵁ U).toScheme ⟶ J.left)
    (hφ : φ ≫ J.hom = (pullback.fst C.hom (specStruct k F) ⁻¹ᵁ U).ι ≫
      pullback.snd C.hom (specStruct k F)) :
    ∃ Ψ : (baseChangeFun k F).obj C ⟶ J,
      (pullback.fst C.hom (specStruct k F) ⁻¹ᵁ U).ι ≫ Ψ.left = φ := by
  let CF : Over (Spec (CommRingCat.of F)) := (baseChangeFun k F).obj C
  haveI : IsCurve F CF.hom := isCurve_pullback_snd k F C.hom
  haveI : IsIntegral CF.left := isIntegral_pullback_of_smooth k F C.hom
  haveI : Smooth CF.hom := inferInstanceAs (Smooth (pullback.snd C.hom (specStruct k F)))
  haveI : IsNormal (Spec (CommRingCat.of F)) :=
    isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed F)
  haveI : IsNormal CF.left := isNormal_of_smooth CF.hom
  refine exists_extend_of_dense_open CF J _ ?_ φ hφ
  haveI : IrreducibleSpace CF.left := inferInstance
  refine IsOpen.dense (TopologicalSpace.Opens.isOpen _) ?_
  haveI : Surjective (specStruct k F) := by
    unfold specStruct
    infer_instance
  haveI : Surjective (pullback.fst C.hom (specStruct k F)) := inferInstance
  obtain ⟨u⟩ := hU
  obtain ⟨x, hx⟩ := (inferInstance : Surjective (pullback.fst C.hom (specStruct k F))).surj u.1
  exact ⟨x, by simpa [hx] using u.2⟩

end KLOS.Descent
end
