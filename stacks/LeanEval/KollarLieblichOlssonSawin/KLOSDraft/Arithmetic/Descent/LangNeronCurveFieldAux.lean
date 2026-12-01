module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.BaseChangeAbelian
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic

set_option maxSynthPendingDepth 3

/-!
# Abelian schemes over a field are abelian varieties (helper for the Lang–Néron field case)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry

universe u

namespace KLOS.Descent

/-- Descent of "abelian variety" along the base change by an isomorphism of fields. -/
theorem isAbelianVariety_of_pullback_iso {F K : Type u} [Field F] [Field K]
    (ρ : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of F)) [IsIso ρ]
    (G : Over (Spec (CommRingCat.of F)))
    [GrpObj G] [GrpObj ((Over.pullback ρ).obj G)]
    (h : IsAbelianVariety K ((Over.pullback ρ).obj G)) : IsAbelianVariety F G := by
  set e : ((Over.pullback ρ).obj G).left ⟶ G.left := pullback.fst G.hom ρ
    with he
  haveI : IsIso e := inferInstance
  set s := ((Over.pullback ρ).obj G).hom with hs
  have hw : G.hom = inv e ≫ s ≫ ρ := by
    rw [IsIso.eq_inv_comp]
    exact pullback.condition
  have hv : IsProperVariety K s := h.toIsProperVariety
  haveI : Nonempty G.left := (inferInstance : Nonempty ((Over.pullback ρ).obj G).left).elim
    fun y => ⟨e y⟩
  haveI : IsIntegral G.left := isIntegral_of_isOpenImmersion (inv e)
  have hg : GeometricallyIntegral s := h.toGeometricallyIntegral
  haveI : IsSeparated G.hom := by rw [hw]; haveI := hv.toIsSeparated; infer_instance
  haveI : LocallyOfFiniteType G.hom := by rw [hw]; haveI := hv.toLocallyOfFiniteType; infer_instance
  haveI : QuasiCompact G.hom := by rw [hw]; haveI := hv.toQuasiCompact; infer_instance
  haveI : IsProper G.hom := by rw [hw]; haveI := hv.toIsProper; infer_instance
  haveI : GeometricallyIntegral G.hom := by
    have : MorphismProperty.RespectsIso (@GeometricallyIntegral) :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    rw [hw]
    exact (MorphismProperty.RespectsIso.precomp (@GeometricallyIntegral) (inv e) _ 
      ((MorphismProperty.RespectsIso.postcomp (@GeometricallyIntegral) ρ _ hg)))
  haveI : IsVariety F G.hom := {}
  haveI : IsProperVariety F G.hom := {}
  exact {}

/-- An abelian scheme over `Spec k` (`k` algebraically closed) is an abelian variety. -/
theorem isAbelianVariety_of_isAbelianScheme_spec {k : Type u} [Field k] [IsAlgClosed k]
    (G : Over (Spec (CommRingCat.of k))) [GrpObj G] [IsAbelianScheme G] :
    IsAbelianVariety k G := by
  let x : Spec (CommRingCat.of k) := IsLocalRing.closedPoint k
  have hx : IsClosed {x} := isClosed_singleton
  have hfib := IsAbelianScheme.fibre_isAbelianVariety (G := G) x
  let ρ := (residueFieldIsoBase (𝟙 (Spec (CommRingCat.of k))) x hx).inv
  have hspec : (Spec (CommRingCat.of k)).fromSpecResidueField x = Spec.map ρ := by
    simp [ρ]
  haveI : IsIso ((Spec (CommRingCat.of k)).fromSpecResidueField x) := by
    rw [hspec]; infer_instance
  exact isAbelianVariety_of_pullback_iso (F := k) (K := (Spec (CommRingCat.of k)).residueField x)
    ((Spec (CommRingCat.of k)).fromSpecResidueField x) G hfib

end KLOS.Descent
end
