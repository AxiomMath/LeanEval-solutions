module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.Defs
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.DegreeDivisibility
public import StacksFrontier.AlgebraicGeometry.AmpleAffineAvoidance.AmpleFiniteSet
public import Mathlib.AlgebraicGeometry.QuasiAffine

set_option maxSynthPendingDepth 3

/-!
# S1: a proper reduced connected quasi-affine scheme over a field is a point
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order TopologicalSpace

universe u

namespace KLOS.S893

theorem subsingleton_of_quasiAffine_proper {D : Scheme.{u}} {k : Type u} [Field k]
    (g : D ⟶ Spec (.of k)) [IsProper g] [IsReduced D] [ConnectedSpace D] [D.IsQuasiAffine] :
    Subsingleton D := by
  have hF : IsField Γ(D, ⊤) := isField_globalSections_of_isReduced_of_connectedSpace k g
  letI : Field Γ(D, ⊤) := hF.toField
  have : Subsingleton (Spec Γ(D, ⊤)) := inferInstanceAs (Subsingleton (PrimeSpectrum Γ(D, ⊤)))
  exact (D.toSpecΓ.isOpenEmbedding.isEmbedding.injective).subsingleton

theorem quasiAffine_of_closedImmersion {C D : Scheme.{u}} (i : D ⟶ C) [IsClosedImmersion i]
    [CompactSpace D] (V : C.Opens) [V.toScheme.IsQuasiAffine]
    (h : Set.range i ⊆ (V : Set C)) : D.IsQuasiAffine := by
  have hr : Set.range i ⊆ Set.range V.ι := by rwa [V.range_ι]
  let i' : D ⟶ V.toScheme := IsOpenImmersion.lift V.ι i hr
  have hfac : i' ≫ V.ι = i := IsOpenImmersion.lift_fac V.ι i hr
  have : IsImmersion i' := by
    rw [isImmersion_eq_inf]
    refine ⟨?_, ?_⟩
    · have : IsPreimmersion (i' ≫ V.ι) := by rw [hfac]; infer_instance
      exact IsPreimmersion.of_comp i' V.ι
    · have hrange : Set.range i' = V.ι ⁻¹' Set.range i := by
        ext x
        constructor
        · rintro ⟨y, rfl⟩
          exact ⟨y, by rw [← hfac]; rfl⟩
        · rintro hx
          obtain ⟨y, hy⟩ := hx
          refine ⟨y, ?_⟩
          apply V.ι.isOpenEmbedding.injective
          rw [← hfac] at hy
          exact hy
      show IsLocallyClosed (Set.range i')
      rw [hrange]
      exact (i.isClosedEmbedding.isClosed_range.preimage V.ι.continuous).isLocallyClosed
  exact Scheme.IsQuasiAffine.of_isImmersion i'

end KLOS.S893
end
