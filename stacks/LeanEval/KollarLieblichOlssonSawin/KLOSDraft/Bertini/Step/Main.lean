module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Step.Leaves
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Step.Geom
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Fubini

set_option maxSynthPendingDepth 3

/-!
# The uniform Bertini step: assembly from the leaves
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample
  Stacks.SectionsVanishingOnSubscheme KLOS.Bertini CategoryTheory.Limits

universe u

namespace KLOS.Bertini.Step

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  (L : X.Modules) [IsInvertibleModule X L]

theorem isGeneral_step [CharZero k] [IsProper f] (hL : IsAmple X L) (P : Set X) (hPf : P.Finite)
    (hPc : ∀ x ∈ P, IsClosed {x}) (m : ℤ) (hm : GoodDeg f L P m)
    [FiniteDimensional k (VS f L P m)] (D : X.IdealSheafData) (hD : Tuple.GI f D)
    (hdim : (2 : WithBot ℕ∞) ≤ topologicalKrullDim (D.support : Set X)) (hP : P ⊆ D.support) :
    IsGeneral (k := k) (V := VS f L P m) (fun s =>
      Tuple.GI f (D ⊔ zeroSchemeOfSection X (tensorPowModule X L m) (sec s)) ∧
        ¬ (D.support : Set X) ⊆ zeroLocus (tensorPowModule X L m) (sec s)) := by
  classical
  haveI : Infinite k := CharZero.infinite k
  have hirr : IsIrreducible (D.support : Set X) := hD.isIrreducible
  haveI := isIntegral_Yof D hirr
  haveI : IsProper (gY f D) := inferInstance
  haveI : IsInvertibleModule X (tensorPowModule X L m) := isInvertibleModule_tensorPowModule X L m
  haveI : IsInvertibleModule (Yof D) (LY L D m) :=
    Stacks.InvertiblePullback.isInvertibleModule_pullback (ιY D) (tensorPowModule X L m)
  haveI : FiniteDimensional k (VY f L D P m) := by unfold VY; infer_instance
  let K := AlgebraicClosure k
  haveI : IsAlgClosure k K := inferInstance
  have hK : IrreducibleSpace (baseChange (gY f D) K) :=
    irreducibleSpace_baseChange_Yof (f := f) K D hD
  have G1 := isGeneral_geometrically_irreducible_locus (gY f D) (VY f L D P m)
    (isMobile_VY hL P hPf hPc m hm D hirr hdim hP)
    (imageDimGE_VY hL P hPf hPc m hm D hirr hdim hP) K hK
  let r : VS f L P m →ₗ[k] VY f L D P m := (resY f L D P m).rangeRestrict
  have G2 := IsGeneral.comap_surj r (LinearMap.surjective_rangeRestrict _) G1
  refine (G2.and (isGeneral_not_subset_zeroLocus hL P hPf hPc m hm D hirr hdim hP)).mono ?_
  rintro s ⟨hs1, hs2⟩
  refine ⟨?_, hs2⟩
  refine GI_of_irreducible_baseChange (f := f) K _ ?_
  have h3 := irreducible_baseChange_of_Y (f := f) K D
    (zeroLocus (tensorPowModule X L m) (sec s)) (by
      rw [← locus_resY (f := f) (L := L) D P m s (r s).2]; exact hs1)
  rw [Scheme.IdealSheafData.support_sup]
  exact h3

end KLOS.Bertini.Step

end
