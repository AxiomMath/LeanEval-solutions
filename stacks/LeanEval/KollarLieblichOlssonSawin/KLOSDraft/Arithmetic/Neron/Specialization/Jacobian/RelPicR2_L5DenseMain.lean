module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2_L5DenseDescent
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2_Fib

set_option maxSynthPendingDepth 3

/-!
# `pic_trivial_on_dense_open`: assembly (EGA IV 8.5.2)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Stacks.SheafOfModules

universe u

namespace KLOS.Neron.Spec.R2.Dense

theorem pic_trivial_on_dense_open_aux {Y S : Scheme.{u}} {p : Y ⟶ S}
    (hp : RegularFibration p) {K : Type u} [Field K]
    (η : Spec (CommRingCat.of K) ⟶ S) (hη : haveI := hp.isIntegral; IsGenericFieldPoint η)
    (N : Y.picardGroup) (hN : pullbackPicardHom (pullback.fst p η) N = 0) :
    ∃ W : S.Opens, W ≠ ⊥ ∧ pullbackPicardHom (Scheme.Opens.ι (p ⁻¹ᵁ W)) N = 0 := by
  haveI := hp.isIntegral
  haveI := hp.isLocallyNoetherian
  haveI := hp.quasiCompact
  haveI := hp.quasiSeparated
  obtain ⟨x⟩ : Nonempty S := inferInstance
  let V : S.Opens := (S.affineCover.f (S.affineCover.idx x)).opensRange
  have hV : IsAffineOpen V := isAffineOpen_opensRange _
  haveI : Nonempty V := ⟨⟨x, S.affineCover.covers x⟩⟩
  obtain ⟨L, hL, rfl⟩ := exists_picardClass_eq Y.presheaf Y.ringCatIsSheaf N
  have hN' := (pullbackPicardClass_eq_zero_iff (pullback.fst p η) L hL).mp
    ((pullbackPicardHom_picardClass _ L hL).symm.trans hN)
  have hfp : SheafOfModules.IsFinitePresentation (R := structureSheafRing Y.toRingedSpace) L :=
    isFinitePresentation_of_isInvertible_ringedSpace _ L hL
  obtain ⟨e⟩ := hN'
  obtain ⟨g, ⟨e'⟩⟩ := exists_stage_trivial hV η hη L hfp e
  refine ⟨S.basicOpen g.1, basicOpen_ne_bot g, ?_⟩
  refine (pullbackPicardHom_picardClass _ L hL).trans ?_
  exact (pullbackPicardClass_eq_zero_iff _ L hL).mpr ⟨e'⟩

end KLOS.Neron.Spec.R2.Dense
