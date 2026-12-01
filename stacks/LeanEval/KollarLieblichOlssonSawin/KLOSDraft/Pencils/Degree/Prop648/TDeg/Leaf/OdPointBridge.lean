module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.TDeg.Basic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Basics.HasDivClass
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafODModel
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafODModelLocus
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.SectionOrd
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.OD.Principle
public import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.FirstChernClassInjective

set_option maxSynthPendingDepth 3

/-!
# Bridge for `intersectionNumber_OD_point`: `𝒪(m t) ≅ 𝒪_Γ(V(t^m))`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.P648.TDeg.Leaf

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]

/-- Invertible sheaves with the same Weil divisor class are isomorphic (`Pic ↪ Cl`). -/
theorem nonempty_iso_of_weilClass_eq (L N : X.Modules)
    [hL : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    [hN : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 N]
    (h : weilDivisorClassOfInvertibleSheaf X L = weilDivisorClassOfInvertibleSheaf X N) :
    Nonempty (L ≅ N) := by
  have hL' : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mpr hL
  have hN' : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf N :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mpr hN
  refine (Stacks.SheafOfModules.picardClass_eq_iff X.presheaf X.ringCatIsSheaf L N hL' hN').1 ?_
  refine picardToWeilDivisorClassGroup_injective X ?_
  have e1 := weilDivisorClassOfPicardClass_picardClass X L
  have e2 := weilDivisorClassOfPicardClass_picardClass X N
  exact (show picardToWeilDivisorClassGroup X _ = weilDivisorClassOfPicardClass X _ from rfl).trans
    (e1.trans (h.trans (e2.symm.trans rfl)))

open Stacks.Divisors KLOS.Lsim Opposite in
/-- The order along a codimension-one point of the generic value of a global section of `𝒪(D)`. -/
theorem ordAt_od {D : Div X} (hD : D.IsLocPrincipal) (s : Γ(OD D, ⊤))
    (hs : odSecVal D s ≠ 0) (y : CodimOne X) :
    haveI := OD_isInvertibleModule hD
    genVal (OD D) s ≠ 0 ∧
      KLOS.Lsim.ordAt (OD D) (genVal (OD D) s) y.1 = X.ord (odSecVal D s) y.1 + D y := by
  haveI := OD_isInvertibleModule hD
  obtain ⟨U, hyU, g, hg0, hg⟩ := hD y.1
  have hU : (U : Set X).Nonempty := ⟨y.1, hyU⟩
  haveI : Nonempty U := ⟨⟨y.1, hyU⟩⟩
  have hbasis : IsStalkBasis (OD D) y.1 ((OD D).presheaf.germ U y.1 hyU (odGen D hU hg)) :=
    isStalkBasis_germ_of_bijective_smul (L := OD D) (odGen D hU hg)
      (fun V hV => odTriv_bijective D hU hg hg0 hV) y.1 hyU
  obtain ⟨a, ha⟩ := (odTriv_bijective D hU hg hg0 (le_refl U)).2 (odRes D le_top s)
  have h2 := congrArg Subtype.val ha
  rw [odTriv_apply, odSMul_val, odRes_val_of_nonempty D le_rfl hU, odGerm_of_nonempty] at h2
  have hval : X.germToFunctionField U a * g = odSecVal D s :=
    h2.trans (odRes_val_of_nonempty D le_top hU s)
  have hη : genericPoint X ∈ U := Stacks.Divisors.genericPoint_mem_of_mem hyU
  have hsa : (OD D).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s =
      a • (odGen D hU hg : Γ(OD D, U)) := by
    have := ha
    rw [odTriv_apply, odRes_self] at this
    exact this.symm
  have hgen : genVal (OD D) s = algebraMap (X.presheaf.stalk y.1) X.functionField
      (X.presheaf.germ U y.1 hyU a) • toGenericStalk (OD D) y.1
        ((OD D).presheaf.germ U y.1 hyU (odGen D hU hg)) := by
    have e : (OD D).presheaf.germ ⊤ y.1 trivial s =
        X.presheaf.germ U y.1 hyU a • (OD D).presheaf.germ U y.1 hyU (odGen D hU hg) := by
      rw [← (OD D).presheaf.germ_res_apply (homOfLE le_top) y.1 hyU s, hsa]
      exact Scheme.Modules.germ_smul (OD D) hyU a (odGen D hU hg : Γ(OD D, U))
    rw [genVal, ← toGenericStalk_germ (L := OD D) (x := y.1) (W := ⊤) trivial trivial s, e,
      toGenericStalk_smul]
  have ha0 : X.germToFunctionField U a ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hval
    exact hs hval.symm
  have hcoord : IsCoordinateAt (OD D) y.1 (genVal (OD D) s) (algebraMap (X.presheaf.stalk y.1)
      X.functionField (X.presheaf.germ U y.1 hyU a)) := ⟨_, hbasis, hgen⟩
  refine ⟨?_, ?_⟩
  · rw [hgen]
    have hm := hbasis.toGenericStalk (isTrivializedNear_of_isInvertible (OD D) y.1)
    have hm0 := IsStalkBasis.ne_zero hm (KLOS.ODB.exists_ne_zero_stalk (OD D))
    refine KLOS.ODB.smul_ne_zero_of_ne_zero (OD D) ?_ hm0
    rw [Scheme.algebraMap_germ_eq_germToFunctionField X hyU]
    exact ha0
  have hord := ordAt_eq hcoord
  rw [hord, Scheme.algebraMap_germ_eq_germToFunctionField X hyU]
  have hm := Scheme.ord_mul (x := y.1) ha0 hg0
  rw [hval] at hm
  have := hg y hyU
  omega

end KLOS.P648.TDeg.Leaf

end
