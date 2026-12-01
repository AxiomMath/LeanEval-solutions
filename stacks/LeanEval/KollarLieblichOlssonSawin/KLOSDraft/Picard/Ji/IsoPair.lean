module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelB2A1
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.CIComp
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.GraphKernel

set_option maxSynthPendingDepth 3

/-!
# Transport of `LefschetzGoodAux` along isomorphisms of the pair
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical KLOS.Lsim.CiR KLOS.Ji KLOS.Ji.A1
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Ji.IsoPair

section Basic

variable {C Y : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C] [IsIntegral Y]
  [IsLocallyNoetherian Y] (e : C ⟶ Y) [IsIso e]

theorem coheight_iso (x : C) : coheight (e x) = coheight x := by
  exact (coheight_eq_of_isOpenImmersion e : coheight (e x) = _)

include e in
theorem isNormalScheme_of_iso (h : IsNormalScheme Y) : IsNormalScheme C := fun x => by
  obtain ⟨h1, h2⟩ := h (e x)
  let r := (asIso (e.stalkMap x)).commRingCatIsoToRingEquiv
  haveI := h1
  haveI := h2
  exact ⟨r.symm.toMulEquiv.isDomain _, IsIntegrallyClosed.of_equiv r⟩

/-- Principal divisors descend along an isomorphism. -/
theorem isPrincipal_of_pullDiv (E : Div Y) (h : IsPrincipal C (pullDiv e E)) : IsPrincipal Y E := by
  obtain ⟨f, hf0, hf⟩ := h
  obtain ⟨g, hg0, hg⟩ := exists_ord_of_stalkMap_iso e (coheight_iso e) hf0
  refine ⟨g, hg0, fun y => ?_⟩
  obtain ⟨w, hw⟩ := (Scheme.Hom.surjective e) y.1
  have hc : coheight w = 1 := by rw [← coheight_iso e w, hw]; exact y.2
  have h1 := hf ⟨w, hc⟩
  rw [← hw, hg w, h1]
  exact congrArg E (Subtype.ext hw)

/-- Cartier-ness descends along an isomorphism. -/
theorem isCartierAt_of_pullDiv (D : Div Y) (x : C) (h : IsCartierAt (pullDiv e D) x) :
    IsCartierAt D (e x) := by
  obtain ⟨f, hf0, hf⟩ := h
  obtain ⟨g, hg0, hg⟩ := exists_ord_of_stalkMap_iso e (coheight_iso e) hf0
  refine ⟨g, hg0, fun y hy => ?_⟩
  obtain ⟨w, hw⟩ := (Scheme.Hom.surjective e) y.1
  have hc : coheight w = 1 := by rw [← coheight_iso e w, hw]; exact y.2
  have hy' : x ∈ closure {w} := (mem_closure_iff e w x).2 (by rw [hw]; exact hy)
  have h1 := hf ⟨w, hc⟩ hy'
  rw [← hw, hg w, h1]
  exact congrArg D (Subtype.ext hw)

end Basic

section A

variable {X' X Z' : Scheme.{u}} [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X']
  [IsIntegral X] [IsLocallyNoetherian X] [IsIntegral Z'] [IsLocallyNoetherian Z']
  (ε : X' ⟶ X) [IsIso ε] (ι' : Z' ⟶ X') [IsClosedImmersion ι'] [IsClosedImmersion (ι' ≫ ε)]

theorem goodAux_comp_iso (h : LefschetzGoodAux ι') : LefschetzGoodAux (ι' ≫ ε) := by
  refine ⟨h.1, fun D hfin hξ => ?_⟩
  haveI : IsNormal Z' := isNormal_of_isNormalScheme h.1
  set D' : Div X' := pullDiv ε D with hD'
  have hfin' : D'.IsFin := by
    have hinj : Function.Injective (fun t : CodimOne X' =>
        (⟨ε t.1, by rw [coheight_iso ε]; exact t.2⟩ : CodimOne X)) := fun a b hab =>
      Subtype.ext ((Scheme.Hom.injective ε) (congrArg Subtype.val hab))
    exact (hfin.preimage hinj.injOn).subset fun t ht => ht
  have hξ' : ι' (genericPoint Z') ∉ D'.supp := by
    intro hmem
    obtain ⟨y, hy, hyc⟩ := (KLOS.Lsim.CiR.mem_supp_iff D' _).1 hmem
    apply hξ
    refine (KLOS.Lsim.CiR.mem_supp_iff D _).2 ⟨⟨ε y.1, by rw [coheight_iso ε]; exact y.2⟩, hy, ?_⟩
    exact (mem_closure_iff ε y.1 _).1 hyc
  obtain ⟨hC, hP⟩ := h.2 D' hfin' hξ'
  refine ⟨fun w => isCartierAt_of_pullDiv ε D _ (hC w), fun hp => ?_⟩
  have heq : restrictDiv (ι' ≫ ε) D = restrictDiv ι' D' := funext fun w =>
    restrictDiv_comp_open ε ι' D w (exists_locEq ι' D' hξ' w.1 (hC w))
  obtain ⟨m, hm, hpm⟩ := hP (heq ▸ hp)
  exact ⟨m, hm, isPrincipal_of_pullDiv ε (m • D) hpm⟩

end A

section B

variable {X Z' Z : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
  [IsIntegral Z'] [IsLocallyNoetherian Z'] [IsNormal Z'] [IsIntegral Z] [IsLocallyNoetherian Z]
  [IsNormal Z] (ζ : Z ⟶ Z') [IsIso ζ] (κ : Z' ⟶ X) [IsClosedImmersion κ]
  [IsClosedImmersion (ζ ≫ κ)]

theorem restrictDiv_iso_comp (D : Div X) (hξ : (ζ ≫ κ) (genericPoint Z) ∉ D.supp)
    (w : CodimOne Z) (hC : IsCartierAt D (κ (ζ w.1))) :
    restrictDiv (ζ ≫ κ) D w =
      restrictDiv κ D ⟨ζ w.1, by rw [coheight_iso ζ]; exact w.2⟩ := by
  obtain ⟨g, hg⟩ := exists_locEq (ζ ≫ κ) D hξ w.1 hC
  rw [restrictDiv_eq (ζ ≫ κ) D w hg]
  set g₁ : X.presheaf.stalk (κ (genericPoint Z')) :=
    X.presheaf.stalkSpecializes (ξ_specializes κ (ζ (genericPoint Z))) g with hg₁
  have hl1 : IsLocEq κ D (ζ w.1) g₁ := by
    refine ⟨hg.1.map _, fun y' hy' => ?_⟩
    exact (congrArg (fun f => X.ord f y'.1)
      (stf_specializes (ξ_specializes κ (ζ (genericPoint Z))) g)).trans (hg.2 y' hy')
  rw [restrictDiv_eq κ D ⟨ζ w.1, by rw [coheight_iso ζ]; exact w.2⟩ hl1]
  unfold vz
  rw [Scheme.Hom.stalkMap_comp]
  have e1 := img_spec κ (ζ (genericPoint Z)) g
  rw [hg₁, e1]
  have e2 := ord_stalkMap ζ (genericPoint Z) w.1 ((κ.stalkMap (ζ (genericPoint Z))).hom g)
  show _ = Scheme.ord (stalkToFunctionField (ζ (genericPoint Z))
    ((κ.stalkMap (ζ (genericPoint Z))).hom g)) (ζ w.1)
  rw [e2]
  have e3 : ∀ y : Z.presheaf.stalk (genericPoint Z),
      stalkToFunctionField (genericPoint Z) y = y := fun y => by
    unfold stalkToFunctionField
    simp
  rw [e3]
  rfl

theorem goodAux_iso_left (ι : Z ⟶ X) [IsClosedImmersion ι] (hι : ι = ζ ≫ κ)
    (h : LefschetzGoodAux κ) : LefschetzGoodAux ι := by
  subst hι
  refine ⟨isNormalScheme_of_iso ζ h.1, fun D hfin hξ => ?_⟩
  have hg : ζ (genericPoint Z) = genericPoint Z' := genericPoint_eq_of_isOpenImmersion ζ
  have hξ' : κ (genericPoint Z') ∉ D.supp := by rw [← hg]; exact hξ
  obtain ⟨hC, hP⟩ := h.2 D hfin hξ'
  have hC2 : ∀ w : CodimOne Z, IsCartierAt D (κ (ζ w.1)) := fun w =>
    hC ⟨ζ w.1, by rw [coheight_iso ζ]; exact w.2⟩
  refine ⟨fun w => hC2 w, fun hp => ?_⟩
  apply hP
  apply isPrincipal_of_pullDiv ζ
  have : pullDiv ζ (restrictDiv κ D) = restrictDiv (ζ ≫ κ) D :=
    funext fun w => (restrictDiv_iso_comp ζ κ D hξ w (hC2 w)).symm
  rw [this]
  exact hp

end B

/-- **Transport of Lefschetz-goodness along an isomorphism of pairs.** -/
theorem lefschetzGood_of_iso_pair {X' X Z' Z : Scheme.{u}} [IsIntegral X'] [IsLocallyNoetherian X']
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] (emb' : Z' ⟶ X') (emb : Z ⟶ X)
    [IsClosedImmersion emb'] [IsClosedImmersion emb] (e : X' ≅ X) (eZ : Z' ≅ Z)
    (h : eZ.hom ≫ emb = emb' ≫ e.hom) (hg : LefschetzGood emb') : LefschetzGood emb := by
  obtain ⟨hZ'i, hZ'n, hgood⟩ := hg
  haveI : IsNormal X' := isNormal_of_isNormalScheme (isNormalScheme_of_iso e.hom
    (isNormalScheme_of_isNormal X))
  haveI : Nonempty Z := ⟨eZ.hom (Classical.arbitrary Z')⟩
  haveI hZi : IsIntegral Z := isIntegral_of_isOpenImmersion eZ.inv
  haveI hZn : IsLocallyNoetherian Z := isLocallyNoetherian_of_isOpenImmersion eZ.inv
  refine ⟨hZi, hZn, ?_⟩
  have hA : LefschetzGoodAux (emb' ≫ e.hom) := goodAux_comp_iso e.hom emb' hgood
  haveI : IsNormal Z' := isNormal_of_isNormalScheme hgood.1
  haveI : IsNormal Z := isNormal_of_isNormalScheme (isNormalScheme_of_iso eZ.inv hgood.1)
  exact goodAux_iso_left eZ.inv (emb' ≫ e.hom) emb
    (by rw [← h, Iso.inv_hom_id_assoc]) hA

end KLOS.Ji.IsoPair
end
