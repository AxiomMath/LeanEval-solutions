module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Serre.Generic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Smooth
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Irreducible
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Step.Leaves
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Step.Geom
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Proved.GeomIrrNPVar
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Setup
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.DivisorGlue

set_option maxSynthPendingDepth 3

/-!
# General members of a base point free linear system on an `NPVar` are `NPVar`s

Assembly of `KLOS.Lefschetz.npvar_zeroScheme_generic` (`Picard/LefschetzProof/Geometry.lean`) from
Bertini irreducibility (geometric version), Bertini normality, and the closed-subscheme API.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical CategoryTheory.Limits
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Lefschetz.NPGen

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}

/-- `IsGeneral` (finrank-coordinates) implies `IsGenericSet`. -/
theorem isGenericSet_of_isGeneral {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {P : V → Prop} (h : Bertini.IsGeneral (k := k) P) : IsGenericSet (k := k) {s | P s} := by
  obtain ⟨F, hF, hP⟩ := h
  exact ⟨_, Module.finBasis k V, F, hF, fun v hv => hP v hv⟩

/-- In characteristic zero, a geometrically irreducible integral scheme over `k` has `k`
algebraically closed in its function field (Stacks 054Q). -/
theorem algClosed_of_geometricallyIrreducible {Y : Scheme.{u}} {K : Type u} [Field K] [CharZero K]
    (g : Y ⟶ Spec (.of K)) [IrreducibleSpace Y] [IsIntegral Y] [GeometricallyIrreducible g] :
    letI := functionFieldAlgebra g
    ∀ a : Y.functionField, IsAlgebraic K a → a ∈ Set.range (algebraMap K Y.functionField) := by
  letI := functionFieldAlgebra g
  intro a ha
  have hξ : IsGenericPoint (genericPoint Y) Set.univ := genericPoint_spec Y
  have tfae := geometricallyIrreducible_tfae_functionField K Y g (genericPoint Y) hξ
  letI : Algebra K (Y.residueField (genericPoint Y)) :=
    ((Scheme.ΓSpecIso (.of K)).inv ≫ g.appTop ≫ Y.Γevaluation (genericPoint Y)).hom.toAlgebra
  have hbot := (tfae.out 1 3).1 ‹_›
  let φ : Y.functionField →ₐ[K] Y.residueField (genericPoint Y) :=
    { (Y.residue (genericPoint Y)).hom with
      commutes' := fun c => by
        show (Y.residue (genericPoint Y)).hom
            ((Y.presheaf.germ ⊤ (genericPoint Y) trivial).hom
              (g.appTop.hom ((Scheme.ΓSpecIso (.of K)).inv.hom c))) = _
        rfl }
  have hinj : Function.Injective φ := (Y.residue (genericPoint Y)).hom.injective
  have hmem : φ a ∈ separableClosure K (Y.residueField (genericPoint Y)) := by
    rw [mem_separableClosure_iff]
    exact (minpoly.irreducible ((isAlgebraic_iff_isIntegral.mp
      ((isAlgebraic_algHom_iff φ hinj).mpr ha)))).separable
  rw [hbot] at hmem
  obtain ⟨c, hc⟩ := (IntermediateField.mem_bot).1 hmem
  refine ⟨c, hinj ?_⟩
  rw [φ.commutes]; exact hc

theorem isNormal_of_isIso {X W : Scheme.{u}} (g : W ⟶ X) [IsIso g] [IsNormal X] : IsNormal W := by
  refine ⟨fun x => ?_, fun x => ?_⟩
  · let e := (asIso (g.stalkMap x)).commRingCatIsoToRingEquiv
    exact e.symm.toMulEquiv.isDomain _
  · let e := (asIso (g.stalkMap x)).commRingCatIsoToRingEquiv
    haveI := IsNormal.stalk_isDomain (X := X) (g x)
    haveI := IsNormal.stalk_normal (X := X) (g x)
    exact (IsIntegrallyClosed.of_equiv e)

/-- A closed subscheme that is normal and geometrically irreducible is an `NPVar`. -/
theorem npvar_of_ideal (hX : NPVar X k f) (J : X.IdealSheafData)
    (hGI : GeometricallyIrreducible (J.subschemeι ≫ f)) (hN : IsNormal J.subscheme) :
    NPVar J.subscheme k (J.subschemeι ≫ f) := by
  haveI := hX.charZero
  haveI : IrreducibleSpace J.subscheme :=
    GeometricallyIrreducible.irreducibleSpace_of_subsingleton (J.subschemeι ≫ f)
  have hn : IsNormalScheme J.subscheme := isNormalScheme_of_isNormal _
  haveI : ∀ x : J.subscheme, IsDomain (J.subscheme.presheaf.stalk x) := fun x => (hn x).1
  haveI : IsReduced J.subscheme := isReduced_of_isReduced_stalk J.subscheme
  haveI : IsIntegral J.subscheme := isIntegral_of_irreducibleSpace_of_isReduced J.subscheme
  refine ⟨hX.charZero, inferInstance, hn, ?_, algClosed_of_geometricallyIrreducible _⟩
  obtain ⟨n, i, hi, hfi⟩ := hX.proj
  exact ⟨n, J.subschemeι ≫ i, inferInstance, by rw [hfi, Category.assoc]⟩

variable (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]

/-- **Assembly**: general members of an ample base point free system on an `NPVar` of dimension
`≥ 2` are `NPVar`s. -/
theorem npvar_zeroScheme_generic_aux [Infinite k] (hX : NPVar X k f)
    [IsIntegral X] [IsLocallyNoetherian X] [IsProper f] (hdim : 2 ≤ topologicalKrullDim X)
    (hL : Scheme.Modules.IsAmple X L) (V : Submodule k (Stacks.Bertini.globalSections k f L))
    (hV : IsBasepointFree f L V) :
    IsGenericSet (k := k) {s : V |
      NPVar (zeroLocus f L s.1) k
        ((Stacks.Divisors.zeroScheme X L (s.1 : Γ(L, ⊤))).subschemeι ≫ f)} := by
  haveI := hX.charZero
  haveI : Stacks.Ample.IsInvertibleModule X L := inferInstance
  haveI : FiniteDimensional k (Stacks.Bertini.globalSections k f L) :=
    KLOS.Serre.finiteDimensional_globalSections_invertible f L
  haveI : FiniteDimensional k V := inferInstance
  haveI : LocallyOfFiniteType f := locallyOfFiniteType_of_isProjectiveHom hX.proj
  haveI : QuasiCompact f := inferInstance
  have hVb : Bertini.IsBaseFree V := fun x => by
    obtain ⟨s, hs, hx⟩ := hV x
    exact ⟨s, hs, by
      show x ∉ (Stacks.Chow.zeroSchemeOfSection X L (s : Γ(L, ⊤))).support
      rw [Stacks.Chow.zeroSchemeOfSection_eq_zeroScheme X L (s : Γ(L, ⊤))]; exact hx⟩
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  have hNorm := Bertini.bertini_normal f V hVb ⊥ (by
    haveI : IsIso (⊥ : X.IdealSheafData).subschemeι := inferInstance
    exact isNormal_of_isIso (⊥ : X.IdealSheafData).subschemeι)
  have hGI : GeometricallyIrreducible f := Bertini.Tuple.Proved.isGeometricallyIrreducible_of_npvar hX
  let K := AlgebraicClosure k
  haveI : IsAlgClosure k K := inferInstance
  have hK : IrreducibleSpace (Bertini.baseChange f K) :=
    GeometricallyIrreducible.geometrically_irreducibleSpace _ _ _
      (IsPullback.of_hasPullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))))
  have hIrr := Bertini.Step.isGeneral_geometrically_irreducible_locus f V hVb.isMobile
    (Bertini.imageDimGE_of_ample f hL V hVb 2 hdim) K hK
  refine isGenericSet_of_isGeneral ((hNorm.and hIrr).mono fun s ⟨hn, hi⟩ => ?_)
  have hGIs : GeometricallyIrreducible
      ((Stacks.Chow.zeroSchemeOfSection X L (Bertini.sec s)).subschemeι ≫ f) :=
    Bertini.Step.GI_of_irreducible_baseChange (f := f) K _ hi
  rw [bot_sup_eq] at hn
  have e := Stacks.Chow.zeroSchemeOfSection_eq_zeroScheme X L (Bertini.sec s)
  show NPVar (Stacks.Divisors.zeroScheme X L (Bertini.sec s)).subscheme k
    ((Stacks.Divisors.zeroScheme X L (Bertini.sec s)).subschemeι ≫ f)
  rw [← e]
  exact npvar_of_ideal hX _ hGIs hn

end KLOS.Lefschetz.NPGen

end
