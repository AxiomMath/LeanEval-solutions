module

public import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.NormalWeilDivisorInvertible
public import StacksFrontier.AlgebraicGeometry.Divisors.HartogsExtension.Basic
public import StacksFrontier.AlgebraicGeometry.Modules.InvertibleTrivialInCodimensionOne
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.CokernelSupportDegree
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeCanonicalSection
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeUnits
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemePullback.Basic
public import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.ModuleFacts
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassOfSection
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.WeilSection.TensorPowerClass

set_option maxSynthPendingDepth 3

/-!
# A section of an invertible module with prescribed zero scheme away from codimension two

Let `X` be integral, locally Noetherian and normal, `D` an effective Weil divisor and `N` an
invertible module with Weil divisor class `[D]`. On the open `U` where the ideal sheaves of the
positive parts of `D` and `-D` are principal (complement of codimension `≥ 2`), `N|_U ≅ 𝒪_U(D)`
because invertible modules on `U` are classified by their Weil class; the canonical section of
`𝒪_U(D)` extends to `X` by Hartogs (Stacks 0E9I).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order TopologicalSpace

universe u

namespace KLOS

attribute [local instance] isInvertible_sheafObj_of_presheaf

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]

/-- **Hartogs for invertible modules.** On a normal scheme, pulling back global sections of an
invertible module to an open with complement of codimension at least two is bijective. -/
theorem bijective_pullbackGlobalSections_of_codim_two (N : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 N] (U : X.Opens)
    (hU : ∀ x : X, x ∉ U → (2 : ℕ∞) ≤ codimension (IrreducibleCloseds.closureSingleton x)) :
    Function.Bijective (pullbackGlobalSections U.ι N) := by
  haveI : N.IsCoherent := isCoherent_of_isInvertible' N
  have hd : ∀ x : X, x ∉ (U : Set X) →
      let M := TopCat.Presheaf.stalk (C := Ab.{u}) N.val.presheaf x
      letI : Module (X.presheaf.stalk x) M :=
        PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
          N.val x
      (2 : ℕ∞) ≤ Module.depth (X.presheaf.stalk x)
        (IsLocalRing.maximalIdeal (X.presheaf.stalk x)) M := by
    intro x hx
    refine two_le_depth_stalk_of_isInvertible N x ?_
    have h2 := hU x hx
    rw [← coheight_eq_codimension_closureSingleton] at h2
    rw [ringKrullDim_stalk_eq_coheight]
    exact_mod_cast h2
  haveI hφ := isIso_unit_restrict_pushforward_of_depth_ge_two X N U hd
  haveI : IsIso (Scheme.Modules.Hom.app
      ((Scheme.Modules.pullbackPushforwardAdjunction U.ι).unit.app N) ⊤) :=
    ⟨(inv ((Scheme.Modules.pullbackPushforwardAdjunction U.ι).unit.app N)).app _, by
    rw [← Scheme.Modules.Hom.comp_app, IsIso.hom_inv_id]; rfl, by
    rw [← Scheme.Modules.Hom.comp_app, IsIso.inv_hom_id]; rfl⟩
  have h1 := ConcreteCategory.bijective_of_isIso (Scheme.Modules.Hom.app
      ((Scheme.Modules.pullbackPushforwardAdjunction U.ι).unit.app N) ⊤)
  have h2 := ConcreteCategory.bijective_of_isIso
    (((Scheme.Modules.pullback U.ι).obj N).presheaf.map
      (eqToHom (show U.ι ⁻¹ᵁ (⊤ : X.Opens) = ⊤ by simp)).op)
  exact h2.comp h1

/-- **A section with divisor `D` away from codimension two.** If `D` is a Weil divisor with
`(-D)⁺ = 0` (i.e. `D` effective) and `N` has class `[D]`, then `N` has a global section whose
zero scheme agrees with `𝒪_X(-D)` on the locus where the latter is invertible. -/
theorem exists_section_comap_zeroScheme_eq (N : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 N] (D : WeilDivisor X)
    (hD : ∀ Z, 0 ≤ D.val Z)
    (hN : weilDivisorClassOfInvertibleSheaf X N = (D : weilDivisorClassGroup X)) :
    ∃ σ : Γ(N, ⊤), (Stacks.Chow.zeroSchemeOfSection X N σ).comap
        (weilDivisorInvertibleOpen D ⊓ weilDivisorInvertibleOpen (-D)).ι =
      (positiveWeilIdeal D).comap (weilDivisorInvertibleOpen D ⊓ weilDivisorInvertibleOpen (-D)).ι := by
  set U : X.Opens := weilDivisorInvertibleOpen D ⊓ weilDivisorInvertibleOpen (-D) with hUdef
  have hU : ∀ x : X, x ∉ U →
      (2 : ℕ∞) ≤ codimension (IrreducibleCloseds.closureSingleton x) :=
    two_le_codimension_compl_inf _ _ (two_le_codimension_compl_weilDivisorInvertibleOpen D)
      (two_le_codimension_compl_weilDivisorInvertibleOpen (-D))
  haveI : IsIntegral U.toScheme := isIntegral_of_two_le_codimension_compl U hU
  haveI : IsLocallyNoetherian U.toScheme := isLocallyNoetherian_of_isOpenImmersion U.ι
  haveI : IsDominant U.ι := isDominant_opensι (U := U)
  haveI : IsNormal U.toScheme := isNormal_of_isOpenImmersion U.ι
  haveI hP : Stacks.Divisors.IsEffectiveCartierDivisor ((positiveWeilIdeal D).comap U.ι) :=
    isEffectiveCartierDivisor_comap_positiveWeilIdeal D U inf_le_left
  set O : U.toScheme.Modules :=
    Stacks.Divisors.modulesInvertibleSheaf ((positiveWeilIdeal D).comap U.ι) with hOdef
  haveI hO : SheafOfModules.IsInvertible U.toScheme.sheaf.obj
      U.toScheme.ringCatSheaf.property O :=
    Stacks.Divisors.isTensorInvertible_invertibleSheaf _
  set NU : U.toScheme.Modules := (Scheme.Modules.pullback U.ι).obj N with hNUdef
  haveI hNU : SheafOfModules.IsInvertible U.toScheme.sheaf.obj
      U.toScheme.ringCatSheaf.property NU :=
    Stacks.Chow.GenuineChern.isInvertible_pullback U.ι N
  haveI hNr : SheafOfModules.IsInvertible U.toScheme.sheaf.obj
      U.toScheme.ringCatSheaf.property (N.restrict U.ι) := inferInstance
  -- the two classes agree in `Cl(X)`
  have hclO : weilClassOfCodimTwoInvertible U hU O hO = (D : weilDivisorClassGroup X) := by
    change (weilDivisorClassRestrictEquiv U hU).symm
      (weilDivisorClassOfInvertibleSheaf U.toScheme O) = _
    rw [weilDivisorClassOfInvertibleSheaf_comap_positiveWeilIdeal U hU D inf_le_left,
      ← weilDivisorClassRestrictEquiv_mk, AddEquiv.symm_apply_apply]
    congr 1
    refine Subtype.ext (funext fun Z => ?_)
    rw [positiveWeilDivisor_apply, Int.toNat_of_nonneg (hD Z)]
  have hclN : weilClassOfCodimTwoInvertible U hU NU hNU = (D : weilDivisorClassGroup X) := by
    rw [← weilClassOfCodimTwoInvertible_congr U hU hNr hNU
      ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app N)]
    change (weilDivisorClassRestrictEquiv U hU).symm
      (weilDivisorClassOfInvertibleSheaf U.toScheme (N.restrict U.ι)) = _
    rw [← weilDivisorClassOfInvertibleSheaf_restrict U hU N, AddEquiv.symm_apply_apply, hN]
  obtain ⟨e⟩ := (weilClassOfCodimTwoInvertible_eq_iff U hU O NU hO hNU).mp (hclO.trans hclN.symm)
  obtain ⟨σ, hσ⟩ := (bijective_pullbackGlobalSections_of_codim_two N U hU).2
    (Scheme.Modules.Hom.app e.hom ⊤
      (Stacks.Divisors.canonicalSection ((positiveWeilIdeal D).comap U.ι)))
  refine ⟨σ, ?_⟩
  rw [Stacks.Chow.zeroSchemeOfSection_eq_zeroScheme, ← Stacks.Divisors.zeroScheme_pullback, hσ]
  exact (Stacks.Divisors.zeroScheme_congr_iso e _).trans
    (Stacks.Divisors.zeroScheme_canonicalSection' _)

/-- Two ideal sheaves with the same inverse image on an open have the same stalks there. -/
theorem stalk_eq_of_comap_eq {I J : X.IdealSheafData} {U : X.Opens} (h : I.comap U.ι = J.comap U.ι)
    {x : X} (hx : x ∈ U) : IdealSheafData.stalk I x = IdealSheafData.stalk J x := by
  have h1 := IdealSheafData.stalk_comap_opensι I U ⟨x, hx⟩
  have h2 := IdealSheafData.stalk_comap_opensι J U ⟨x, hx⟩
  rw [h] at h1
  rw [h1] at h2
  have hbij : Function.Bijective (U.ι.stalkMap ⟨x, hx⟩).hom :=
    haveI : IsIso (U.ι.stalkMap ⟨x, hx⟩) := IsOpenImmersion.instIsIsoCommRingCatStalkMap U.ι _
    ConcreteCategory.bijective_of_isIso (U.ι.stalkMap ⟨x, hx⟩)
  have h3 := congrArg (Ideal.comap (U.ι.stalkMap ⟨x, hx⟩).hom) h2
  rw [Ideal.comap_map_of_bijective _ hbij, Ideal.comap_map_of_bijective _ hbij] at h3
  exact h3

end KLOS

end
