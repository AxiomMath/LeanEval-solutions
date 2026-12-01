module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.G3.HilbPoints
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.G3.HilbFibre
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.G3.HilbTwist
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.G3.HilbTw

set_option maxSynthPendingDepth 3

/-!
# K-points of `Hilb^{P,L}` (S3b)

Assembly: the fibre lemma and the iff with `χ(𝒪_Z ⊗ H^n)`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian

namespace KLOS.Descent.Lnt.G3

universe u

open AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

local notation "𝒯" => BigFppfOver.toScheme B S hS

section Points

variable {Ut UK : BigFppfOver B S hS} (g : Ut ⟶ UK)

section Fibre

variable {Uz : BigFppfOver B S hS}
/-- **S3b-fibre (to be staffed).**  For the Hilbert family of a closed subscheme `Z ⊆ Ũ` over the
identity point of `Spec K`, at any point `t` of `Spec K` with residue field `κ(t)` and any cartesian
square `Z_t = Z ×_K Spec κ(t)` (of schemes), the étale-site twisted Euler characteristic of the
family at `t` is the Zariski Euler characteristic over `κ(t)` of `i_t^* H^n` on `Z_t`.

Proof: identify `X_t = h_{Ũ ×_K κ(t)}` by `fibreIso`, `𝓕_t` with the associated module of `𝒪_{Z_t}`
pushed forward to `Ũ_t` (Stacks 07U8 for the affine closed immersion), `L_t` with the associated
module of `H_t`, apply `twistedEuler_eq_finsum_cohomologyOverField_twist`, then use that cohomology
along a closed immersion is unchanged by pushforward and `schemeTwist` agrees with `HI.tw`. -/
theorem twistedEuler_hilbertCohObject_eq
    (hg : IsFinitePresentation B S hS (schemeSpaceMap g).hom)
    {K : Type u} [Field K] (eK : (𝒯).obj UK ≅ Spec (.of K))
    (H : ((𝒯).obj Ut).Modules)
    [hH : SheafOfModules.IsInvertible ((𝒯).obj Ut).presheaf ((𝒯).obj Ut).ringCatSheaf.2 H]
    (P : ℤ → ℤ) (i : Uz ⟶ Ut) (z : HilbertFamily (schemeSpaceMap g) (idTest (UK := UK)))
    (hz : IsFamilyOfClosedSubscheme g i z) (hi : IsClosedImmersion ((𝒯).map i))
    (x : HilbertFamilyOver (schemeSpaceMap g) UK) (hx : x = ⟨𝟙 _, z⟩)
    (t : (hilbertCohObject (schemeSpaceMap g) hg x).testScheme)
    [Algebra K ((hilbertCohObject (schemeSpaceMap g) hg x).testScheme.residueField t)]
    (hψ : ((hilbertCohObject (schemeSpaceMap g) hg x).testScheme.fromSpecResidueField t) ≫
        eK.hom = Spec.map (CommRingCat.ofHom (algebraMap K
          ((hilbertCohObject (schemeSpaceMap g) hg x).testScheme.residueField t))))
    (Zt : Scheme.{u}) (gt : Zt ⟶ (𝒯).obj Uz)
    (ft : Zt ⟶ Spec (.of ((hilbertCohObject (schemeSpaceMap g) hg x).testScheme.residueField t)))
    (hsq : IsPullback gt ft ((𝒯).map (i ≫ g))
      ((hilbertCohObject (schemeSpaceMap g) hg x).testScheme.fromSpecResidueField t)) (n : ℤ) :
    @Space.CoherentObject.twistedEuler B S hS
        (structureSheafQuotSituation (schemeSpaceMap g) hg).toCoherentSituation (spaceModuleOf H)
        (isInvertible_spaceModuleOf H) (hilbertCohObject (schemeSpaceMap g) hg x) t n =
      ∑ᶠ j : ℕ, (-1 : ℤ) ^ j * (Module.finrank
        ((hilbertCohObject (schemeSpaceMap g) hg x).testScheme.residueField t)
        (cohomologyOverField _ ft ((Scheme.Modules.pullback gt).obj (closedTwist H i n)) j) : ℤ) := by
  subst hx
  obtain ⟨U, s, e, he, q, j, hj, hjq, hjs, ⟨hFiso⟩, ⟨hLiso⟩⟩ :=
    hilbFibre_data g hg H i z hz hi _ rfl t Zt gt ft hsq
  subst hjs
  haveI := hj
  haveI := isInvertible_spaceModuleOf H
  haveI hL'' : SheafOfModules.IsInvertible ((𝒯).obj U).presheaf ((𝒯).obj U).ringCatSheaf.2
      ((Scheme.Modules.pullback ((𝒯).map q)).obj H) := isInv_pullback _ H
  have hG₀ : SheafOfModules.IsQuasicoherent ((Scheme.Modules.pushforward j).obj
      (SheafOfModules.unit Zt.ringCatSheaf)) := by
    have : (Scheme.Modules.pushforward j).obj (SheafOfModules.unit Zt.ringCatSheaf) |>.IsQuasicoherent := by
      infer_instance
    exact this
  refine (@twistedEuler_eq_finsum_cohomologyOverField_twist B S hS _
    (hilbertCohObject (schemeSpaceMap g) hg ⟨𝟙 _, z⟩) t (spaceModuleOf H)
    (isInvertible_spaceModuleOf H) n U s e he _ hG₀ hFiso _ hL'' hLiso).trans ?_
  refine finsum_congr fun k => ?_
  congr 2
  have h1 := cohomology_schemeTwist_pushforward U j ((Scheme.Modules.pullback ((𝒯).map q)).obj H)
    ((𝒯).map s) n k
  refine h1.trans ?_
  have hiso : (Scheme.Modules.pullback j).obj (KLOS.HI.tw ((Scheme.Modules.pullback ((𝒯).map q)).obj H) n) ≅
      (Scheme.Modules.pullback gt).obj (closedTwist H i n) := by
    refine (Scheme.Modules.pullback j).mapIso
      (exists_iso_pullback_tw ((𝒯).map q) H n).some.symm ≪≫ ?_
    refine ((Scheme.Modules.pullbackComp j ((𝒯).map q)).app _) ≪≫ ?_
    refine eqToIso (by rw [hjq]) ≪≫ ?_
    exact ((Scheme.Modules.pullbackComp gt ((𝒯).map i)).app _).symm
  exact finrank_cohomologyOverField_eq_of_iso _ _ hiso k

/-- **S3b.**  `K`-points of `Hilb^{P,Φ H}`: for a closed subscheme `Z ⊆ Ũ` over `Spec K`, the
family `Z` lies in `hilbertPolynomialHilbert` iff `P n = χ(𝒪_Z ⊗ H^n)` for all `n`. -/
theorem family_mem_hilbertPolynomialHilbert_iff_chi
    (hg : IsFinitePresentation B S hS (schemeSpaceMap g).hom)
    {K : Type u} [Field K] (eK : (𝒯).obj UK ≅ Spec (.of K))
    (H : ((𝒯).obj Ut).Modules)
    [hH : SheafOfModules.IsInvertible ((𝒯).obj Ut).presheaf ((𝒯).obj Ut).ringCatSheaf.2 H]
    (P : ℤ → ℤ) (i : Uz ⟶ Ut)
    (hi : IsClosedImmersion ((𝒯).map i)) [IsProper ((𝒯).map (i ≫ g))]
    (z : HilbertFamily (schemeSpaceMap g) (idTest (UK := UK)))
    (hz : IsFamilyOfClosedSubscheme g i z)
    (hvan : ∀ (n : ℤ) (j : ℕ), 3 ≤ j →
      Module.finrank K (cohomologyOverField K ((𝒯).map (i ≫ g) ≫ eK.hom) (closedTwist H i n) j) = 0) :
    (⟨𝟙 _, z⟩ : HilbertFamilyOver (schemeSpaceMap g) UK) ∈
        (@hilbertPolynomialHilbert B S hS _ _ (schemeSpaceMap g) hg (spaceModuleOf H)
          (isInvertible_spaceModuleOf H) P).obj (Opposite.op UK) ↔
      ∀ n : ℤ, P n = KLOS.HI.chi ((𝒯).map (i ≫ g) ≫ eK.hom) (closedTwist H i n) := by
  have hqc : ∀ n : ℤ, (closedTwist H i n).IsQuasicoherent := fun n => by
    haveI := KLOS.HI.isInvertible_tw H n
    haveI := isInv_pullback ((𝒯).map i) (KLOS.HI.tw H n)
    exact Stacks.SheafOfModules.Scheme.isQuasicoherent_of_isInvertible _ _
  have hkey : ∀ (t : (hilbertCohObject (schemeSpaceMap g) hg ⟨𝟙 _, z⟩).testScheme) (n : ℤ),
      @Space.CoherentObject.twistedEuler B S hS
        (structureSheafQuotSituation (schemeSpaceMap g) hg).toCoherentSituation (spaceModuleOf H)
        (isInvertible_spaceModuleOf H) (hilbertCohObject (schemeSpaceMap g) hg ⟨𝟙 _, z⟩) t n =
      KLOS.HI.chi ((𝒯).map (i ≫ g) ≫ eK.hom) (closedTwist H i n) := by
    intro t n
    set ψ := (hilbertCohObject (schemeSpaceMap g) hg ⟨𝟙 _, z⟩).testScheme.fromSpecResidueField t
      with hψdef
    obtain ⟨φ, hφ⟩ := exists_ringHom_of_spec_hom (ψ ≫ eK.hom)
    letI : Algebra K ((hilbertCohObject (schemeSpaceMap g) hg ⟨𝟙 _, z⟩).testScheme.residueField t)
      := φ.toAlgebra
    have hsq : IsPullback (pullback.fst ((𝒯).map (i ≫ g)) ψ) (pullback.snd ((𝒯).map (i ≫ g)) ψ)
        ((𝒯).map (i ≫ g)) ψ := IsPullback.of_hasPullback _ _
    rw [twistedEuler_hilbertCohObject_eq g hg eK H P i z hz hi _ rfl t hφ _ _ _ hsq n]
    have hsq' := isPullback_comp_iso eK.hom hsq
    have hsq'' : IsPullback (pullback.fst ((𝒯).map (i ≫ g)) ψ) (pullback.snd ((𝒯).map (i ≫ g)) ψ)
        ((𝒯).map (i ≫ g) ≫ eK.hom) (Spec.map (CommRingCat.ofHom φ)) := by
      convert hsq' using 2; exact hφ.symm
    haveI := hqc n
    exact chi_baseChange _ _ _ hsq'' _ (hvan n)
  rw [@mem_hilbertPolynomialHilbert_iff_twistedEuler B S hS _ _ (schemeSpaceMap g) hg
    (spaceModuleOf H) (isInvertible_spaceModuleOf H) P UK]
  constructor
  · intro h n
    have : Nonempty ((hilbertCohObject (schemeSpaceMap g) hg ⟨𝟙 _, z⟩).testScheme) :=
      ⟨eK.inv.base (Classical.arbitrary (Spec (.of K)))⟩
    obtain ⟨t0⟩ := this
    exact (h t0 n).trans (hkey t0 n)
  · intro h t n
    rw [hkey t n]
    exact h n


end Fibre

end Points

end KLOS.Descent.Lnt.G3

end
