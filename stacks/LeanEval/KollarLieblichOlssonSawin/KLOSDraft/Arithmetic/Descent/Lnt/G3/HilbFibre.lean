module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.G3.HilbPoints
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.G3.HilbFibreGeom

set_option maxSynthPendingDepth 3

/-!
# The fibre of the Hilbert family of a closed subscheme (S3c1)

For the family `Z ⊆ Ũ` over the identity point of `Spec K` and a point `t` of `Spec K`, the fibre
`X_t` of `Coh_{X/B}` is the algebraic space of `P = Ũ ×_K Spec κ(t)`, the fibre module is the
associated module of `j_* 𝒪_{Z_t}` for the closed immersion `j : Z_t ⟶ P`, and `L_t` is the
associated module of `H_P`.  This is the input of `twistedEuler_eq_finsum_cohomologyOverField_twist`.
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

/-- **Fibre data (S3c1).**  Everything `twistedEuler_eq_finsum_cohomologyOverField_twist` needs for
the Hilbert family of a closed subscheme at a point `t`, with `U = P = Ũ ×_K Spec κ(t)`,
`G₀ = j_* 𝒪_{Z_t}`, `L'' = q^* H`. -/
theorem hilbFibre_data {Uz : BigFppfOver B S hS}
    (hg : IsFinitePresentation B S hS (schemeSpaceMap g).hom)
    (H : ((𝒯).obj Ut).Modules)
    [hH : SheafOfModules.IsInvertible ((𝒯).obj Ut).presheaf ((𝒯).obj Ut).ringCatSheaf.2 H]
    (i : Uz ⟶ Ut) (z : HilbertFamily (schemeSpaceMap g) (idTest (UK := UK)))
    (hz : IsFamilyOfClosedSubscheme g i z) (hi : IsClosedImmersion ((𝒯).map i))
    (x : HilbertFamilyOver (schemeSpaceMap g) UK) (hx : x = ⟨𝟙 _, z⟩)
    (t : (hilbertCohObject (schemeSpaceMap g) hg x).testScheme)
    (Zt : Scheme.{u}) (gt : Zt ⟶ (𝒯).obj Uz)
    (ft : Zt ⟶ Spec (.of ((hilbertCohObject (schemeSpaceMap g) hg x).testScheme.residueField t)))
    (hsq : IsPullback gt ft ((𝒯).map (i ≫ g))
      ((hilbertCohObject (schemeSpaceMap g) hg x).testScheme.fromSpecResidueField t)) :
    ∃ (U : BigFppfOver B S hS)
      (s : U ⟶ (hilbertCohObject (schemeSpaceMap g) hg x).pointScheme t)
      (e : schemeSpace U ≅ (hilbertCohObject (schemeSpaceMap g) hg x).fibreSpace t)
      (_ : e.inv.hom ≫ (schemeSpaceMap s).hom =
        ((structureSheafQuotSituation (schemeSpaceMap g) hg).projection
          ((hilbertCohObject (schemeSpaceMap g) hg x).pointTest t)).hom)
      (q : U ⟶ Ut) (j : Zt ⟶ (𝒯).obj U) (_ : IsClosedImmersion j)
      (_ : j ≫ (𝒯).map q = gt ≫ (𝒯).map i) (_ : j ≫ (𝒯).map s = ft),
      Nonempty ((modulePullback B S hS e.hom).obj
          ((hilbertCohObject (schemeSpaceMap g) hg x).fibreModule t) ≅
        (assocModule U).obj ((Scheme.Modules.pushforward j).obj
          (SheafOfModules.unit Zt.ringCatSheaf))) ∧
      Nonempty ((assocModule U).obj ((Scheme.Modules.pullback ((𝒯).map q)).obj H) ≅
        (modulePullback B S hS e.hom).obj
          (fibreInvertible (hilbertCohObject (schemeSpaceMap g) hg x) t (spaceModuleOf H))) := by
  subst hx
  obtain ⟨j, hj, hjq, hjs, hL⟩ := exists_closedImmersion_fibre g hg z t i hi Zt gt ft hsq
  refine ⟨fibreP g hg z t, pullback.snd _ _, fibreE g hg z t, ?_, fibreP_q g hg z t, j, hj, hjq, hjs,
    fibreModule_iso g hg z t i hi hz j gt hL, fibreInvertible_iso g hg z t H⟩
  exact fibreIso_inv_projection (hilbA g hg z) t (fibreP_isPullback g hg z t) (Iso.refl _)
    (Iso.refl _) (fibreP_hf g hg) (fibreP_hh g hg z t)


end Points

end KLOS.Descent.Lnt.G3

end
