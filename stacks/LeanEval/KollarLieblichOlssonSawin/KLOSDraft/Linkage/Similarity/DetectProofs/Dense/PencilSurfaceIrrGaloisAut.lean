module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceIrrBridge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.CIRestrict
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.FibreKey
public import StacksFrontier.AlgebraicGeometry.Chow.ProjectiveBundleFormula.FreeTower.ChartSection
public import StacksFrontier.AlgebraicGeometry.Descent.EffectiveEpi.QuasicoherentSectionsEqualizer.GlobalSections

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Leaf C(C2): the Galois action on `Z_{K'}` over `Z`

For `γ ∈ Aut(K'/k)`, `bcAut γ = id × Spec γ : Z_{K'} → Z_{K'}`.  It satisfies `bcAut γ ≫ bcP = bcP`
and `(bcAut γ)⁻¹ M_u = M_{γ u}`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits

universe u

namespace KLOS.Lsim.Dense

section Aut

variable {Z : Scheme.{u}} {k : Type u} [Field k] (gS : Z ⟶ Spec (.of k)) (K' : Type u) [Field K']
  [Algebra k K'] (L : Z.Modules)

/-- `id × Spec γ`. -/
def bcAut (γ : K' ≃ₐ[k] K') : bcW gS K' ⟶ bcW gS K' :=
  pullback.lift (bcP gS K') (bcQ gS K' ≫ Spec.map (CommRingCat.ofHom (γ : K' →+* K')))
    (by
      rw [Category.assoc, ← Spec.map_comp]
      have : (CommRingCat.ofHom (algebraMap k K') ≫ CommRingCat.ofHom (γ : K' →+* K')) =
          CommRingCat.ofHom (algebraMap k K') := by
        ext c; exact γ.commutes c
      rw [this]
      exact pullback.condition)

variable (γ : K' ≃ₐ[k] K')

theorem bcAut_bcP : bcAut gS K' γ ≫ bcP gS K' = bcP gS K' := pullback.lift_fst _ _ _

theorem bcAut_bcQ : bcAut gS K' γ ≫ bcQ gS K' = bcQ gS K' ≫ Spec.map (CommRingCat.ofHom (γ : K' →+* K')) :=
  pullback.lift_snd _ _ _

theorem bcAut_algebraMapΓ (t : K') :
    (bcAut gS K' γ).appTop (algebraMapΓ (bcQ gS K') t) = algebraMapΓ (bcQ gS K') (γ t) := by
  rw [← algebraMapΓ_comp', bcAut_bcQ]
  have h2 := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (γ : K' →+* K'))
  have h3 := congrArg (fun φ => φ.hom t) h2
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h3
  simp only [algebraMapΓ, RingHom.comp_apply, Scheme.Hom.comp_appTop, CommRingCat.hom_comp]
  rw [← h3]
  rfl


/-- The comparison `(bcAut γ)^* (bcP^* L) ≅ bcP^* L`. -/
def bcAutIso : (Scheme.Modules.pullback (bcAut gS K' γ)).obj (bcMod gS K' L) ≅ bcMod gS K' L :=
  (Scheme.Modules.pullbackComp (bcAut gS K' γ) (bcP gS K')).app L ≪≫
    (Scheme.Modules.pullbackCongr (bcAut_bcP gS K' γ)).app L

theorem bcAutIso_resSec (s : Γ(L, ⊤)) :
    (bcAutIso gS K' L γ).hom.app ⊤ (resSec (bcAut gS K' γ) (bcMod gS K' L) (bcSec gS K' L s)) =
      bcSec gS K' L s := by
  unfold bcSec
  simp only [KLOS.Lsim.resSec_eq_pbGS]
  have h1 := AlgebraicGeometry.SectionsEqualizer.pullbackGlobalSections_comp (bcAut gS K' γ)
    (bcP gS K') L s
  have h2 := Stacks.Chow.FreeTower.pullbackGlobalSections_congr (bcAut_bcP gS K' γ) L s
  show Scheme.Modules.Hom.app ((Scheme.Modules.pullbackCongr (bcAut_bcP gS K' γ)).hom.app L) ⊤
    (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackComp (bcAut gS K' γ) (bcP gS K')).hom.app L) ⊤
      (pullbackGlobalSections (bcAut gS K' γ) ((Scheme.Modules.pullback (bcP gS K')).obj L)
        (pullbackGlobalSections (bcP gS K') L s))) = _
  rw [h1]
  exact h2


theorem zeroSetOf_bcAut (t : Γ(bcMod gS K' L, ⊤)) :
    zeroSetOf (bcMod gS K' L) ((bcAutIso gS K' L γ).hom.app ⊤
        (resSec (bcAut gS K' γ) (bcMod gS K' L) t)) = bcAut gS K' γ ⁻¹' zeroSetOf (bcMod gS K' L) t := by
  have h1 := KLOS.Ji.CIA.zeroSetOf_congr_iso' (bcAutIso gS K' L γ)
    (resSec (bcAut gS K' γ) (bcMod gS K' L) t)
  have h2 : zeroSetOf ((Scheme.Modules.pullback (bcAut gS K' γ)).obj (bcMod gS K' L))
      (resSec (bcAut gS K' γ) (bcMod gS K' L) t) =
      bcAut gS K' γ ⁻¹' zeroSetOf (bcMod gS K' L) t := by
    unfold zeroSetOf
    rw [← KLOS.Serre.preimage_nv_resSec]
    rfl
  rw [h1, h2]

theorem bcAut_preimage_bcMember_some (σ τ : Γ(L, ⊤)) (t : K') :
    bcAut gS K' γ ⁻¹' bcMember gS K' L σ τ (some t) = bcMember gS K' L σ τ (some (γ t)) := by
  unfold bcMember
  rw [← zeroSetOf_bcAut]
  congr 1
  rw [resSec_add, KLOS.Lsim.resSec_smul, map_add, Scheme.Modules.Hom.app_smul, bcAut_algebraMapΓ,
    bcAutIso_resSec, bcAutIso_resSec]

theorem bcAut_preimage_bcMember_none (σ τ : Γ(L, ⊤)) :
    bcAut gS K' γ ⁻¹' bcMember gS K' L σ τ none = bcMember gS K' L σ τ none := by
  unfold bcMember
  rw [← zeroSetOf_bcAut, bcAutIso_resSec]

end Aut

end KLOS.Lsim.Dense
end
