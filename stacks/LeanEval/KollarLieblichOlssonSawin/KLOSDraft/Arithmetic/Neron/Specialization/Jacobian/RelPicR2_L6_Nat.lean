module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2_L6_Core

set_option maxSynthPendingDepth 3

/-!
# Leaf L6: naturality of the Abel–Jacobi points `bTri` in the field point
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial Stacks.SheafOfModules

universe u

namespace KLOS.Neron.Spec.R2.L6

section Nat

variable {k : Type u} [Field k] {U T : Scheme.{u}} {j : U ⟶ P1 k} {π : T ⟶ U}
  (h : KLOS.Neron.Setting k U T j π) {f' : k[X]} {c' : Chart (j ≫ P1.toSpec k) f'}
  {𝒥 : Over (Spec (CommRingCat.of (Localization.Away f')))} [GrpObj 𝒥]
  (P : PoincareData c' π 𝒥) (s : Localization.Away f')
  (H3 : ∀ {L : Type u} [Field L] (β : P.cov.B →+* L),
      β (algebraMap (Localization.Away f') P.cov.B s) ≠ 0 →
      EssFT (β.comp (algebraMap (Localization.Away f') P.cov.B)) → GoodAt c' π 𝒥 P.PB β)
  {L L' M : Type u} [Field L] [Field L'] [Field M]

/-- Naturality of `bTri` along `ρ : L → L'`. -/
theorem bTri_natural (ψt : Localization.Away f' →+* L) (ψt' : Localization.Away f' →+* L')
    (ρ : L →+* L') (hρ : ρ.comp ψt = ψt') (hs : ψt s ≠ 0) (hs' : ψt' s ≠ 0)
    (γ : P.cov.B →+* M) (κ : L →+* M) (κ' : L' →+* M) (hκ : κ'.comp ρ = κ)
    (hγ : γ.comp (algebraMap (Localization.Away f') P.cov.B) = κ.comp ψt)
    (hγ' : γ.comp (algebraMap (Localization.Away f') P.cov.B) = κ'.comp ψt')
    (hess : EssFT (κ.comp ψt)) (hess' : EssFT (κ'.comp ψt'))
    (hid : (RingHom.id M).comp (κ.comp ψt) = κ'.comp ψt')
    (x : Multiplicative (picDegZero (baseFibreπ c' π ψt)))
    (x' : Multiplicative (picDegZero (baseFibreπ c' π ψt')))
    (hx : pullbackPicardHom (baseFibreMap c' π ρ hρ) (Multiplicative.toAdd x).1 =
      (Multiplicative.toAdd x').1) :
    PtsAt.map 𝒥 (RingHom.id M) hid (bTri h P s H3 ψt hs γ κ hγ hess x) =
      bTri h P s H3 ψt' hs' γ κ' hγ' hess' x' := by
  refine eq_bTri_of_clsFor h P s H3 ψt' hs' γ κ' hγ' hess' x' _ ?_
  rw [clsFor_map c' π 𝒥 P.PB γ γ (RingHom.id M) (RingHom.id_comp γ) hγ hγ' hid,
    clsFor_bTri h P s H3 ψt hs γ κ hγ hess x, ← pullbackPicardHom_comp_apply, ← hx,
    ← pullbackPicardHom_comp_apply, baseFibreMap_comp c' π κ (RingHom.id M) rfl hid,
    baseFibreMap_comp c' π ρ κ' hρ rfl]
  rw [baseFibreMap_congr c' π (show (RingHom.id M).comp κ = κ'.comp ρ from hκ.symm) _ _]

end Nat

end KLOS.Neron.Spec.R2.L6

end
