module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.PoincareSectionPoints.BaseChange
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.PoincareSectionPoints.Galois

set_option maxSynthPendingDepth 3

/-!
# The map on `T`-points induced by a morphism of base changes
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  KLOS.Neron.Spec KLOS.Descent

universe u

namespace KLOS.AV.PSP

variable {L K : Type u} [Field L] [Field K] [Algebra L K]
  {J B : Over (Spec (.of L))} [GrpObj J] [GrpObj B]

/-- `g : B_K ⟶ J_K` induces `B(T) → J(T)` for every `K`-algebra `T`. -/
def Gg (g : baseChangeOver (algebraMap L K) B ⟶ baseChangeOver (algebraMap L K) J)
    {T : Type u} [CommRing T] (ψ : K →+* T) :
    PtsAt B (ψ.comp (algebraMap L K)) → PtsAt J (ψ.comp (algebraMap L K)) :=
  fun y => ptsPullback (algebraMap L K) J ψ
    ((ptsPullback (algebraMap L K) B ψ).symm y ≫ g)

theorem Gg_map (g : baseChangeOver (algebraMap L K) B ⟶ baseChangeOver (algebraMap L K) J)
    {T T' : Type u} [CommRing T] [CommRing T'] (ψ : K →+* T) (ψ' : K →+* T') (ρ : T →+* T')
    (h : ρ.comp ψ = ψ') (h' : ρ.comp (ψ.comp (algebraMap L K)) = ψ'.comp (algebraMap L K))
    (y : PtsAt B (ψ.comp (algebraMap L K))) :
    Gg g ψ' (PtsAt.map B ρ h' y) = PtsAt.map J ρ h' (Gg g ψ y) := by
  unfold Gg
  have e : (ptsPullback (algebraMap L K) B ψ').symm (PtsAt.map B ρ h' y) =
      PtsAt.map _ ρ h ((ptsPullback (algebraMap L K) B ψ).symm y) := by
    apply (ptsPullback (algebraMap L K) B ψ').injective
    rw [ptsPullback_map _ _ _ _ _ h]
    simp
  have e2 : ∀ z : PtsAt (baseChangeOver (algebraMap L K) B) ψ,
      PtsAt.map _ ρ h z ≫ g = PtsAt.map _ ρ h (z ≫ g) := by
    intro z; simp [PtsAt.map]
  rw [e, e2, ptsPullback_map _ _ _ _ _ h]

theorem ptsPullback_comp_map (f : J ⟶ B) {T : Type u} [CommRing T] (ψ : K →+* T)
    (z : PtsAt (baseChangeOver (algebraMap L K) J) ψ) :
    ptsPullback (algebraMap L K) B ψ
      (z ≫ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap L K)))).map f) =
    ptsPullback (algebraMap L K) J ψ z ≫ f := by
  apply Over.OverMorphism.ext
  simp [ptsPullback, pullbackHomEquiv, precompIsoEquiv]
  rw [Adjunction.homEquiv_naturality_right_symm]
  rfl

theorem Gg_comp (f : J ⟶ B)
    (g : baseChangeOver (algebraMap L K) B ⟶ baseChangeOver (algebraMap L K) J) (n : ℕ)
    (hg : g ≫ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap L K)))).map f =
      mulN (baseChangeOver (algebraMap L K) B) n)
    {T : Type u} [CommRing T] (ψ : K →+* T) (y : PtsAt B (ψ.comp (algebraMap L K))) :
    Gg g ψ y ≫ f = y ^ n := by
  unfold Gg
  rw [← ptsPullback_comp_map, Category.assoc, hg, mulN, GrpObj.comp_zpow, Category.comp_id,
    zpow_natCast, map_pow]
  simp

end KLOS.AV.PSP

end
