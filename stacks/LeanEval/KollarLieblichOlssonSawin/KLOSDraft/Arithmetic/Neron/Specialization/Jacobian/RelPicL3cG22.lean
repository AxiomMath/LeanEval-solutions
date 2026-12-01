module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicL3cJac

set_option maxSynthPendingDepth 3

/-!
# (G2.2) The universal family: helper lemmas

Route.  Write `ψ = β ∘ (k[X]_{f'} → B)`, `T_ψ = baseFibre c' π ψ`, `𝒥_ψ = fibreAV 𝒥 ψ`.
1. `gMap β : 𝒥_ψ.left ⟶ (restrictGrpObj B 𝒥).left`, the base change `𝒥_ψ → 𝒥_B` along `Spec β`
   (`pullback.map` with identity on `𝒥` and on `Spec k[X]_{f'}`); it lies over `Spec β`.
2. `univMap β : T_ψ ×_M 𝒥_ψ ⟶ T_B ×_B 𝒥_B` is `pullback.lift` of `fst ≫ clsAux β` and
   `snd ≫ gMap β`.
3. `N := univMap^* PB`.  For an `M`-point `b` of `𝒥_ψ`: `(restrictPts 𝒥 β).symm (e b)` has
   `left = b.left ≫ gMap β` (`pullback.hom_ext`, using `restrictPts_left`), hence
   `clsMap β (e b) = (𝟙, s ≫ b.left) ≫ univMap β` again by `pullback.hom_ext`, and the identity on
   Picard groups is `pullbackPicardHom_comp`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial Stacks.SheafOfModules

universe u

namespace KLOS.Neron.Spec.R2

section G22

variable {k : Type u} [Field k] {U T : Scheme.{u}} {j : U ⟶ P1 k} {π : T ⟶ U}
    {f' : k[X]} {c' : Chart (j ≫ P1.toSpec k) f'}
    {𝒥 : Over (Spec (CommRingCat.of (Localization.Away f')))} [GrpObj 𝒥] [IsCommMonObj 𝒥]
    [IsAbelianScheme 𝒥]

/-- The base change `𝒥_ψ ⟶ 𝒥_B` along `Spec β`. -/
def gMap (P : PoincareData c' π 𝒥) {M : Type u} [Field M] (β : P.cov.B →+* M) :
    (fibreAV 𝒥 (β.comp (algebraMap (Localization.Away f') P.cov.B))).left ⟶
      (KLOS.MordellWeil.Weak.Spreading.restrictGrpObj P.cov.B 𝒥).left :=
  pullback.map _ _ _ _ (𝟙 _) (Spec.map (CommRingCat.ofHom β)) (𝟙 _) (by simp)
    (by
      simp only [Category.comp_id, KLOS.MordellWeil.Weak.Spreading.specAlg]
      rw [← Spec.map_comp]; rfl)



theorem gMap_hom (P : PoincareData c' π 𝒥) {M : Type u} [Field M] (β : P.cov.B →+* M) :
    gMap P β ≫ (KLOS.MordellWeil.Weak.Spreading.restrictGrpObj P.cov.B 𝒥).hom =
      (fibreAV 𝒥 (β.comp (algebraMap (Localization.Away f') P.cov.B))).hom ≫
        Spec.map (CommRingCat.ofHom β) :=
  pullback.lift_snd _ _ _

theorem gMap_fst (P : PoincareData c' π 𝒥) {M : Type u} [Field M] (β : P.cov.B →+* M) :
    gMap P β ≫ pullback.fst _ _ = pullback.fst _ _ :=
  (pullback.lift_fst _ _ _).trans (Category.comp_id _)

/-- The universal map `T_ψ ×_M 𝒥_ψ ⟶ T_B ×_B 𝒥_B`. -/
def univMap (P : PoincareData c' π 𝒥) {M : Type u} [Field M] (β : P.cov.B →+* M) :
    pullback (baseFibreπ c' π (β.comp (algebraMap (Localization.Away f') P.cov.B)))
        (fibreAV 𝒥 (β.comp (algebraMap (Localization.Away f') P.cov.B))).hom ⟶
      prodScheme c' π 𝒥 P.cov.B :=
  pullback.lift (pullback.fst _ _ ≫ clsAux c' π β) (pullback.snd _ _ ≫ gMap P β) (by
    have h1 : clsAux c' π β ≫ relπ c' π (algebraMap (Localization.Away f') P.cov.B) =
        baseFibreπ c' π (β.comp (algebraMap (Localization.Away f') P.cov.B)) ≫
          Spec.map (CommRingCat.ofHom β) := pullback.lift_snd _ _ _
    rw [Category.assoc, h1, ← Category.assoc, pullback.condition, Category.assoc, Category.assoc,
      gMap_hom])

theorem univMap_fst (P : PoincareData c' π 𝒥) {M : Type u} [Field M] (β : P.cov.B →+* M) :
    univMap P β ≫ pullback.fst _ _ = pullback.fst _ _ ≫ clsAux c' π β :=
  pullback.lift_fst _ _ _

theorem univMap_snd (P : PoincareData c' π 𝒥) {M : Type u} [Field M] (β : P.cov.B →+* M) :
    univMap P β ≫ pullback.snd _ _ = pullback.snd _ _ ≫ gMap P β :=
  pullback.lift_snd _ _ _

theorem clsMap_eq (P : PoincareData c' π 𝒥) {M : Type u} [Field M] (β : P.cov.B →+* M)
    (b : PtsAt (fibreAV 𝒥 (β.comp (algebraMap (Localization.Away f') P.cov.B))) (RingHom.id M))
    (c : PtsAt 𝒥 (β.comp (algebraMap (Localization.Away f') P.cov.B)))
    (hc : c.left = b.left ≫ pullback.fst _ _)
    (q : baseFibre c' π (β.comp (algebraMap (Localization.Away f') P.cov.B)) ⟶
      pullback (baseFibreπ c' π (β.comp (algebraMap (Localization.Away f') P.cov.B)))
        (fibreAV 𝒥 (β.comp (algebraMap (Localization.Away f') P.cov.B))).hom)
    (hq1 : q ≫ pullback.fst _ _ = 𝟙 _)
    (hq2 : q ≫ pullback.snd _ _ =
      baseFibreπ c' π (β.comp (algebraMap (Localization.Away f') P.cov.B)) ≫ b.left) :
    clsMap c' π 𝒥 β c =
      q ≫ univMap P β := by
  set w := (KLOS.MordellWeil.Weak.Spreading.restrictPts 𝒥 β).symm c with hw
  have hwl : w.left = b.left ≫ gMap P β := by
    have h1 := KLOS.MordellWeil.Weak.Spreading.restrictPts_left (R₂ := P.cov.B) 𝒥 (ψ := β) w
    have h2 : KLOS.MordellWeil.Weak.Spreading.restrictPts 𝒥 β w = c := by
      rw [hw]; exact MulEquiv.apply_symm_apply _ _
    have hwb := Over.w w
    simp only [Over.mk_hom] at hwb
    have hbb := Over.w b
    simp only [Over.mk_hom] at hbb
    apply pullback.hom_ext
    · have h4 : w.left ≫ pullback.fst _ _ = c.left :=
        h1.symm.trans (congrArg Over.Hom.left h2)
      exact h4.trans (hc.trans ((congrArg (b.left ≫ ·) (gMap_fst P β)).symm.trans
        (Category.assoc _ _ _).symm))
    · have hid : Spec.map (CommRingCat.ofHom (RingHom.id M)) = 𝟙 (Spec (CommRingCat.of M)) := by
        simp
      refine hwb.trans ?_
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      have hg := gMap_hom P β
      have hg' : b.left ≫ gMap P β ≫ (KLOS.MordellWeil.Weak.Spreading.restrictGrpObj P.cov.B 𝒥).hom
          = Spec.map (CommRingCat.ofHom β) := by
        rw [hg, ← Category.assoc, hbb, hid]; exact Category.id_comp _
      exact hg'.symm
  apply pullback.hom_ext
  · rw [Category.assoc, univMap_fst, ← Category.assoc, hq1, Category.id_comp]
    exact pullback.lift_fst _ _ _
  · rw [Category.assoc, univMap_snd, ← Category.assoc, hq2, Category.assoc, ← hwl]
    exact pullback.lift_snd _ _ _

end G22

end KLOS.Neron.Spec.R2

end
