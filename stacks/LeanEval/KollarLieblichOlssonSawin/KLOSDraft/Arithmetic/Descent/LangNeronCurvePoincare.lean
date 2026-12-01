module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.LangNeronCurveCover
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.LangNeronCurvePoincareAux
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.LangNeronCurvePoincareAssemble

set_option maxSynthPendingDepth 3

/-!
# Sub-lemma G-b: `PoincareCompat` for the relative Jacobian over `K = k` (leaf L2)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  TensorProduct KLOS.Neron KLOS.Neron.Spec KLOS.Neron.Spec.G

open KLOS.Descent.Lnt (GSetting)
open Stacks.SheafOfModules

universe u

namespace KLOS.Descent

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A]
  {J : Over (Spec (CommRingCat.of A))} [GrpObj J]


section PB

open KLOS.Neron.Spec.G.R2 KLOS.Descent.G KLOS.MordellWeil.Weak.Spreading Stacks.SheafOfModules
open KLOS.Neron.Spec (PtsAt EssFT picDegZero)

variable {Cb U T : Scheme.{u}} {cb : Cb ⟶ Spec (CommRingCat.of k)} {j : U ⟶ Cb} {π : T ⟶ U}
  {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab] {c : Chart (j ≫ cb) Ab}

theorem clsPG_eq (𝒥 : Over (Spec (CommRingCat.of Ab))) [GrpObj 𝒥]
    (PB : (prodScheme c π 𝒥 Ab).picardGroup) {L : Type u} [Field L]
    (ψ : Ab →+* L) (b : PtsAt 𝒥 ψ) :
    clsPG 𝒥 PB ψ b = clsFor c π 𝒥 PB ψ ψ (RingHom.comp_id ψ) b := rfl

open KLOS.MordellWeil.Weak.Spreading in
theorem rigidMapG_eq (𝒥 : Over (Spec (CommRingCat.of Ab))) [GrpObj 𝒥] (σ : U ⟶ T)
    (hσ : σ ≫ π = 𝟙 U) (hσ' : (c.ι ≫ σ) ≫ π = c.ι) :
    KLOS.Descent.G.rigidMap (c := c) σ hσ 𝒥 =
      ((restrictPts 𝒥 (RingHom.id Ab)).symm 1).left ≫
        KLOS.Neron.Spec.G.R2.Export.rigidMap c 𝒥 (c.ι ≫ σ) hσ' := by
  have hw := Over.w ((restrictPts 𝒥 (RingHom.id Ab)).symm 1)
  simp only [Over.mk_hom] at hw
  have hw' : ((restrictPts 𝒥 (RingHom.id Ab)).symm 1).left ≫ (restrictGrpObj Ab 𝒥).hom = 𝟙 _ := by
    rw [hw]; simp
  have R1 : KLOS.Neron.Spec.G.R2.Export.rigidMap c 𝒥 (c.ι ≫ σ) hσ' ≫
      pullback.fst _ _ ≫ pullback.fst _ _ = (restrictGrpObj Ab 𝒥).hom ≫ c.ι ≫ σ := by
    unfold KLOS.Neron.Spec.G.R2.Export.rigidMap
    erw [pullback.lift_fst_assoc, pullback.lift_fst]
  have R2 : KLOS.Neron.Spec.G.R2.Export.rigidMap c 𝒥 (c.ι ≫ σ) hσ' ≫
      pullback.fst _ _ ≫ pullback.snd _ _ = (restrictGrpObj Ab 𝒥).hom := by
    unfold KLOS.Neron.Spec.G.R2.Export.rigidMap
    erw [pullback.lift_fst_assoc, pullback.lift_snd]
  have R3 : KLOS.Neron.Spec.G.R2.Export.rigidMap c 𝒥 (c.ι ≫ σ) hσ' ≫ pullback.snd _ _ = 𝟙 _ := by
    unfold KLOS.Neron.Spec.G.R2.Export.rigidMap
    erw [pullback.lift_snd]
  unfold KLOS.Descent.G.rigidMap KLOS.Descent.G.clsMapG
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · simp only [Category.assoc]
      rw [R1]
      erw [pullback.lift_fst_assoc, pullback.lift_fst, pullback.lift_fst]
      rw [← Category.assoc _ (restrictGrpObj Ab 𝒥).hom, hw']
      exact (Category.id_comp _).symm
    · simp only [Category.assoc]
      rw [R2, hw]
      erw [pullback.lift_fst_assoc, pullback.lift_snd, pullback.lift_snd_assoc]
      exact Category.id_comp _
  · simp only [Category.assoc]
    rw [R3, Category.comp_id]
    erw [pullback.lift_snd, pullback.lift_snd_assoc]
    exact Category.id_comp _

end PB

/-- **G-b, part 1 (rigidified Poincaré bundle).**  For a relative-Jacobian cover `X` there is a line
bundle `PB` on `T ×_U R.J`, rigidified along `σ × 0`, which is `PBGoodG` for the Abel–Jacobi model
`X.M`.  (Generalised-base analogue of `Export.exists_relJacobian_poincare`; the cover/descent
machinery is in `GRelPicR2_Export*.lean`.) -/
theorem RelJacCover.exists_pbGood [IsAlgClosed k] [CharZero k] [IsDomain A] (X : RelJacCover k J)
    [Nonempty (Localization.Away X.g →ₐ[k] k)] :
    ∃ PB : (KLOS.Neron.Spec.G.R2.prodScheme X.c X.π X.R.J (Localization.Away X.g)).picardGroup,
      pullbackPicardHom (KLOS.Descent.G.rigidMap (c := X.c) X.σ X.hσ X.R.J) PB = 0 ∧
        PBGoodG X.R.J X.M PB := by
  obtain ⟨P, hM⟩ := KLOS.Neron.Spec.G.R2.Export.exists_poincareData_of_modelAJ X.c X.R.J X.h X.M
  have hσ' : (X.c.ι ≫ X.σ) ≫ X.π = X.c.ι := by rw [Category.assoc, X.hσ, Category.comp_id]
  obtain ⟨PB, hrig, H1, H2, H3⟩ :=
    KLOS.Neron.Spec.G.R2.Export.exists_good_of_poincareData X.c X.R.J (X.c.ι ≫ X.σ) hσ' X.h X.M P hM
  refine ⟨PB, ?_, ⟨?_, ?_, ?_⟩⟩
  · rw [rigidMapG_eq (c := X.c) X.R.J X.σ X.hσ hσ', pullbackPicardHom_comp_apply, hrig, map_zero]
  · intro L _ ψ b
    exact H1 ψ b
  · intro L _ ψ hψ b
    exact H2 ψ hψ b _
  · intro L _ ψ hψ
    exact H3 ψ hψ

/-- **G-b, part 2 (the datum at `K = k`).**  A good rigidified Poincaré bundle makes
`relJacobianK_of_relJacobian` satisfy `PoincareCompat`: the Abel–Jacobi map `aj` inverts `cls`
(`PBGoodG.aj_cls`), `PhiLink` identifies `R.Φ` with `aj`, and `Pic(T_k) = Pic(T)`. -/
theorem poincareCompat_of_pbGood [IsAlgClosed k] [CharZero k] [IsDomain A] (X : RelJacCover k J)
    [Nonempty (Localization.Away X.g →ₐ[k] k)]
    (PB : (KLOS.Neron.Spec.G.R2.prodScheme X.c X.π X.R.J (Localization.Away X.g)).picardGroup)
    (hrig : pullbackPicardHom (KLOS.Descent.G.rigidMap (c := X.c) X.σ X.hσ X.R.J) PB = 0)
    (hPB : PBGoodG X.R.J X.M PB) :
    (KLOS.Descent.G.relJacobianK_of_relJacobian X.h X.c X.R X.M X.hlink).PoincareCompat
      X.σ X.hσ :=
  poincareCompat_of_pbGood_aux X.h X.c X.R X.M X.hlink X.σ X.hσ PB hrig hPB

/-- **G-b (Poincaré bundle for the generalised base).**  For the `RelJacobianK` datum
`relJacobianK_of_relJacobian` (GRelJacobianK.lean:210) of a cover `X` there is a line bundle `PB` on
`T ×_U R.J`, rigidified along `σ`, with the `PoincareCompat` properties (GGlueG1.lean:86).

Model: the `k[X]` version `relJacobianK_poincareCompat` (RelJacobianBC.lean:94, built from
`Poincare.PBGood`, `Export.exists_relJacobian_poincare`, `RelJacobianPoincare.lean:143`); the
generalised-base analogue is missing.  Estimated 3 h *if* a rigidified universal line bundle on
`T ×_U R.J` with `aj ∘ cls = id` is available from `ModelAJ`/`exists_curveAJ_univ_of_point`
(RelPicR2_L2Pt.lean:171); otherwise this is the real content of Poincaré-bundle existence and should be
split. -/
theorem RelJacCover.poincareCompat [IsAlgClosed k] [CharZero k] [IsDomain A] (X : RelJacCover k J)
    [Nonempty (Localization.Away X.g →ₐ[k] k)] :
    (KLOS.Descent.G.relJacobianK_of_relJacobian X.h X.c X.R X.M X.hlink).PoincareCompat
      X.σ X.hσ := by
  obtain ⟨PB, hrig, hPB⟩ := X.exists_pbGood
  exact poincareCompat_of_pbGood X PB hrig hPB

end KLOS.Descent

end
