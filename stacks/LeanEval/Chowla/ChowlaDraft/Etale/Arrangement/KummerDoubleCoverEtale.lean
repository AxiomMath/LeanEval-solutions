module

public import LeanEval.Chowla.ChowlaDraft.Etale.Arrangement.KummerSquareIso

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# The Kummer double cover `t ↦ t²` of `𝔾_m` is étale

We identify `kummerDoubleCover K : D(t²) ⟶ 𝔾_m` with the standard cover
`Spec A[Y]/(Y² - a) ⟶ Spec A` (`A = Γ(𝔾_m)`, `a = t`), which is étale when `2` is a unit
(`QuadraticCover.etale_coverHom`).
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology Stacks.EtaleCohomology.Purity

universe u

namespace ChowlaDraft.KummerSquare

open ChowlaDraft.Pencil ChowlaDraft.QuadraticCover

variable (K : Type u) [Field K]

/-- The coordinate `t` as a unit section of `𝔾_m`. -/
noncomputable abbrev tD : Γ((punctured K).toScheme, ⊤) := tSec (𝟙 (punctured K).toScheme)

lemma specHom_isoSpec' {T X : Scheme.{u}} [IsAffine X] (u : T ⟶ X) (x : Γ(X, ⊤)) :
    specHom (u ≫ X.isoSpec.hom) x = u.appTop x := by
  have h0 : X.isoSpec.hom.appTop = (Scheme.ΓSpecIso Γ(X, ⊤)).hom := Scheme.toSpecΓ_appTop _
  show (u ≫ X.isoSpec.hom).appTop ((Scheme.ΓSpecIso Γ(X, ⊤)).inv x) = _
  rw [appTop_comp_apply, h0]
  congr 1
  exact (Scheme.ΓSpecIso Γ(X, ⊤)).inv_hom_id_apply x

lemma isoSpec_inv_appTop {X : Scheme.{u}} [IsAffine X] (x : Γ(X, ⊤)) :
    X.isoSpec.inv.appTop x = (Scheme.ΓSpecIso Γ(X, ⊤)).inv x := by
  have := specHom_isoSpec' (X.isoSpec.inv) x
  rw [Iso.inv_hom_id] at this
  rw [← this]
  rfl

/-- The coordinate on `D(t²)`. -/
noncomputable abbrev s0 : Γ((squarePreimage K).toScheme, ⊤) := (squarePreimage K).ι.appTop (coordinate K)

lemma s0_sq : s0 K ^ 2 =
    specHom (kummerDoubleCover K ≫ (punctured K).toScheme.isoSpec.hom) (tD K) := by
  refine Eq.trans ?_ (specHom_isoSpec' (kummerDoubleCover K) (tD K)).symm
  have h := congrArg (fun m => m.appTop (coordinate K)) (kummerDoubleCover_comp_ι (K := K))
  simp only [appTop_comp_apply] at h
  show _ = (kummerDoubleCover K).appTop ((𝟙 _ ≫ (punctured K).ι).appTop (coordinate K))
  rw [Category.id_comp, h, squareMap_appTop_coordinate, map_pow]

/-- The comparison `D(t²) ⟶ Spec A[Y]/(Y² - t)`. -/
noncomputable def psiK : (squarePreimage K).toScheme ⟶ Spec (.of (Ring (tD K))) :=
  sqrtHom (tD K) (kummerDoubleCover K ≫ (punctured K).toScheme.isoSpec.hom) (s0 K) (s0_sq K)

lemma psiK_coverHom : psiK K ≫ coverHom (tD K) =
    kummerDoubleCover K ≫ (punctured K).toScheme.isoSpec.hom :=
  sqrtHom_coverHom _ _ _ _

lemma psiK_root : (psiK K).appTop ((Scheme.ΓSpecIso _).inv (AdjoinRoot.root (poly (tD K)))) = s0 K :=
  appTop_sqrtHom_root _ _ _ _

lemma isUnit_rootK : IsUnit (rootSec (tD K) (𝟙 (Spec (.of (Ring (tD K)))))) := by
  have h := rootSec_sq (tD K) (𝟙 _) (g := coverHom (tD K)) (Category.id_comp _)
  have hu : IsUnit (specHom (coverHom (tD K)) (tD K)) := (isUnit_tSec (𝟙 _)).map _
  rw [← h] at hu
  exact (isUnit_pow_iff two_ne_zero).1 hu

/-- The structure map of `Spec A[Y]/(Y² - t)` to `Spec K`. -/
noncomputable def fK : Spec (.of (Ring (tD K))) ⟶ Spec (.of K) :=
  coverHom (tD K) ≫ (punctured K).toScheme.isoSpec.inv ≫ (punctured K).ι ≫
    affineLine K ↘ Spec (.of K)

/-- The inverse comparison. -/
noncomputable def phiK : Spec (.of (Ring (tD K))) ⟶ (squarePreimage K).toScheme :=
  toSquarePre (fK K) _ (isUnit_rootK K)

lemma phiK_coord : (phiK K ≫ (squarePreimage K).ι).appTop (coordinate K) =
    rootSec (tD K) (𝟙 (Spec (.of (Ring (tD K))))) :=
  toSquarePre_appTop _ _ _

lemma phiK_kdc : phiK K ≫ kummerDoubleCover K =
    coverHom (tD K) ≫ (punctured K).toScheme.isoSpec.inv := by
  rw [← cancel_mono (punctured K).ι]
  refine AffineSpace.hom_ext ?_ fun i => ?_
  · simp only [Category.assoc]
    rw [← Category.assoc (kummerDoubleCover K), kummerDoubleCover_comp_ι]
    simp only [Category.assoc, squareMap_over]
    have := toSquarePre_over (fK K) _ (isUnit_rootK K)
    simp only [Category.assoc] at this
    exact this
  · have hi : i = ⟨0⟩ := Subsingleton.elim _ _
    subst hi
    have e1 : (phiK K ≫ kummerDoubleCover K ≫ (punctured K).ι).appTop (coordinate K) =
        rootSec (tD K) (𝟙 _) ^ 2 := by
      rw [kummerDoubleCover_comp_ι, ← Category.assoc, comp_squareMap_appTop, phiK_coord]
    have e2 := rootSec_sq (tD K) (𝟙 _) (g := coverHom (tD K)) (Category.id_comp _)
    have e3 : specHom (coverHom (tD K)) (tD K) =
        (coverHom (tD K) ≫ (punctured K).toScheme.isoSpec.inv ≫ (punctured K).ι).appTop
          (coordinate K) := by
      simp only [appTop_comp_apply]
      show _ = (coverHom (tD K)).appTop ((punctured K).toScheme.isoSpec.inv.appTop (tD K))
      rw [isoSpec_inv_appTop]
      rfl
    have e4 : (phiK K ≫ kummerDoubleCover K ≫ (punctured K).ι).appTop (AffineSpace.coord (Spec (.of K)) ⟨0⟩) = _ := e1
    simp only [Category.assoc] at e1 e3 ⊢
    exact (e1.trans e2).trans e3

lemma phiK_psiK : phiK K ≫ psiK K = 𝟙 _ := by
  refine hom_ext_sqrt (tD K) ?_ ?_
  · rw [Category.assoc, psiK_coverHom, ← Category.assoc, phiK_kdc]; simp
  · show (phiK K).appTop ((psiK K).appTop _) = rootSec (tD K) (𝟙 _)
    rw [psiK_root]
    exact phiK_coord K

lemma psiK_phiK : psiK K ≫ phiK K = 𝟙 _ := by
  rw [← cancel_mono (squarePreimage K).ι]
  refine AffineSpace.hom_ext ?_ fun i => ?_
  · have h1 := toSquarePre_over (fK K) _ (isUnit_rootK K)
    rw [← phiK] at h1
    simp only [Category.assoc] at h1 ⊢
    rw [h1, fK, ← Category.assoc (psiK K), psiK_coverHom]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc (kummerDoubleCover K), kummerDoubleCover_comp_ι, Category.assoc,
      squareMap_over, Category.id_comp]
  · have hi : i = ⟨0⟩ := Subsingleton.elim _ _
    subst hi
    simp only [Category.assoc, Category.id_comp]
    show (psiK K).appTop ((phiK K ≫ (squarePreimage K).ι).appTop _) = _
    rw [show AffineSpace.coord (Spec (.of K)) ⟨0⟩ = coordinate K from rfl, phiK_coord]
    exact psiK_root K

instance isIso_psiK : IsIso (psiK K) := ⟨phiK K, psiK_phiK K, phiK_psiK K⟩

end ChowlaDraft.KummerSquare

namespace ChowlaDraft.GenPosArrangement

open ChowlaDraft.KummerSquare ChowlaDraft.Pencil in
/-- The Kummer double cover `t ↦ t²` of `𝔾_m` is étale when `2` is a unit in `K`. -/
theorem etale_kummerDoubleCover' {K : Type u} [Field K] (h2K : IsUnit (2 : K)) :
    Etale (kummerDoubleCover K) := by
  have h2 : IsUnit (2 : Γ((punctured K).toScheme, ⊤)) := by
    have := h2K.map (specHom ((punctured K).ι ≫ affineLine K ↘ Spec (.of K)))
    rw [map_ofNat] at this
    exact this
  have hk : kummerDoubleCover K = (psiK K ≫ ChowlaDraft.QuadraticCover.coverHom (tD K)) ≫
      (punctured K).toScheme.isoSpec.inv := by
    rw [psiK_coverHom]; simp
  rw [hk]
  haveI := ChowlaDraft.QuadraticCover.etale_coverHom h2 (isUnit_tSec (𝟙 (punctured K).toScheme))
  infer_instance

end ChowlaDraft.GenPosArrangement
