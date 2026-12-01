module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LinkProofs.ZGroup.YOrd
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LinkProofs.ZGroup.MulCross

set_option maxSynthPendingDepth 3

/-!
# Additivity of the order-vector difference under the product of sections (Y-level)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample

universe u

namespace KLOS.Lsim.ZO

open Stacks.AlgebraicGeometry.ProjChartFromRatios (mulSections)
open Stacks.TensorPowers (natTensorPow)
open Stacks.TensorPowerTrivialize (resTop)

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive
  Stacks.SectionRingGeometric.schemeTensorRightAdditive

variable {Y : Scheme.{u}} [IsReduced Y] [IsLocallyNoetherian Y] (L' : Y.Modules)
  [IsInvertibleModule Y L']

theorem dOrd_mul {a a' : ℕ} {b : Y}
    (h : ringKrullDim (Y.presheaf.stalk b) = 1 ∧ IsRegularLocalRing (Y.presheaf.stalk b))
    (σ₁ σ₂ : Γ(natTensorPow L' a, ⊤)) (τ₁ τ₂ : Γ(natTensorPow L' a', ⊤))
    (hs₁ : Disjoint (zeroSetOf (natTensorPow L' a) σ₁) (Sigma Y))
    (hs₂ : Disjoint (zeroSetOf (natTensorPow L' a) σ₂) (Sigma Y))
    (ht₁ : Disjoint (zeroSetOf (natTensorPow L' a') τ₁) (Sigma Y))
    (ht₂ : Disjoint (zeroSetOf (natTensorPow L' a') τ₂) (Sigma Y))
    (hm₁ : Disjoint (zeroSetOf (natTensorPow L' (a + a')) (mulSections L' σ₁ τ₁)) (Sigma Y))
    (hm₂ : Disjoint (zeroSetOf (natTensorPow L' (a + a')) (mulSections L' σ₂ τ₂)) (Sigma Y)) :
    dOrd (natTensorPow L' (a + a')) b (mulSections L' σ₁ τ₁) (mulSections L' σ₂ τ₂) =
      dOrd (natTensorPow L' a) b σ₁ σ₂ + dOrd (natTensorPow L' a') b τ₁ τ₂ := by
  haveI := h.2
  haveI : IsDomain (Y.presheaf.stalk b) := IsRegularLocalRing.isDomain _
  obtain ⟨V, hbV, p, q, hrel, hp, hq⟩ := exists_ratio (natTensorPow L' a) b σ₁ σ₂
  obtain ⟨V', hbV', p', q', hrel', hp', hq'⟩ := exists_ratio (natTensorPow L' a') b τ₁ τ₂
  have c₁ := coef_ne_zero (natTensorPow L' a) b σ₁ hs₁
  have c₂ := coef_ne_zero (natTensorPow L' a) b σ₂ hs₂
  have d₁ := coef_ne_zero (natTensorPow L' a') b τ₁ ht₁
  have d₂ := coef_ne_zero (natTensorPow L' a') b τ₂ ht₂
  set W : Y.Opens := V ⊓ V' with hW
  have hbW : b ∈ W := ⟨hbV, hbV'⟩
  have hWV : W ≤ V := inf_le_left
  have hWV' : W ≤ V' := inf_le_right
  have r1 : (Y.presheaf.map (homOfLE hWV).op q) • resTop (natTensorPow L' a) σ₂ W =
      (Y.presheaf.map (homOfLE hWV).op p) • resTop (natTensorPow L' a) σ₁ W := by
    have := congrArg ((natTensorPow L' a).presheaf.map (homOfLE hWV).op) hrel
    rw [map_smul_res _ hWV, map_smul_res _ hWV, Scheme.Modules.map_map_le_top _ σ₂ hWV,
      Scheme.Modules.map_map_le_top _ σ₁ hWV] at this
    exact this
  have r2 : (Y.presheaf.map (homOfLE hWV').op q') • resTop (natTensorPow L' a') τ₂ W =
      (Y.presheaf.map (homOfLE hWV').op p') • resTop (natTensorPow L' a') τ₁ W := by
    have := congrArg ((natTensorPow L' a').presheaf.map (homOfLE hWV').op) hrel'
    rw [map_smul_res _ hWV', map_smul_res _ hWV', Scheme.Modules.map_map_le_top _ τ₂ hWV',
      Scheme.Modules.map_map_le_top _ τ₁ hWV'] at this
    exact this
  set Q := Y.presheaf.map (homOfLE hWV).op q
  set P := Y.presheaf.map (homOfLE hWV).op p
  set Q' := Y.presheaf.map (homOfLE hWV').op q'
  set P' := Y.presheaf.map (homOfLE hWV').op p'
  have hX : (Q * Q') • resTop (natTensorPow L' (a + a')) (mulSections L' σ₂ τ₂) W =
      (P * P') • resTop (natTensorPow L' (a + a')) (mulSections L' σ₁ τ₁) W := by
    rw [mul_smul, KLOS.Gen.mulSections_cross_right L' σ₂ r2, smul_comm,
      KLOS.Gen.mulSections_cross_left L' τ₁ r1, smul_smul, mul_comm P' P]
  have g1 : ∀ x : Γ(Y, V), Y.presheaf.germ W b hbW (Y.presheaf.map (homOfLE hWV).op x) =
      Y.presheaf.germ V b hbV x := fun x => TopCat.Presheaf.germ_res_apply Y.presheaf (homOfLE hWV) b hbW x
  have g2 : ∀ x : Γ(Y, V'), Y.presheaf.germ W b hbW (Y.presheaf.map (homOfLE hWV').op x) =
      Y.presheaf.germ V' b hbV' x := fun x => TopCat.Presheaf.germ_res_apply Y.presheaf (homOfLE hWV') b hbW x
  have hP : Y.presheaf.germ W b hbW (P * P') = coef (natTensorPow L' a) b σ₂ * coef (natTensorPow L' a') b τ₂ := by
    rw [map_mul, g1, g2, hp, hp']
  have hQ : Y.presheaf.germ W b hbW (Q * Q') = coef (natTensorPow L' a) b σ₁ * coef (natTensorPow L' a') b τ₁ := by
    rw [map_mul, g1, g2, hq, hq']
  have key := dOrd_eq_of_ratio (natTensorPow L' (a + a')) h hm₁ hm₂ W hbW (P * P') (Q * Q') hX
    (by rw [hP]; exact mul_ne_zero c₂ d₂) (by rw [hQ]; exact mul_ne_zero c₁ d₁)
  rw [key, hP, hQ, stalkOrd_mul h c₂ d₂, stalkOrd_mul h c₁ d₁]
  unfold dOrd
  ring

end KLOS.Lsim.ZO

end
