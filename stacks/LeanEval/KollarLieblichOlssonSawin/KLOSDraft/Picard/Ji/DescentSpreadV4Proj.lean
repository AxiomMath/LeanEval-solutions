module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.DescentSpreadA3

set_option maxSynthPendingDepth 3

/-!
# The classifying morphism of a tuple of sections, under pullback
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Ample Stacks.ProjectiveSpaceModuli
  Stacks.ProjectiveFromSections

universe u

namespace KLOS.Ji

section ToProj

variable {Y X S S' : Scheme.{u}} {n : ℕ} {L : X.Modules} [IsInvertibleModule X L]
  (σ : Fin (n + 1) → Γ(L, ⊤)) (hσ : GeneratesStalks σ) (h : Y ⟶ X) (f_X : X ⟶ S) (f_Y : Y ⟶ S')
  (p : S' ⟶ S)

include hσ in
/-- The pulled back tuple of sections still generates the stalks. -/
theorem generatesStalks_pullback :
    GeneratesStalks (fun i => pullbackGlobalSections h L (σ i)) :=
  (pullbackTuple h (GeneratingTuple.mk' L σ hσ)).generates

/-- The classifying morphism of the pulled back tuple of sections lies over `p`. -/
theorem toProjectiveSpaceOver_pullback (hf : f_Y ≫ p = h ≫ f_X) :
    toProjectiveSpaceOver (fun i => pullbackGlobalSections h L (σ i))
        (generatesStalks_pullback σ hσ h) f_Y ≫ projectiveSpaceOverMap n p =
      h ≫ toProjectiveSpaceOver σ hσ f_X := by
  have key : toProjectiveSpaceAtUniverse (fun i => pullbackGlobalSections h L (σ i))
      (generatesStalks_pullback σ hσ h) = h ≫ toProjectiveSpaceAtUniverse σ hσ := by
    apply (pointsEquiv Y n).injective
    have h1 : pointsEquiv X n (toProjectiveSpaceAtUniverse σ hσ) =
        ⟦GeneratingTuple.mk' L σ hσ⟧ := by
      rw [← pointsEquiv_symm_mk' σ hσ]; exact Equiv.apply_symm_apply _ _
    have h2 : pointsEquiv Y n (toProjectiveSpaceAtUniverse
        (fun i => pullbackGlobalSections h L (σ i)) (generatesStalks_pullback σ hσ h)) =
        ⟦GeneratingTuple.mk' ((Scheme.Modules.pullback h).obj L)
          (fun i => pullbackGlobalSections h L (σ i)) (generatesStalks_pullback σ hσ h)⟧ := by
      rw [← pointsEquiv_symm_mk']; exact Equiv.apply_symm_apply _ _
    rw [h2, pointsEquiv_apply, ← pointsOfHom, pointsOfHom_comp]
    have h3 : pointsOfHom (toProjectiveSpaceAtUniverse σ hσ) = ⟦GeneratingTuple.mk' L σ hσ⟧ := h1
    rw [h3, pullbackPoints_mk]
    rfl
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, projectiveSpaceOverMap_fst, ← Category.assoc, toProjectiveSpaceOver_fst,
      Category.assoc, toProjectiveSpaceOver_fst]
    exact hf
  · show (_ ≫ projectiveSpaceOverMap n p) ≫ projectiveSpaceOver.toIntegralAtUniverse n S =
      (h ≫ _) ≫ projectiveSpaceOver.toIntegralAtUniverse n S
    rw [Category.assoc, projectiveSpaceOverMap_snd, toProjectiveSpaceOver_snd, Category.assoc,
      toProjectiveSpaceOver_snd, key]

/-- A morphism to `ℙⁿ_{S'}` which lies over `S'`, and over `S` is the classifying morphism of `σ`,
is the classifying morphism of the pulled back tuple. -/
theorem eq_toProjectiveSpaceOver_pullback (hf : f_Y ≫ p = h ≫ f_X)
    (g' : Y ⟶ projectiveSpaceOver n S')
    (hg'1 : g' ≫ pullback.fst (terminal.from S')
      (terminal.from (projectiveSpaceAtUniverse.{u} n)) = f_Y)
    (hg'2 : g' ≫ projectiveSpaceOverMap n p = h ≫ toProjectiveSpaceOver σ hσ f_X) :
    g' = toProjectiveSpaceOver (fun i => pullbackGlobalSections h L (σ i))
        (generatesStalks_pullback σ hσ h) f_Y := by
  refine (isPullback_projectiveSpaceOverMap n p).hom_ext ?_ ?_
  · rw [hg'2, toProjectiveSpaceOver_pullback σ hσ h f_X f_Y p hf]
  · rw [hg'1, toProjectiveSpaceOver_fst]

end ToProj

end KLOS.Ji

end
