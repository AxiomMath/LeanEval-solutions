module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.SectionsGe
public import StacksFrontier.AlgebraicGeometry.Variety.EulerChar.HilbertPolynomialFreeTwist
public import StacksFrontier.AlgebraicGeometry.TopDegreeCoherentFiniteness.SeparatedFiniteType
public import StacksFrontier.AlgebraicGeometry.Constructions.GeneratingSectionsRestrict
public import StacksFrontier.AlgebraicGeometry.Variety.Projective.HyperplaneDegreeOneSurjective
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.SmoothProjectiveVariety
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceNoetherian.Basic

set_option maxSynthPendingDepth 3

/-!
# A closed immersion of an integral surface into `ℙ²_k` is an isomorphism, and `h⁰(ℙ²,𝒪(1)) = 3`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace KLOS.Ji

variable {X : Scheme.{u}} {k : Type u} [Field k]

example : IsIntegral (projectiveSpaceOverRing 2 (.of k)) := inferInstance
example : IrreducibleSpace (projectiveSpaceOverRing 2 (.of k)) := inferInstance

/-- A closed immersion of an integral surface into `ℙ²_k` is an isomorphism. -/
theorem isIso_of_isClosedImmersion_projectiveSpace_two [IsIntegral X]
    (hdim : topologicalKrullDim X = 2)
    (g : X ⟶ projectiveSpaceOverRing 2 (.of k)) [IsClosedImmersion g] : IsIso g := by
  haveI : IsNoetherian (projectiveSpaceOverRing 2 (.of k)) :=
    projectiveSpaceOver_isNoetherian 2 (Spec (.of k))
  haveI : Surjective g := by
    refine ⟨?_⟩
    by_contra hne
    have hA : IsClosed (Set.range g.base) := g.isClosedEmbedding.isClosed_range
    have hne' : Set.range g.base ≠ Set.univ := fun h => hne (by
      intro y; exact (Set.eq_univ_iff_forall.mp h) y)
    have h3 : topologicalKrullDim (projectiveSpaceOverRing 2 (.of k)) = (2 : WithBot ℕ∞) :=
      topologicalKrullDim_projectiveSpaceOverRing k 2
    have h1 := topologicalKrullDim_le_of_isClosed_ne_univ hA hne' 1 (by
      rw [h3]; norm_num)
    have h2 : topologicalKrullDim (Set.range g.base) = topologicalKrullDim X :=
      (g.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq _).symm
    rw [h2, hdim] at h1
    norm_num at h1
  exact isIso_of_isClosedImmersion_of_surjective g

section Sections

open Stacks.ProjectiveFromSections Stacks.AmpleProjectiveImmersion Stacks.ProjectiveSpaceModuli KLOS.Bertini
  Stacks.AlgebraicGeometry.ProjTwistTensorPow AlgebraicGeometry.SectionsEqualizer
  Stacks.Ample

/-- If the morphism `φ_{(L,b)} : X → ℙʳ_k` is an isomorphism then `h⁰(L) ≤ r + 1`. -/
theorem finrank_top_le_of_isIso_toProjectiveSpaceOver {f : X ⟶ Spec (.of k)}
    {L : X.Modules} [IsInvertibleModule X L] {r : ℕ}
    (b : Fin (r + 1) → Γ(L, ⊤)) (hb : GeneratesStalks b)
    [IsIso (toProjectiveSpaceOver b hb f)] :
    Module.finrank k (⊤ : KLOS.Bertini.LinSys f L) ≤ r + 1 := by
  set φ := toProjectiveSpaceOver b hb f with hφ
  obtain ⟨α, -⟩ := exists_iso_pullback_toProjectiveSpaceOver b hb f
  have hfst : φ ≫ (projectiveSpaceOverRing r (.of k) ↘ Spec (.of k)) = f :=
    toProjectiveSpaceOver_fst b hb f
  let Θ : (globalSectionsOver (projectiveSpaceOverRing r (.of k) ↘ Spec (.of k))).obj
      (twistOver r (Spec (.of k)) 1) →ₗ[k] Stacks.Bertini.globalSections k f L :=
    { toFun := fun g => α.hom.app ⊤ (pullbackGlobalSections φ _ g)
      map_add' := fun x y => by
        erw [map_add, map_add]
        rfl
      map_smul' := fun a x => by
        have hc : φ.appTop (((Scheme.ΓSpecIso (.of k)).inv ≫
            (projectiveSpaceOverRing r (.of k) ↘ Spec (.of k)).appTop).hom a) =
            ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom a := by
          rw [← hfst, Scheme.Hom.comp_appTop]
          rfl
        show α.hom.app ⊤ (pullbackGlobalSections φ _ ((((Scheme.ΓSpecIso (.of k)).inv ≫
            (projectiveSpaceOverRing r (.of k) ↘ Spec (.of k)).appTop).hom a :
              Γ(projectiveSpaceOverRing r (.of k), ⊤)) •
            (show Γ(twistOver r (Spec (.of k)) 1, ⊤) from x))) =
          ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom a •
            (α.hom.app ⊤ (pullbackGlobalSections φ _ x) : Γ(L, ⊤))
        rw [pullbackGlobalSections_smul, Scheme.Modules.Hom.app_smul, hc] }
  have hsurj : Function.Surjective Θ := by
    intro t
    obtain ⟨g, hg⟩ := surjective_pullbackGlobalSections_of_isIso φ
      (projectiveSpaceTwistingSheaf r (Spec (.of k))) (α.inv.app ⊤ (show Γ(L, ⊤) from t))
    refine ⟨g, ?_⟩
    show α.hom.app ⊤ (pullbackGlobalSections φ _ g) = (show Γ(L, ⊤) from t)
    have hg' : pullbackGlobalSections φ (projectiveSpaceTwistingSheaf r (Spec (.of k))) g =
        α.inv.app ⊤ (show Γ(L, ⊤) from t) := hg
    rw [hg']
    exact Scheme.Modules.app_hom_app_inv α ⊤ _
  have h1 : Module.finrank k ((globalSectionsOver
      (projectiveSpaceOverRing r (.of k) ↘ Spec (.of k))).obj (twistOver r (Spec (.of k)) 1)) =
      r + 1 := by
    have := finrank_globalSectionsOver_twistOver k r 1
    rw [Nat.cast_one] at this
    rw [this, add_comm, Nat.choose_succ_self_right]
  have hfin : Module.Finite k ((globalSectionsOver
      (projectiveSpaceOverRing r (.of k) ↘ Spec (.of k))).obj (twistOver r (Spec (.of k)) 1)) :=
    Module.finite_of_finrank_pos (by rw [h1]; omega)
  have h2 : Module.finrank k (⊤ : KLOS.Bertini.LinSys f L) =
      Module.finrank k (LinearMap.range Θ) := by
    rw [LinearMap.range_eq_top.mpr hsurj]
  rw [h2]
  have := LinearMap.finrank_range_le Θ
  omega

end Sections

end KLOS.Ji

end
