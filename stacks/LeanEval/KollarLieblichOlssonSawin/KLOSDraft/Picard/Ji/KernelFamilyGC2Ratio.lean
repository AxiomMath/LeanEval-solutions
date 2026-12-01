module

public import StacksFrontier.AlgebraicGeometry.TwistPullbackRatio.Comparison
public import StacksFrontier.AlgebraicGeometry.Descent.EffectiveEpi.QuasicoherentSectionsEqualizer.GlobalSections

set_option maxSynthPendingDepth 3

/-!
# Pulling back a local proportionality of sections

If two global sections `s, s'` of a module `A` on `X` satisfy `s|_W = r • s'|_W` on an open `W`
and `ι : Y ⟶ X` maps `Y` into `W`, then `ι^* s = ι^#(r) • ι^* s'`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Ji.GC

theorem presheaf_map_top_injective {Y : Scheme.{u}} (M : Y.Modules) (U : Y.Opens) (h : U = ⊤)
    (x : Γ(M, ⊤)) (hx : M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op x = 0) : x = 0 := by
  subst h
  have : (homOfLE (le_top : (⊤ : Y.Opens) ≤ ⊤)) = 𝟙 _ := rfl
  rw [this] at hx
  simpa using hx

/-- **Pull-back of a local proportionality.** -/
theorem pullbackGlobalSections_eq_smul_of_res_eq {X Y : Scheme.{u}} (ι : Y ⟶ X) (A : X.Modules)
    (W : X.Opens) (hV : (⊤ : Y.Opens) ≤ ι ⁻¹ᵁ W) (r : Γ(X, W)) (s s' : Γ(A, ⊤))
    (h : A.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op s =
      r • A.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op s') :
    pullbackGlobalSections ι A s = ι.appLE W ⊤ hV r • pullbackGlobalSections ι A s' := by
  rw [← sub_eq_zero]
  refine presheaf_map_top_injective _ (ι ⁻¹ᵁ W) (top_le_iff.mp hV) _ ?_
  have e1 := Stacks.TwistPullbackPinned.pullbackGlobalSections_res ι A W s
  have e2 := Stacks.TwistPullbackPinned.pullbackGlobalSections_res ι A W s'
  rw [h, Stacks.TwistPullbackPinned.pullbackSectionOn_smul] at e1
  have e3 : ((Scheme.Modules.pullback ι).obj A).presheaf.map (homOfLE (le_top : ι ⁻¹ᵁ W ≤ ⊤)).op
      (ι.appLE W ⊤ hV r • pullbackGlobalSections ι A s') =
      ι.app W r • ((Scheme.Modules.pullback ι).obj A).presheaf.map
        (homOfLE (le_top : ι ⁻¹ᵁ W ≤ ⊤)).op (pullbackGlobalSections ι A s') := by
    refine (PresheafOfModules.map_smul ((Scheme.Modules.pullback ι).obj A).val _ _ _).trans ?_
    congr 1
    show (Y.presheaf.map (homOfLE (le_top : ι ⁻¹ᵁ W ≤ ⊤)).op) (ι.appLE W ⊤ hV r) = ι.app W r
    rw [Scheme.Hom.appLE, CommRingCat.comp_apply, ← CommRingCat.comp_apply (Y.presheaf.map _),
      ← Functor.map_comp]
    exact congrArg (fun g => (ConcreteCategory.hom g) (ι.app W r)) (Y.presheaf.map_id _)
  rw [map_sub, ← e1, e3, ← e2, sub_self]

/-- The comparison `(g ≫ b)^* ≅ g^* b^*` on global sections is injective. -/
theorem pullbackComp_app_injective {Y B X : Scheme.{u}} (g : Y ⟶ B) (b : B ⟶ X) (L : X.Modules) :
    Function.Injective (((Scheme.Modules.pullbackComp g b).hom.app L).app ⊤) :=
  (ConcreteCategory.bijective_of_isIso (((Scheme.Modules.pullbackComp g b).hom.app L).app ⊤)).1

/-- If the iterated pull-backs along `ι` of `p^*u, p^*v` are proportional, so are the pull-backs
of `u, v` along `ι ≫ p`. -/
theorem pullbackGlobalSections_comp_eq_smul {Y X' X : Scheme.{u}} (ι : Y ⟶ X') (p : X' ⟶ X)
    (L : X.Modules) (u v : Γ(L, ⊤)) (c : Γ(Y, ⊤))
    (h : pullbackGlobalSections ι ((Scheme.Modules.pullback p).obj L) (pullbackGlobalSections p L u) =
      c • pullbackGlobalSections ι ((Scheme.Modules.pullback p).obj L)
        (pullbackGlobalSections p L v)) :
    pullbackGlobalSections (ι ≫ p) L u = c • pullbackGlobalSections (ι ≫ p) L v := by
  rw [← AlgebraicGeometry.SectionsEqualizer.pullbackGlobalSections_comp,
    ← AlgebraicGeometry.SectionsEqualizer.pullbackGlobalSections_comp, h,
    Scheme.Modules.Hom.app_smul]

/-- Converse direction: if the pull-backs of `u, v` along `g ≫ b` are proportional with ratio
`g^# t`, then the section `b^*u - t • b^*v` pulls back to zero along `g`. -/
theorem pullbackGlobalSections_sub_smul_eq_zero {Y B X : Scheme.{u}} (g : Y ⟶ B) (b : B ⟶ X)
    (L : X.Modules) (u v : Γ(L, ⊤)) (t : Γ(B, ⊤))
    (h : pullbackGlobalSections (g ≫ b) L u = g.appTop t • pullbackGlobalSections (g ≫ b) L v) :
    pullbackGlobalSections g ((Scheme.Modules.pullback b).obj L)
      (pullbackGlobalSections b L u - t • pullbackGlobalSections b L v) = 0 := by
  refine pullbackComp_app_injective g b L ?_
  rw [map_zero, map_sub, AlgebraicGeometry.SectionsEqualizer.pullbackGlobalSections_smul, map_sub,
    Scheme.Modules.Hom.app_smul, AlgebraicGeometry.SectionsEqualizer.pullbackGlobalSections_comp,
    AlgebraicGeometry.SectionsEqualizer.pullbackGlobalSections_comp, h, sub_self]

end KLOS.Ji.GC

end
