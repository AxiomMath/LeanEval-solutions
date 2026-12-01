module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Nodes

set_option maxSynthPendingDepth 3

/-!
# Helpers for JD-e: `T_{Frac A}` versus the generic fibre `T_η`

* `KLOS.Neron.Spec.GenericFibre.pullback_eq_zero_iff_of_iso`: if `e : V₁ ⟶ V₂` is an isomorphism
  with `e ≫ g₂ = g₁`, then a class of `Pic T` has trivial pullback to `T ×_U V₁` iff to `T ×_U V₂`.
* `KLOS.Neron.Spec.GenericFibre.exists_iso_spec_stalk`: `Spec Frac A → U` is isomorphic over `U` to
  `Spec 𝒪_{U,η} → U`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial Stacks.SheafOfModules

universe u

namespace KLOS.Neron.Spec.GenericFibre

theorem pullback_eq_zero_iff_of_iso {T U V₁ V₂ : Scheme.{u}} (π : T ⟶ U) (g₁ : V₁ ⟶ U)
    (g₂ : V₂ ⟶ U) (e : V₁ ⟶ V₂) [IsIso e] (he : e ≫ g₂ = g₁) (x : T.picardGroup) :
    pullbackPicardHom (pullback.fst π g₁) x = 0 ↔ pullbackPicardHom (pullback.fst π g₂) x = 0 := by
  have he' : inv e ≫ g₁ = g₂ := by rw [← he]; simp
  let m : pullback π g₁ ⟶ pullback π g₂ :=
    pullback.map π g₁ π g₂ (𝟙 _) e (𝟙 U) (by simp) (by simp [he])
  let n : pullback π g₂ ⟶ pullback π g₁ :=
    pullback.map π g₂ π g₁ (𝟙 _) (inv e) (𝟙 U) (by simp) (by simp [he'])
  haveI : IsIso m := ⟨n, by ext <;> simp [m, n], by ext <;> simp [m, n]⟩
  have hm : m ≫ pullback.fst π g₂ = pullback.fst π g₁ := by simp [m]
  have hinv : inv m ≫ pullback.fst π g₁ = pullback.fst π g₂ := by
    rw [← hm]; simp
  constructor
  · intro h
    rw [← hinv, pullbackPicardHom_comp_apply, h, map_zero]
  · intro h
    rw [← hm, pullbackPicardHom_comp_apply, h, map_zero]

theorem exists_iso_spec_stalk {U : Scheme.{u}} [IsIntegral U] (A : CommRingCat.{u}) [IsDomain A]
    (ι : Spec A ⟶ U) [IsOpenImmersion ι] :
    ∃ e : Spec (CommRingCat.of (FractionRing A)) ⟶ Spec (U.presheaf.stalk (genericPoint U)),
      IsIso e ∧ e ≫ U.fromSpecStalk (genericPoint U) =
        Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A))) ≫ ι := by
  have hη : ι (genericPoint (Spec A)) = genericPoint U :=
    genericPoint_eq_of_isOpenImmersion ι
  generalize genericPoint U = y at hη ⊢
  subst hη
  let F := (Spec A).functionField
  let φ : F ≃ₐ[A] FractionRing A := IsLocalization.algEquiv (nonZeroDivisors A) F (FractionRing A)
  refine ⟨Spec.map (CommRingCat.ofHom φ.toRingEquiv.toRingHom) ≫ Spec.map (ι.stalkMap _), ?_, ?_⟩
  · haveI : IsIso (Spec.map (CommRingCat.ofHom φ.toRingEquiv.toRingHom)) :=
      inferInstanceAs (IsIso (Spec.map (RingEquiv.toCommRingCatIso φ.toRingEquiv).hom))
    infer_instance
  · rw [Category.assoc, Scheme.SpecMap_stalkMap_fromSpecStalk, Spec.fromSpecStalk_eq,
      ← Category.assoc, ← Spec.map_comp]
    congr 2
    ext x
    exact φ.commutes x

end KLOS.Neron.Spec.GenericFibre

end
