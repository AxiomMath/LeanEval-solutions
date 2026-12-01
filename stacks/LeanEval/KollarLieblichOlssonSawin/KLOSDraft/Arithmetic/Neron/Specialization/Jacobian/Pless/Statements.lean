module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.Pless.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.Pless.StructureSheaf
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Jacobian.PicardDescent.AffineDegree
public import StacksFrontier.AlgebraicGeometry.PicardScheme.PicardSequenceMiddleExactness
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologyOfAPoint

set_option maxSynthPendingDepth 3

/-!
# Point-free `Pic⁰_{C/K}`: statements of the sub-lemmas (decomposition of E2; proved elsewhere)

All statements are TRUE; each carries a proof sketch.  Setting: `B` a big fppf site, `fb : X → Spec K`
a smooth projective geometrically connected curve (no point), `Pic_{C/K}` representable (PIC-1).
`K'/K` finite separable with `C_{K'}` pointed (`σ'`), `g : Spec K' → Spec K`, `p : X' → X`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.PicardFunctor Opposite

universe u

namespace KLOS.Neron.Spec.Pless

variable {K : Type u} [Field K] (B : BigFppfSite.{u}) {X : Scheme.{u}} (hX : B.Contains X)
  (hk : B.Contains (Spec (CommRingCat.of K))) (fb : B.obj hX ⟶ B.obj hk)
  [IsCurve K (B.inclusion.map fb)] [GeometricallyIrreducible (B.inclusion.map fb)]
  [Smooth (B.inclusion.map fb)] [IsProper (B.inclusion.map fb)]
  [IsProjectiveVariety K (B.inclusion.map fb)]

/-- **(L5a) `𝒪_T ≅ f_{T*}𝒪_{X_T}` for a curve without a point** (Stacks 0B9U / 0E0L: geometrically
reduced, geometrically connected, proper).  Proof: `Γ(C,𝒪) ⊗_K K' = Γ(C_{K'},𝒪) = K'` for `K'/K`
with `C_{K'}` pointed (flat base change of `Γ`), so `K → Γ(C,𝒪)` is an isomorphism; then
`unitToPushforwardUnit` is an isomorphism and stays so under base change
(`isIso_unitToPushforwardUnit_of_isPullback`), as in `isIso_c_baseChange_of_isCurve_of_section`. -/
theorem isIso_c_baseChangeProj (T : BigFppfOver B (Spec (CommRingCat.of K)) hk) :
    IsIso (baseChangeProj B hX hk fb T).toLRSHom.toHom.c :=
  isIso_c_pullback_snd_of_isCurve (B.inclusion.map fb) (B.inclusion.map T.hom)

/-- **(L5) `Pic(C_L) → Pic_{C/K}(L)` is injective for a field `L/K`**: its kernel is the image of
`Pic(Spec L) = 0` (middle exactness `exact_schemePullbackClass_baseChangeProj_toPicardFunctorHom_of_isIso_c`
with (L5a), `subsingleton_picardGroup_spec_field`). -/
theorem injective_toPicardFunctorHom_field (L : Type u) [Field L] [Algebra K L]
    (hL : B.Contains (Spec (CommRingCat.of L))) :
    Function.Injective (toPicardFunctorHom B hX hk fb (fieldObj B hk L hL)) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨N, hN⟩ := (Stacks.PicardFunctor.exact_schemePullbackClass_baseChangeProj_toPicardFunctorHom_of_isIso_c
    B hX hk fb (isIso_c_baseChangeProj B hX hk fb) (fieldObj B hk L hL) x).1 hx
  rw [← hN, Subsingleton.elim N 0]
  exact Stacks.PicardFunctor.schemePullbackClass_zero _

/-- The degree is invariant under extension of the ground field: pullback of a class of `Pic(C_L)`
to `Pic(C_{L'})` along a morphism of field objects (degree is invariant under extension of the
ground field: `picardDegree_schemePullbackClass_of_isPullback`, with `isPullback_baseChangeMap` and
`Spec` being fully faithful). -/
theorem ofSchemeDegree_picardMap_fieldObj {L L' : Type u} [Field L] [Field L'] [Algebra K L]
    [Algebra K L'] (hL : B.Contains (Spec (CommRingCat.of L)))
    (hL' : B.Contains (Spec (CommRingCat.of L')))
    (a : fieldObj B hk L' hL' ⟶ fieldObj B hk L hL)
    (y : picardAt B hX hk fb (fieldObj B hk L hL)) :
    Stacks.Picard.ofSchemeDegree L' (fieldCurve B hX hk fb L' hL')
        (topologicalKrullDim_fieldCurve_le B hX hk fb L' hL') (picardMap B hX hk fb a y) =
      Stacks.Picard.ofSchemeDegree L (fieldCurve B hX hk fb L hL)
        (topologicalKrullDim_fieldCurve_le B hX hk fb L hL) y := by
  classical
  obtain ⟨ρ, hρ⟩ : ∃ ρ : L →+* L', B.inclusion.map a.left = Spec.map (CommRingCat.ofHom ρ) :=
    ⟨(Scheme.Spec.preimage (B.inclusion.map a.left)).unop.hom, by
      simpa [CommRingCat.ofHom_hom] using (Scheme.Spec.map_preimage (B.inclusion.map a.left)).symm⟩
  letI : Algebra L L' := ρ.toAlgebra
  have hP : IsPullback (baseChangeMap B hX hk fb a) (fieldCurve B hX hk fb L' hL')
      (fieldCurve B hX hk fb L hL) (Spec.map (CommRingCat.ofHom (algebraMap L L'))) := by
    have := isPullback_baseChangeMap B hX hk fb a
    rw [hρ] at this
    exact this
  have key := Stacks.PicardCurve.picardDegree_schemePullbackClass_of_isPullback hP
    (topologicalKrullDim_fieldCurve_le B hX hk fb L hL)
    (topologicalKrullDim_fieldCurve_le B hX hk fb L' hL') y
  rw [Stacks.Picard.picardDegree_picardModelAddEquiv, Stacks.Picard.picardDegree_picardModelAddEquiv]
    at key
  exact key

/-- **(L6) A degree-zero class stays of degree zero over a field extension.** -/
theorem picDegZero_picardMap_fieldObj {L L' : Type u} [Field L] [Field L'] [Algebra K L] [Algebra K L']
    (hL : B.Contains (Spec (CommRingCat.of L))) (hL' : B.Contains (Spec (CommRingCat.of L')))
    (a : fieldObj B hk L' hL' ⟶ fieldObj B hk L hL)
    (y : picardAt B hX hk fb (fieldObj B hk L hL))
    (hy : y ∈ picDegZero (fieldCurve B hX hk fb L hL)) :
    picardMap B hX hk fb a y ∈ picDegZero (fieldCurve B hX hk fb L' hL') := by
  rw [KLOS.Neron.Spec.Pointed.mem_picDegZero_iff (fieldCurve B hX hk fb L' hL')
    (topologicalKrullDim_fieldCurve_le B hX hk fb L' hL')] 
  rw [KLOS.Neron.Spec.Pointed.mem_picDegZero_iff (fieldCurve B hX hk fb L hL)
    (topologicalKrullDim_fieldCurve_le B hX hk fb L hL)] at hy
  exact (ofSchemeDegree_picardMap_fieldObj B hX hk fb hL hL' a y).trans hy

section Descent

variable {K' : Type u} [Field K'] [Algebra K K'] [FiniteDimensional K K']
  {X' : Scheme.{u}} (hX' : B.Contains X') (hk' : B.Contains (Spec (CommRingCat.of K')))
  (fb' : B.obj hX' ⟶ B.obj hk') (p : B.obj hX' ⟶ B.obj hX) (g : B.obj hk' ⟶ B.obj hk)
  (hg : B.inclusion.map g = Spec.map (CommRingCat.ofHom (algebraMap K K')))
  (hp : IsPullback (B.inclusion.map p) (B.inclusion.map fb') (B.inclusion.map fb)
    (B.inclusion.map g))
  [IsCurve K' (B.inclusion.map fb')] [GeometricallyIrreducible (B.inclusion.map fb')]
  [Smooth (B.inclusion.map fb')] [IsProper (B.inclusion.map fb')]
  [IsProjectiveVariety K' (B.inclusion.map fb')]
  (σ' : Spec (CommRingCat.of K') ⟶ X') (hσ' : σ' ≫ B.inclusion.map fb' = 𝟙 _)
  [(picardFunctor B hX' hk' fb').IsRepresentable]
  (htrans : ∀ (T : BigFppfOver B (Spec (CommRingCat.of K')) hk')
    (ξ : (picardFunctor B hX' hk' fb').obj (op T)) (t : (BigFppfOver.toScheme B _ hk').obj T),
    ∃ g, t ∈ curveNormalizedLocus B hX' hk' fb' σ' hσ' T
      ((translate B hX' hk' fb' g).hom.app (op T) ξ))

-- (L2) `degZeroFunctor_baseChange_iso` is proved in `Pless/IsoD.lean`.

include htrans in
/-- **(L3a) finite sets of points of `Pic⁰_{C_{K'}/K'}` over one point of `Spec K` lie in an affine
open** (the condition `haff` of `isRepresentable_of_descent`), from the translation property `htrans`
of `C_{K'}` (`exists_isAffineOpen_degreeLocus`: `Pic⁰` is quasi-projective). -/
theorem exists_isAffineOpen_forall_mem_degreeComponent (n : ℕ) (y : Spec (CommRingCat.of K))
    (v : Fin (n + 1) → B.inclusion.obj
      (picardSchemeDegreeComponent B hX' hk' fb' σ' hσ' 0).left)
    (hv : ∀ i, (B.inclusion.map (picardSchemeDegreeComponent B hX' hk' fb' σ' hσ' 0).hom ≫
      B.inclusion.map g) (v i) = y) :
    ∃ U : (B.inclusion.obj (picardSchemeDegreeComponent B hX' hk' fb' σ' hσ' 0).left).Opens,
      IsAffineOpen U ∧ ∀ i, v i ∈ U := by
  obtain ⟨U, hU, hEU⟩ := KLOS.MordellWeil.Jacobian.PicDescent.exists_isAffineOpen_degreeLocus B hX'
    hk' fb' σ' hσ' htrans 0 (Set.range v) (Set.finite_range v)
  exact ⟨U, hU, fun i => hEU ⟨i, rfl⟩⟩

end Descent

end KLOS.Neron.Spec.Pless

end
