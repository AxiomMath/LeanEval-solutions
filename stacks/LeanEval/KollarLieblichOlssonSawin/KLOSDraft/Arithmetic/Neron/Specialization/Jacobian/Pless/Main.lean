module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.Pless.Assembly
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Jacobian.PicardDescent.Final

set_option maxSynthPendingDepth 3

/-!
# The Jacobian of a smooth projective geometrically connected curve over any field

`CurveAJ f` for every such curve `f : C → Spec K` (no rational point, no hypothesis on `K`):
the point-free `Pic⁰_{C/K}` (`Pless`) is representable by descent from the finite separable
subextension `E ⊆ K^{sep}` of the twist family of PIC-1 (over which `C` has a point and the
translation property holds), and is an abelian variety with the right points.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Stacks.PicardFunctor Opposite

universe u

namespace KLOS.Neron.Spec

variable {K : Type u} [Field K] {C : Scheme.{u}}

/-- **`exists_curveAJ`: Abel–Jacobi data for every smooth projective geometrically connected
curve over any field** (JD-b, curve-intrinsic form). -/
theorem exists_curveAJ (f : C ⟶ Spec (CommRingCat.of K))
    (h1 : SmoothOfRelativeDimension 1 f) (h2 : IsProjectiveMorphism f)
    (h3 : KLOS.Neron.GeomConnectedFibres f) :
    Nonempty (CurveAJ f) := by
  classical
  obtain ⟨c1, c2, c3, c4, c5⟩ := KLOS.MordellWeil.curve_instances K C f h1 h2 h3
  obtain ⟨B, hX, hk, fb, rfl⟩ := KLOS.MordellWeil.Jacobian.exists_bigFppfSite_data f
  haveI := KLOS.MordellWeil.Jacobian.PicDescent.isRepresentable_picardFunctor_final B hX hk fb
  have hcont : ∀ {L : Type u} [Field L] (φ : K →+* L), EssFT φ →
      B.Contains (Spec (CommRingCat.of L)) := fun {L} _ φ hφ => by
    letI := φ.toAlgebra
    haveI : Algebra.EssFiniteType K L := hφ
    exact Pointed.contains_spec_of_essFiniteType B hk L
  -- the finite level `E` of the twist family of PIC-1
  let L' := SeparableClosure K
  obtain ⟨E, hE, S', z', hT, s₀, hs₀⟩ :=
    KLOS.MordellWeil.Jacobian.PicFin.exists_finite_level_twistFamily K (B.inclusion.map fb) L'
  let g₀ : Spec (CommRingCat.of E) ⟶ Spec (CommRingCat.of K) :=
    Spec.map (CommRingCat.ofHom (algebraMap K E))
  let X'' : Scheme.{u} := pullback (B.inclusion.map fb) g₀
  let f'' : X'' ⟶ Spec (CommRingCat.of E) := pullback.snd (B.inclusion.map fb) g₀
  have hC : IsCurve E f'' :=
    isCurve_pullback_snd_of_smooth K E (B.inclusion.map fb)
  have hk'' : B.Contains (Spec (CommRingCat.of E)) :=
    lt_of_le_of_lt (Scheme.size_le_of_locallyOfFiniteType_of_quasiCompact g₀) hk
  have hX'' : B.Contains X'' :=
    lt_of_le_of_lt (Scheme.size_le_of_locallyOfFiniteType_of_quasiCompact
      (pullback.fst (B.inclusion.map fb) g₀)) hX
  let fb'' : B.obj hX'' ⟶ B.obj hk'' :=
    B.inclusion.preimage (X := B.obj hX'') (Y := B.obj hk'') f''
  have hfb'' : B.inclusion.map fb'' = f'' := B.inclusion.map_preimage _
  let p : B.obj hX'' ⟶ B.obj hX :=
    B.inclusion.preimage (X := B.obj hX'') (Y := B.obj hX) (pullback.fst (B.inclusion.map fb) g₀)
  have hp0 : B.inclusion.map p = pullback.fst (B.inclusion.map fb) g₀ := B.inclusion.map_preimage _
  let g : B.obj hk'' ⟶ B.obj hk :=
    B.inclusion.preimage (X := B.obj hk'') (Y := B.obj hk) g₀
  have hg : B.inclusion.map g = g₀ := B.inclusion.map_preimage _
  have hp : IsPullback (B.inclusion.map p) (B.inclusion.map fb'') (B.inclusion.map fb)
      (B.inclusion.map g) := by
    rw [hp0, hfb'', hg]
    exact IsPullback.of_hasPullback _ _
  have hsm : Smooth f'' := inferInstance
  have hprop : IsProper f'' := inferInstance
  have hgi : GeometricallyIrreducible f'' := inferInstance
  have hpr : IsProjectiveMorphism f'' :=
    IsProjectiveMorphism.baseChange (IsProjectiveVariety.isProjective (k := K)) g₀
  haveI : IsCurve E (B.inclusion.map fb'') := hfb'' ▸ hC
  haveI : Smooth (B.inclusion.map fb'') := hfb'' ▸ hsm
  haveI : IsProper (B.inclusion.map fb'') := hfb'' ▸ hprop
  haveI : GeometricallyIrreducible (B.inclusion.map fb'') := hfb'' ▸ hgi
  haveI : IsProjectiveVariety E (B.inclusion.map fb'') :=
    (isProjectiveVariety_iff _ _).2 ⟨inferInstance, hfb'' ▸ hpr⟩
  let σ'' : Spec (CommRingCat.of E) ⟶ X'' := pullback.lift s₀ (𝟙 _) (by simpa using hs₀)
  have hσ'' : σ'' ≫ B.inclusion.map fb'' = 𝟙 _ := by
    rw [hfb'']; exact pullback.lift_snd _ _ _
  have htw : Stacks.PicardFunctor.TwistToNormalized B hX'' hk'' fb'' := by
    intro K₁ _ _ X₁ f₁ p₁ hp₁ M hM
    exact KLOS.MordellWeil.Jacobian.PicFin.exists_baseChangeTwist_of_twistFamily f'' hT K₁ f₁ p₁
      (hfb'' ▸ hp₁) M
  haveI := KLOS.MordellWeil.Jacobian.PicDescent.isRepresentable_picardFunctor_final B hX'' hk'' fb''
  exact Pless.curveAJ_of_pless B hX hk fb hX'' hk'' fb'' p g hg hp σ'' hσ''
    (exists_translate_mem_curveNormalizedLocus B hX'' hk''
      fb'' σ'' hσ'' htw) hcont

end KLOS.Neron.Spec

end
