module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Jacobian.PicardDescent.Main
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Jacobian.PicardFiniteDescent
public import StacksFrontier.AlgebraicGeometry.Curves.ModelBaseChange

set_option maxSynthPendingDepth 3

/-!
# PIC-1: representability of the Picard functor of a curve over any field

Finite-level twist family over `E ⊆ L^sep` gives `TwistToNormalized` for `X_E/E`, hence the
translation property `htrans`, hence Galois descent (`Main.lean`) from `E` to `L`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.PicardFunctor Opposite

universe u

namespace KLOS.MordellWeil.Jacobian.PicDescent

variable {L : Type u} [Field L] (B : BigFppfSite.{u}) {X : Scheme.{u}} (hX : B.Contains X)
  (hk : B.Contains (Spec (.of L))) (fb : B.obj hX ⟶ B.obj hk)
  [IsCurve L (B.inclusion.map fb)] [GeometricallyIrreducible (B.inclusion.map fb)]
  [Smooth (B.inclusion.map fb)] [IsProper (B.inclusion.map fb)]
  [IsProjectiveVariety L (B.inclusion.map fb)]

/-- **PIC-1** (same site). -/
theorem isRepresentable_picardFunctor_final :
    (picardFunctor B hX hk fb).IsRepresentable := by
  classical
  let L' := SeparableClosure L
  obtain ⟨E, hE, S', z', hT, s₀, hs₀⟩ :=
    KLOS.MordellWeil.Jacobian.PicFin.exists_finite_level_twistFamily L (B.inclusion.map fb) L'
  let g : Spec (.of E) ⟶ Spec (.of L) := Spec.map (CommRingCat.ofHom (algebraMap L E))
  let X'' : Scheme.{u} := pullback (B.inclusion.map fb) g
  let f'' : X'' ⟶ Spec (.of E) := pullback.snd (B.inclusion.map fb) g
  have hC : IsCurve E f'' := isCurve_pullback_snd_of_smooth L E (B.inclusion.map fb)
  have hk'' : B.Contains (Spec (.of E)) :=
    lt_of_le_of_lt (Scheme.size_le_of_locallyOfFiniteType_of_quasiCompact g) hk
  have hX'' : B.Contains X'' :=
    lt_of_le_of_lt (Scheme.size_le_of_locallyOfFiniteType_of_quasiCompact
      (pullback.fst (B.inclusion.map fb) g)) hX
  let fb'' : B.obj hX'' ⟶ B.obj hk'' := B.inclusion.preimage (X := B.obj hX'') (Y := B.obj hk'') f''
  have hfb'' : B.inclusion.map fb'' = f'' := B.inclusion.map_preimage _
  let p : B.obj hX'' ⟶ B.obj hX :=
    B.inclusion.preimage (X := B.obj hX'') (Y := B.obj hX) (pullback.fst (B.inclusion.map fb) g)
  have hp : IsPullback (B.inclusion.map p) (B.inclusion.map fb'') (B.inclusion.map fb)
      (Spec.map (CommRingCat.ofHom (algebraMap L E))) := by
    rw [hfb'']
    exact (B.inclusion.map_preimage _).symm ▸ IsPullback.of_hasPullback _ _
  have hsm : Smooth f'' := inferInstance
  have hprop : IsProper f'' := inferInstance
  have hgi : GeometricallyIrreducible f'' := inferInstance
  have hpr : IsProjectiveMorphism f'' :=
    IsProjectiveMorphism.baseChange (IsProjectiveVariety.isProjective (k := L)) g
  have : IsCurve E (B.inclusion.map fb'') := hfb'' ▸ hC
  have : Smooth (B.inclusion.map fb'') := hfb'' ▸ hsm
  have : IsProper (B.inclusion.map fb'') := hfb'' ▸ hprop
  have : GeometricallyIrreducible (B.inclusion.map fb'') := hfb'' ▸ hgi
  have : IsProjectiveVariety E (B.inclusion.map fb'') :=
    (isProjectiveVariety_iff _ _).2 ⟨inferInstance, hfb'' ▸ hpr⟩
  let σ'' : Spec (.of E) ⟶ X'' := pullback.lift s₀ (𝟙 _) (by simpa using hs₀)
  have hσ'' : σ'' ≫ B.inclusion.map fb'' = 𝟙 _ := by
    rw [hfb'']; exact pullback.lift_snd _ _ _
  have htw : Stacks.PicardFunctor.TwistToNormalized B hX'' hk'' fb'' := by
    intro K _ _ X₁ f₁ p₁ hp₁ M hM
    exact KLOS.MordellWeil.Jacobian.PicFin.exists_baseChangeTwist_of_twistFamily f'' hT K f₁ p₁
      (hfb'' ▸ hp₁) M
  exact isRepresentable_picardFunctor_of_translates_finiteSeparable B hX hk fb E hX'' hk'' fb'' p
    hp σ'' hσ''
    (exists_translate_mem_curveNormalizedLocus B hX'' hk'' fb'' σ'' hσ'' htw)

end KLOS.MordellWeil.Jacobian.PicDescent

end
