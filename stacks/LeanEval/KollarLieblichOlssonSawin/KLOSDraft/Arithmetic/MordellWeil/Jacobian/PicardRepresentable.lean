module

public import StacksFrontier.AlgebraicGeometry.PicardScheme.CurvePicard.PicardCurveRepresentable
public import StacksFrontier.AlgebraicGeometry.Curves.ModelBaseChange
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Jacobian.PicardBaseChange
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Jacobian.PicardDescent.Final
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Jacobian.PicardFiniteDescent
public import StacksFrontier.AlgebraicGeometry.PicardScheme.CurvePicard.Jacobian

set_option maxSynthPendingDepth 3

/-!
# Representability of the Picard functor of a pointed curve over an arbitrary field

StacksDraft proves `Stacks.PicardFunctor.isRepresentable_picardFunctor_of_isSepClosed`
(Stacks 0B9Z) for separably closed base fields.  The only place where `IsSepClosed` enters is
`TwistToNormalized` (Stacks 0B9Y, density of rational points).

**Warning (the "twist" route does not extend).**  For an arbitrary field `L`,
`Stacks.PicardFunctor.TwistToNormalized B hX hk f` is *false* in general, even for a curve with a
rational point: take `L = 𝔽₂` and a genus-`2` curve with `J(L) = 0` (class number one), `K = L`,
and the invertible module `ω_X`; a twist `L₀` by an invertible module of `X` must have degree
`2 - g = 0`, hence `L₀ ≅ 𝒪`, but `h⁰(ω_X) = 2 ≠ 1`.  So the gluing criterion
`isRepresentable_picardFunctor_of_translates`, which only translates by `L`-rational points of
`Pic`, cannot cover `Pic_{X/L}` over a non-closed field and Galois descent is needed.

## Contents

* `KLOS.MordellWeil.Jacobian.PicDescent.isRepresentable_picardFunctor_final`: Galois descent
  from a finite level `E ⊆ L^sep` (`PicardDescent/`).
* `KLOS.MordellWeil.Jacobian.isRepresentable_picardFunctor'`: the target of PIC-1, derived from
  the descent lemma and the separably closed case.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.PicardFunctor

universe u

namespace KLOS.MordellWeil.Jacobian.PicRep

/-- A big fppf site carrying a curve and its base field, with the structure morphism. -/
theorem exists_site_data {L : Type u} [Field L] {C : Scheme.{u}} (f : C ⟶ Spec (.of L)) :
    ∃ (B : BigFppfSite.{u}) (hX : B.Contains C) (hk : B.Contains (Spec (.of L)))
      (fb : B.obj hX ⟶ B.obj hk), B.inclusion.map fb = f := by
  have : Small.{u} ({C, Spec (.of L)} : Set Scheme.{u}) := inferInstance
  obtain ⟨B, hB⟩ := BigFppfSite.exists_containing ({C, Spec (.of L)} : Set Scheme.{u})
  have hX : B.Contains C := hB _ (by simp)
  have hk : B.Contains (Spec (.of L)) := hB _ (by simp)
  exact ⟨B, hX, hk, B.inclusion.preimage (X := B.obj hX) (Y := B.obj hk) f,
    B.inclusion.map_preimage _⟩

variable {L : Type u} [Field L] (B : BigFppfSite.{u}) {X : Scheme.{u}} (hX : B.Contains X)
  (hk : B.Contains (Spec (.of L))) (fb : B.obj hX ⟶ B.obj hk)
  [IsCurve L (B.inclusion.map fb)] [GeometricallyIrreducible (B.inclusion.map fb)]
  [Smooth (B.inclusion.map fb)] [IsProper (B.inclusion.map fb)]
  [IsProjectiveVariety L (B.inclusion.map fb)]
  (σ : Spec (.of L) ⟶ X) (hσ : σ ≫ B.inclusion.map fb = 𝟙 _)

/-- (**(a)**, base change of the Picard functor.)  Let the big fppf site `B` contain a
pullback square `X' → X`, `Spec L' → Spec L` of a curve along a field extension, and let `g`
be the morphism `Spec L' ⟶ Spec L` of the site.  Then the Picard functor of `X'/L'` is the
restriction of the Picard functor of `X/L` along `Over.map g : BigFppfOver B (Spec L') ⥤
BigFppfOver B (Spec L)`.

Intended proof: on the presheaves of Picard groups, `X'_T = X ×_L T` for an `L'`-scheme `T`
(pasting of pullbacks), so the two presheaves agree on the nose up to the canonical isomorphism
of fibre products; sheafification commutes with the (cocontinuous, continuous) functor
`Over.map g`, because a cover of an `L'`-scheme is a cover of the underlying `L`-scheme and every
cover of `Over.map g T` over `L` is refined by a cover coming from `L'`-schemes
(`Spec L' ⟶ Spec L` being faithfully flat). -/
theorem picardFunctor_baseChange_iso
    {L' : Type u} [Field L'] {X' : Scheme.{u}} (hX' : B.Contains X')
    (hk' : B.Contains (Spec (.of L'))) (fb' : B.obj hX' ⟶ B.obj hk')
    (p : B.obj hX' ⟶ B.obj hX) (g : B.obj hk' ⟶ B.obj hk)
    (hp : IsPullback (B.inclusion.map p) (B.inclusion.map fb') (B.inclusion.map fb)
      (B.inclusion.map g)) :
    Nonempty ((Over.map g).op ⋙ picardFunctor B hX hk fb ≅ picardFunctor B hX' hk' fb') :=
  KLOS.MordellWeil.Jacobian.picardFunctor_baseChange_iso B hX hX' hk hk' fb fb' p g hp

/-- (**EXTERNAL (b)**, spreading out / finitely many translates.)  Let `L'` be separably closed
and separable over `L`, and suppose `Pic_{X'/L'}` is representable.  Then `Pic` is
representable already over a finite Galois subextension `L''/L` (together with a site containing
`X'' = X_{L''}`).

Intended proof: let `P'` represent `Pic_{X'/L'}`; its degree components are of finite type, and
`Pic^d ≅ Pic^g` by translation by `O((g-d)σ)`.  The normalized open `W ⊂ Pic^g_{L'}`
(`H¹ = 0`, `h⁰ = 1`) is nonempty, so the translates `W - a`, `a ∈ J(L')`, cover the
quasi-compact `Pic^g_{L'}`; finitely many `a_1,…,a_n ∈ Pic^0(X_{L'})` suffice.  Every line bundle
on `X_{L'}` is defined over a finite subextension (EGA IV 8.5, or: `a_i` is a difference of
divisors supported on `L'`-points of `X`, which are defined over a finite subfield).  Over
`L''` containing these fields (and Galois), the hypothesis `htrans` of
`isRepresentable_picardFunctor_of_normalized` holds with the finitely many rational translates
`a_i`, whence `Pic_{X''/L''}` is representable by the existing gluing argument. -/
theorem exists_finiteGalois_representable
    (L' : Type u) [Field L'] [Algebra L L'] [Algebra.IsSeparable L L'] [IsSepClosed L']
    (B' : BigFppfSite.{u}) {X' : Scheme.{u}} (hX' : B'.Contains X')
    (hk' : B'.Contains (Spec (.of L'))) (fb' : B'.obj hX' ⟶ B'.obj hk')
    (p : X' ⟶ X)
    (hp : IsPullback p (B'.inclusion.map fb') (B.inclusion.map fb)
      (Spec.map (CommRingCat.ofHom (algebraMap L L'))))
    [(picardFunctor B' hX' hk' fb').IsRepresentable] :
    ∃ (L'' : Type u) (_ : Field L'') (_ : Algebra L L'') (_ : FiniteDimensional L L'')
      (_ : Algebra.IsSeparable L L'') (B'' : BigFppfSite.{u}) (X'' : Scheme.{u})
      (hX'' : B''.Contains X'') (hk'' : B''.Contains (Spec (.of L'')))
      (fb'' : B''.obj hX'' ⟶ B''.obj hk'') (p'' : X'' ⟶ X)
      (_ : IsPullback p'' (B''.inclusion.map fb'') (B.inclusion.map fb)
        (Spec.map (CommRingCat.ofHom (algebraMap L L'')))),
      (picardFunctor B'' hX'' hk'' fb'').IsRepresentable := by
  classical
  obtain ⟨E, hE, S', z', hT, s₀, hs₀⟩ :=
    KLOS.MordellWeil.Jacobian.PicFin.exists_finite_level_twistFamily L (B.inclusion.map fb) L'
  let g : Spec (.of E) ⟶ Spec (.of L) := Spec.map (CommRingCat.ofHom (algebraMap L E))
  let X'' : Scheme.{u} := pullback (B.inclusion.map fb) g
  let f'' : X'' ⟶ Spec (.of E) := pullback.snd (B.inclusion.map fb) g
  have hC : IsCurve E f'' := isCurve_pullback_snd_of_smooth L E (B.inclusion.map fb)
  obtain ⟨B'', hX'', hk'', fb'', hfb''⟩ := exists_site_data (L := E) f''
  have hsm : Smooth f'' := inferInstance
  have hprop : IsProper f'' := inferInstance
  have hgi : GeometricallyIrreducible f'' := inferInstance
  have hpr : IsProjectiveMorphism f'' :=
    IsProjectiveMorphism.baseChange (IsProjectiveVariety.isProjective (k := L)) g
  have : IsCurve E (B''.inclusion.map fb'') := hfb'' ▸ hC
  have : Smooth (B''.inclusion.map fb'') := hfb'' ▸ hsm
  have : IsProper (B''.inclusion.map fb'') := hfb'' ▸ hprop
  have : GeometricallyIrreducible (B''.inclusion.map fb'') := hfb'' ▸ hgi
  have : IsProjectiveVariety E (B''.inclusion.map fb'') :=
    (isProjectiveVariety_iff _ _).2 ⟨inferInstance, hfb'' ▸ hpr⟩
  let σ'' : Spec (.of E) ⟶ X'' := pullback.lift s₀ (𝟙 _) (by simpa using hs₀)
  have hσ'' : σ'' ≫ B''.inclusion.map fb'' = 𝟙 _ := by
    rw [hfb'']; exact pullback.lift_snd _ _ _
  have htw : Stacks.PicardFunctor.TwistToNormalized B'' hX'' hk'' fb'' := by
    intro K _ _ X₁ f₁ p₁ hp₁ M hM
    exact KLOS.MordellWeil.Jacobian.PicFin.exists_baseChangeTwist_of_twistFamily f'' hT K f₁ p₁
      (hfb'' ▸ hp₁) M
  exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, B'', X'', hX'', hk'', fb'',
    pullback.fst (B.inclusion.map fb) g, hfb'' ▸ IsPullback.of_hasPullback _ _,
    Stacks.PicardFunctor.isRepresentable_picardFunctor_of_twistToNormalized B'' hX'' hk'' fb''
      σ'' hσ'' htw⟩

/-- **PIC-1.** The Picard functor of a pointed smooth projective geometrically irreducible curve
over an arbitrary field is representable. -/
theorem isRepresentable_picardFunctor' :
    (picardFunctor B hX hk fb).IsRepresentable :=
  KLOS.MordellWeil.Jacobian.PicDescent.isRepresentable_picardFunctor_final B hX hk fb

end KLOS.MordellWeil.Jacobian.PicRep
end
