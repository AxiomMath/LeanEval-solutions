module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.FibreDegree
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.Dim
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.Chart

set_option maxSynthPendingDepth 3

/-!
# Constancy of the fibre degree over the chart (node JD6)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial Stacks.SheafOfModules
  ProperFlatFibreEulerCharacteristic

universe u

namespace KLOS.Neron.Spec

variable {k : Type u} [Field k] {U T : Scheme.{u}} {j : U ⟶ P1 k} {π : T ⟶ U}

theorem smoothOfRelativeDimension_pullback_snd' {X S T : Scheme.{u}} (f : X ⟶ S) (g : T ⟶ S)
    (r : ℕ) [SmoothOfRelativeDimension r f] : SmoothOfRelativeDimension r (pullback.snd f g) :=
  (smoothOfRelativeDimension_isStableUnderBaseChange (n := r)).of_isPullback
    (IsPullback.of_hasPullback f g) inferInstance

attribute [local instance] smoothOfRelativeDimension_pullback_snd'

theorem mem_degZero_of_trivial_aux (h : Setting k U T j π) {f : k[X]}
    (c : Chart (j ≫ P1.toSpec k) f) (a : k) (ha : f.eval a ≠ 0) (x : T.picardGroup)
    (hx : pullbackPicardHom (fibreι π (c.pt a ha).1) x = 0) : x ∈ degZero c π := by
  haveI := h.smooth
  haveI : IsProper π := isProper_of_isProjectiveMorphism π h.projective
  haveI : Smooth π := SmoothOfRelativeDimension.smooth 1 π
  haveI : Flat π := inferInstance
  haveI : LocallyOfFinitePresentation π := inferInstance
  haveI : Flat (pullback.snd π c.ι) := inferInstance
  haveI : IsProper (pullback.snd π c.ι) := inferInstance
  haveI : LocallyOfFinitePresentation (pullback.snd π c.ι) := inferInstance
  obtain ⟨L, hL, hxL⟩ : ∃ (L : (pullback π c.ι : Scheme.{u}).Modules)
      (hL : Stacks.SheafOfModules.IsInvertible (pullback π c.ι : Scheme.{u}).presheaf
        (Stacks.RingedSpace.structureIsSheaf (pullback π c.ι : Scheme.{u}).toRingedSpace) L),
      Stacks.SheafOfModules.picardClass (pullback π c.ι : Scheme.{u}).presheaf
        (Stacks.RingedSpace.structureIsSheaf (pullback π c.ι : Scheme.{u}).toRingedSpace) L hL =
        pullbackPicardHom (pullback.fst π c.ι) x :=
    ⟨_, _, Stacks.Picard.classOf_picardRepresentative (pullback π c.ι : Scheme.{u}).toRingedSpace _⟩
  have hLinv := Stacks.Picard.isInvertible_ringCatSheaf_of_isInvertible L hL
  haveI : L.IsFinitePresentation :=
    Stacks.ModuleDescent.isFinitePresentation_of_isInvertible _ L hLinv
  have hlc := isLocallyConstant_fibreχ_sub (pullback.snd π c.ι) L hLinv
  obtain ⟨y⟩ : Nonempty (Spec (CommRingCat.of k)) := inferInstance
  obtain ⟨D, hDlc, hD⟩ : ∃ D : (Spec (CommRingCat.of (Localization.Away f))) → ℤ,
      IsLocallyConstant D ∧ ∀ s, D s = fibreCoherentEulerCharacteristic (pullback.snd π c.ι) L s -
        @fibreCoherentEulerCharacteristic _ _ (pullback.snd π c.ι) _
          (SheafOfModules.unit (pullback π c.ι : Scheme.{u}).ringCatSheaf)
          (Stacks.AlgebraicGeometry.ModuleLimits.isFinitePresentation_unit _) s :=
    ⟨_, hlc, fun _ => rfl⟩
  have key : ∀ (a' : k) (ha' : f.eval a' ≠ 0)
      (hp : IsProper (fibreStructure π (c.pt a' ha').1))
      (hd : topologicalKrullDim (fibre π (c.pt a' ha').1) ≤ 1),
      (@Stacks.Picard.ofSchemeDegree k _ _ (fibreStructure π (c.pt a' ha').1) hp hd)
        (pullbackPicardHom (fibreι π (c.pt a' ha').1) x) =
        D ((Spec.map (CommRingCat.ofHom (evalAway f a' ha').toRingHom)).base y) := by
    intro a' ha' hp hd
    haveI := hp
    let g : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of (Localization.Away f)) :=
      Spec.map (CommRingCat.ofHom (evalAway f a' ha').toRingHom)
    let e := pullbackLeftPullbackSndIso π c.ι g
    let e' : pullback (pullback.snd π c.ι) g ⟶ fibre π (c.pt a' ha').1 := e.hom
    haveI : IsIso e' := inferInstanceAs (IsIso (pullbackLeftPullbackSndIso π c.ι g).hom)
    have hd' : topologicalKrullDim (pullback (pullback.snd π c.ι) g : Scheme.{u}) ≤ 1 :=
      topologicalKrullDim_le_one_of_smooth (pullback.snd _ g)
    have hes : e' ≫ fibreStructure π (c.pt a' ha').1 = pullback.snd (pullback.snd π c.ι) g :=
      pullbackLeftPullbackSndIso_hom_snd π c.ι g
    haveI : IsProper (e' ≫ fibreStructure π (c.pt a' ha').1) := by
      rw [hes]; infer_instance
    have h1 := Stacks.Picard.ofSchemeDegree_schemePullbackClass_of_isIso k
      (fibreStructure π (c.pt a' ha').1) e' hd hd'
      (pullbackPicardHom (fibreι π (c.pt a' ha').1) x)
    have h2 := Stacks.Picard.ofSchemeDegree_congr_structureMap k hes hd'
      (Stacks.Picard.schemePullbackClass e' (pullbackPicardHom (fibreι π (c.pt a' ha').1) x))
    have h3 := ofSchemeDegree_pullback_eq (pullback.snd π c.ι) g hd' L hL y
    have h4 : Stacks.Picard.schemePullbackClass e'
        (pullbackPicardHom (fibreι π (c.pt a' ha').1) x) =
        Stacks.Picard.schemePullbackClass (pullback.fst (pullback.snd π c.ι) g)
          (Stacks.SheafOfModules.picardClass (pullback π c.ι : Scheme.{u}).presheaf
            (Stacks.RingedSpace.structureIsSheaf (pullback π c.ι : Scheme.{u}).toRingedSpace) L hL) := by
      rw [hxL]
      calc _ = pullbackPicardHom e' (pullbackPicardHom (fibreι π (c.pt a' ha').1) x) :=
            (pullbackPicardHom_eq_schemePullbackClass _ _).symm
        _ = pullbackPicardHom (e' ≫ fibreι π (c.pt a' ha').1) x :=
            (pullbackPicardHom_comp_apply _ _ _).symm
        _ = pullbackPicardHom (pullback.fst (pullback.snd π c.ι) g ≫ pullback.fst π c.ι) x := by
            rw [show e' ≫ fibreι π (c.pt a' ha').1 =
              pullback.fst (pullback.snd π c.ι) g ≫ pullback.fst π c.ι from
              pullbackLeftPullbackSndIso_hom_fst π c.ι g]
        _ = pullbackPicardHom (pullback.fst (pullback.snd π c.ι) g)
              (pullbackPicardHom (pullback.fst π c.ι) x) := pullbackPicardHom_comp_apply _ _ _
        _ = _ := pullbackPicardHom_eq_schemePullbackClass _ _
    rw [← h1]
    erw [h2]
    rw [h4, h3, hD]
  have hf0 : f ≠ 0 := by rintro rfl; simp at ha
  haveI : IsDomain (Localization.Away f) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hf0)
  have hconst : ∀ a' : k, ∀ ha' : f.eval a' ≠ 0,
      D ((Spec.map (CommRingCat.ofHom (evalAway f a' ha').toRingHom)).base y) =
        D ((Spec.map (CommRingCat.ofHom (evalAway f a ha).toRingHom)).base y) :=
    fun a' ha' => hDlc.apply_eq_of_preconnectedSpace _ _
  have h0 : D ((Spec.map (CommRingCat.ofHom (evalAway f a ha).toRingHom)).base y) = 0 := by
    have hp : IsProper (fibreStructure π (c.pt a ha).1) :=
      inferInstanceAs (IsProper (pullback.snd _ _))
    have hd : topologicalKrullDim (fibre π (c.pt a ha).1) ≤ 1 :=
      @topologicalKrullDim_le_one_of_smooth k _ _ (pullback.snd π (c.pt a ha).1)
        (smoothOfRelativeDimension_pullback_snd' π (c.pt a ha).1 1)
    rw [← key a ha hp hd, hx, map_zero]
  simp only [degZero, AddSubgroup.mem_iInf]
  intro a' ha'
  simp only [fibreDegZero, AddSubgroup.mem_comap, AddSubgroup.mem_iInf]
  intro hp hd
  rw [AddMonoidHom.mem_ker, key a' ha' hp hd, hconst a' ha', h0]

end KLOS.Neron.Spec

end
