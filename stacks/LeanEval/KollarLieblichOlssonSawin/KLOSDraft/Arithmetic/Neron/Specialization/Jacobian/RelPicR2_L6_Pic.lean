module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.FieldAJBridge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.CurveAJPointed
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.DegreeConstancy
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2_L6_Descent

set_option maxSynthPendingDepth 3

/-!
# Leaf L6: Picard-group plumbing for the fibres `T_ψ`

* `baseFibreMap` is functorial (`baseFibreMap_comp`, `baseFibreMap_congr`);
* the square `T_{ψ'} → T_ψ` over `Spec ρ` is a pullback, hence degree-zero classes pull back to
  degree-zero classes (`pullback_mem_picDegZero`);
* the three EXTERNAL facts about `Pic(T_ψ)` used by `modelAJ_of_poincare` (field extension is
  injective on `Pic`; Galois descent of invariant classes when `T_ψ` is pointed; vertical
  compatibility over a finite étale cover).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial Stacks.SheafOfModules

universe u

namespace KLOS.Neron.Spec.R2.L6

variable {k : Type u} [Field k] {U T : Scheme.{u}} {p : U ⟶ Spec (CommRingCat.of k)} {f : k[X]}
  (c : Chart p f) (π : T ⟶ U)

theorem baseFibreMap_congr {L L' : Type u} [Field L] [Field L'] {ψ : Localization.Away f →+* L}
    {ψ' : Localization.Away f →+* L'} {ρ ρ' : L →+* L'} (e : ρ = ρ') (h : ρ.comp ψ = ψ')
    (h' : ρ'.comp ψ = ψ') : baseFibreMap c π ρ h = baseFibreMap c π ρ' h' := by
  subst e; rfl

theorem baseFibreMap_comp {L L' L'' : Type u} [Field L] [Field L'] [Field L'']
    {ψ : Localization.Away f →+* L} {ψ' : Localization.Away f →+* L'}
    {ψ'' : Localization.Away f →+* L''} (ρ : L →+* L') (ρ' : L' →+* L'')
    (h : ρ.comp ψ = ψ') (h' : ρ'.comp ψ' = ψ'') :
    baseFibreMap c π ρ' h' ≫ baseFibreMap c π ρ h =
      baseFibreMap c π (ρ'.comp ρ) (by rw [RingHom.comp_assoc, h, h']) := by
  apply pullback.hom_ext
  · change (baseFibreMap c π ρ' h' ≫ baseFibreMap c π ρ h) ≫ baseFibreι c π ψ =
      baseFibreMap c π (ρ'.comp ρ) _ ≫ baseFibreι c π ψ
    rw [Category.assoc, baseFibreMap_ι, baseFibreMap_ι, baseFibreMap_ι]
  · change (baseFibreMap c π ρ' h' ≫ baseFibreMap c π ρ h) ≫ baseFibreπ c π ψ =
      baseFibreMap c π (ρ'.comp ρ) _ ≫ baseFibreπ c π ψ
    rw [Category.assoc, baseFibreMap_π, baseFibreMap_π_assoc, baseFibreMap_π, ← Category.assoc,
      Category.assoc _ (Spec.map _), ← Spec.map_comp]
    rfl

theorem pullback_pullback_eq {L L1 L2 L3 : Type u} [Field L] [Field L1] [Field L2] [Field L3]
    {ψ : Localization.Away f →+* L} {ψ1 : Localization.Away f →+* L1}
    {ψ2 : Localization.Away f →+* L2} {ψ3 : Localization.Away f →+* L3}
    (ρ1 : L →+* L1) (h1 : ρ1.comp ψ = ψ1) (r1 : L1 →+* L3) (k1 : r1.comp ψ1 = ψ3)
    (ρ2 : L →+* L2) (h2 : ρ2.comp ψ = ψ2) (r2 : L2 →+* L3) (k2 : r2.comp ψ2 = ψ3)
    (e : r1.comp ρ1 = r2.comp ρ2) (x : (baseFibre c π ψ).picardGroup) :
    pullbackPicardHom (baseFibreMap c π r1 k1) (pullbackPicardHom (baseFibreMap c π ρ1 h1) x) =
    pullbackPicardHom (baseFibreMap c π r2 k2) (pullbackPicardHom (baseFibreMap c π ρ2 h2) x) := by
  rw [← pullbackPicardHom_comp_apply, ← pullbackPicardHom_comp_apply,
    baseFibreMap_comp c π ρ1 r1 h1 k1, baseFibreMap_comp c π ρ2 r2 h2 k2]
  rw [baseFibreMap_congr c π e]

theorem isPullback_baseFibreMap {L L' : Type u} [Field L] [Field L'] {ψ : Localization.Away f →+* L}
    {ψ' : Localization.Away f →+* L'} (ρ : L →+* L') (h : ρ.comp ψ = ψ') :
    IsPullback (baseFibreMap c π ρ h) (baseFibreπ c π ψ') (baseFibreπ c π ψ)
      (Spec.map (CommRingCat.ofHom ρ)) := by
  have hr : IsPullback (baseFibreι c π ψ) (baseFibreπ c π ψ) π
      (Spec.map (CommRingCat.ofHom ψ) ≫ c.ι) := IsPullback.of_hasPullback _ _
  have hs : Spec.map (CommRingCat.ofHom ρ) ≫ Spec.map (CommRingCat.ofHom ψ) ≫ c.ι =
      Spec.map (CommRingCat.ofHom ψ') ≫ c.ι := by
    rw [← Category.assoc, ← Spec.map_comp, ← h]; rfl
  have ho : IsPullback (baseFibreMap c π ρ h ≫ baseFibreι c π ψ) (baseFibreπ c π ψ') π
      (Spec.map (CommRingCat.ofHom ρ) ≫ Spec.map (CommRingCat.ofHom ψ) ≫ c.ι) := by
    rw [hs, baseFibreMap_ι]; exact IsPullback.of_hasPullback _ _
  exact IsPullback.of_right ho (baseFibreMap_π c π ρ h) hr

section Degree

variable {j : U ⟶ P1 k} {π : T ⟶ U}

/-- `T_ψ` is a smooth projective geometrically connected curve over `L`: the instances. -/
theorem curve_instances_baseFibre (h : KLOS.Neron.Setting k U T j π)
    (c : Chart (j ≫ P1.toSpec k) f) {L : Type u} [Field L] (ψ : Localization.Away f →+* L) :
    IsCurve L (baseFibreπ c π ψ) ∧ IsProper (baseFibreπ c π ψ) ∧
      topologicalKrullDim (baseFibre c π ψ) ≤ 1 := by
  obtain ⟨h1, h2, h3⟩ := baseFibre_hyps_bridge h (Spec.map (CommRingCat.ofHom ψ) ≫ c.ι)
  obtain ⟨c1, c2, c3, c4, c5⟩ := KLOS.MordellWeil.curve_instances L _ _ h1 h2 h3
  exact ⟨c1, c2, @DegConst.topologicalKrullDim_le_one_of_smooth _ _ _ (pullback.snd π _) h1⟩

/-- Degree-zero classes pull back to degree-zero classes along a field extension. -/
theorem pullback_mem_picDegZero (h : KLOS.Neron.Setting k U T j π)
    (c : Chart (j ≫ P1.toSpec k) f) {L L' : Type u} [Field L] [Field L']
    {ψ : Localization.Away f →+* L} {ψ' : Localization.Away f →+* L'} (ρ : L →+* L')
    (hρ : ρ.comp ψ = ψ') {x : (baseFibre c π ψ).picardGroup}
    (hx : x ∈ picDegZero (baseFibreπ c π ψ)) :
    pullbackPicardHom (baseFibreMap c π ρ hρ) x ∈ picDegZero (baseFibreπ c π ψ') := by
  obtain ⟨c1, c2, hd⟩ := curve_instances_baseFibre h c ψ
  obtain ⟨c1', c2', hd'⟩ := curve_instances_baseFibre h c ψ'
  haveI := c1; haveI := c2; haveI := c1'; haveI := c2'
  letI : Algebra L L' := ρ.toAlgebra
  have hP := isPullback_baseFibreMap c π ρ hρ
  rw [Pointed.mem_picDegZero_iff _ hd] at hx
  rw [Pointed.mem_picDegZero_iff _ hd']
  have key := Stacks.PicardCurve.picardDegree_schemePullbackClass_of_isPullback hP hd hd' x
  rw [Stacks.Picard.picardDegree_picardModelAddEquiv,
    Stacks.Picard.picardDegree_picardModelAddEquiv] at key
  rw [KLOS.Neron.Spec.DegConst.pullbackPicardHom_eq_schemePullbackClass]
  exact key.trans hx

/-- Pull back degree-zero classes along a field extension, as a group homomorphism. -/
def picBC (h : KLOS.Neron.Setting k U T j π) (c : Chart (j ≫ P1.toSpec k) f)
    {L L' : Type u} [Field L] [Field L'] {ψ : Localization.Away f →+* L}
    {ψ' : Localization.Away f →+* L'} (ρ : L →+* L') (hρ : ρ.comp ψ = ψ') :
    Multiplicative (picDegZero (baseFibreπ c π ψ)) →* Multiplicative (picDegZero (baseFibreπ c π ψ')) :=
  MonoidHom.mk' (fun x => Multiplicative.ofAdd
    ⟨pullbackPicardHom (baseFibreMap c π ρ hρ) (Multiplicative.toAdd x).1,
      pullback_mem_picDegZero h c ρ hρ (Multiplicative.toAdd x).2⟩) (fun x y => by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    exact map_add _ _ _)

theorem picBC_val (h : KLOS.Neron.Setting k U T j π) (c : Chart (j ≫ P1.toSpec k) f)
    {L L' : Type u} [Field L] [Field L'] {ψ : Localization.Away f →+* L}
    {ψ' : Localization.Away f →+* L'} (ρ : L →+* L') (hρ : ρ.comp ψ = ψ')
    (x : Multiplicative (picDegZero (baseFibreπ c π ψ))) :
    (Multiplicative.toAdd (picBC h c ρ hρ x)).1 =
      pullbackPicardHom (baseFibreMap c π ρ hρ) (Multiplicative.toAdd x).1 := rfl

theorem pullback_baseFibreMap_ι' {L L' : Type u} [Field L] [Field L'] (c : Chart p f)
    {ψ : Localization.Away f →+* L} {ψ' : Localization.Away f →+* L'} (ρ : L →+* L')
    (hρ : ρ.comp ψ = ψ') (x : T.picardGroup) :
    pullbackPicardHom (baseFibreMap c π ρ hρ) (pullbackPicardHom (baseFibreι c π ψ) x) =
      pullbackPicardHom (baseFibreι c π ψ') x := by
  rw [← pullbackPicardHom_comp_apply, baseFibreMap_ι]

/-- Nonvanishing of `ψ(g t)` for the inverted element and field points of `A''`. -/
theorem ne_zero_of_inv {A'' : Type u} [CommRing A''] [Algebra (Localization.Away f) A''] {L : Type u} [Field L] (t : Localization.Away f) (ψ : A'' →+* L)
    (ht : IsUnit (algebraMap (Localization.Away f) A'' t)) :
    ψ.comp (algebraMap (Localization.Away f) A'') t ≠ 0 :=
  (ht.map ψ).ne_zero

end Degree

end KLOS.Neron.Spec.R2.L6

end
