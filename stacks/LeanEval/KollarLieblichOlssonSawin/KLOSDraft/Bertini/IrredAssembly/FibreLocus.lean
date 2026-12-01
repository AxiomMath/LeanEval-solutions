module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.IrredAssembly.SpreadOut

set_option maxSynthPendingDepth 3

/-!
# The fibre of the universal family over a `k`-point is the member `Z(s)`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample CategoryTheory.Limits

universe u

namespace KLOS.Bertini

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  {L : X.Modules} [IsInvertibleModule X L]
  (V : LinSys f L) [FiniteDimensional k V]

theorem isIso_spec_algebraMap_self :
    IsIso (Spec.map (CommRingCat.ofHom (algebraMap k k))) := by
  have h : Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 (Spec (.of k)) := by
    rw [Algebra.algebraMap_self]
    exact Spec.map_id _
  rw [h]
  infer_instance

instance isIso_baseChangeToX_self : IsIso ((familyOf f V).baseChangeToX k) := by
  haveI := isIso_spec_algebraMap_self (k := k)
  unfold Stacks.Bertini.FamilyDivisors.baseChangeToX
  show IsIso (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k k))))
  infer_instance

theorem baseChangeScalar_self (a : k) :
    (familyOf f V).baseChangeScalar k a =
      ((familyOf f V).baseChangeToX k).appTop (Stacks.Bertini.baseRingHom k f a) := by
  have hcond := congrArg (fun h => Scheme.Hom.appTop h ((Scheme.ΓSpecIso (.of k)).inv a))
    (pullback.condition (f := f) (g := Spec.map (CommRingCat.ofHom (algebraMap k k))))
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at hcond
  have hid : Scheme.Hom.appTop (Spec.map (CommRingCat.ofHom (algebraMap k k))) =
      𝟙 _ := by
    have h : Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 (Spec (.of k)) := by
      rw [Algebra.algebraMap_self]
      exact Spec.map_id _
    rw [h]
    exact Scheme.Hom.id_appTop
  rw [hid] at hcond
  unfold Stacks.Bertini.FamilyDivisors.baseChangeScalar Stacks.Bertini.baseRingHom
  exact hcond.symm

theorem specializedSection_coords (s : V) :
    (familyOf f V).specializedSection k (coords s) =
      pullbackGlobalSections ((familyOf f V).baseChangeToX k) L (sec s) := by
  unfold Stacks.Bertini.FamilyDivisors.specializedSection
  have hsec : sec s = ∑ i, (show Γ(X, ⊤) from Stacks.Bertini.baseRingHom k f (coords s i)) •
      (familyOf f V).sectionOf ((familyOf f V).basis i) := by
    have h2 : V.subtype s = ∑ i, coords s i • V.subtype (Module.finBasis k V i) := by
      have h3 := congrArg V.subtype ((Module.finBasis k V).sum_repr s)
      rw [map_sum] at h3
      simp only [map_smul] at h3
      exact h3.symm
    exact h2
  rw [hsec, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [AlgebraicGeometry.SectionsEqualizer.pullbackGlobalSections_smul, baseChangeScalar_self]


theorem support_specializedDivisor (s : V) :
    ((familyOf f V).specializedDivisor k (coords s)).support =
      ((familyOf f V).baseChangeToX k) ⁻¹' locus s := by
  unfold Stacks.Bertini.FamilyDivisors.specializedDivisor
  rw [specializedSection_coords]
  haveI : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L :=
    ‹IsInvertibleModule X L›
  have h1 : AlgebraicGeometry.zeroScheme ((familyOf f V).baseChange k)
      ((Scheme.Modules.pullback ((familyOf f V).baseChangeToX k)).obj (familyOf f V).L)
      (pullbackGlobalSections ((familyOf f V).baseChangeToX k) L (sec s)) =
      (zeroSchemeOfSection X L (sec s)).comap ((familyOf f V).baseChangeToX k) :=
    Stacks.Divisors.zeroScheme_pullback ((familyOf f V).baseChangeToX k) L (sec s)
  rw [h1, Scheme.IdealSheafData.support_comap]
  rfl

theorem isIrreducible_preimage_homeomorph_iff {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] (e : A ≃ₜ B) (S : Set B) :
    IsIrreducible (e ⁻¹' S) ↔ IsIrreducible S := by
  constructor
  · intro H
    have := H.image e e.continuous.continuousOn
    rwa [Set.image_preimage_eq _ e.surjective] at this
  · intro H
    have := H.image e.symm e.symm.continuous.continuousOn
    rwa [e.image_symm] at this

theorem isIrreducible_locus_iff (s : V) :
    IsIrreducible (locus s) ↔
      IrreducibleSpace ((familyOf f V).specializedDivisor k (coords s)).subscheme := by
  set sD := (familyOf f V).specializedDivisor k (coords s) with hsD
  have hrange : Set.range sD.subschemeι = ((familyOf f V).baseChangeToX k) ⁻¹' locus s := by
    rw [Scheme.IdealSheafData.range_subschemeι, hsD, support_specializedDivisor]
  haveI := isIso_baseChangeToX_self f V
  let e : ((familyOf f V).baseChange k) ≃ₜ X := Scheme.homeoOfIso (asIso ((familyOf f V).baseChangeToX k))
  have he : (e : _ → X) = (familyOf f V).baseChangeToX k := rfl
  rw [← isIrreducible_preimage_homeomorph_iff e (locus s), he, ← hrange]
  rw [isIrreducible_iff_irreducibleSpace]
  have hemb := sD.subschemeι.isClosedEmbedding.isEmbedding
  exact (hemb.toHomeomorph).irreducibleSpace_iff.symm


end KLOS.Bertini

end
