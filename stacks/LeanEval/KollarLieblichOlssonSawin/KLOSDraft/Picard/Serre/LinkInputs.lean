module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Serre.Sub
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Serre.Restrict
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Setup
public import StacksFrontier.AlgebraicGeometry.AmpleSurjectiveThickening.ObstructionVanishing
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Serre.Gen

set_option maxSynthPendingDepth 3

/-!
# Serre inputs for an arbitrary closed immersion, in the `tensorPowModule` spelling

`serre_surjective'` and `serre_generated'` are the statements used by `Linkage/Link/LiftProofs`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Stacks.Ample

universe u

namespace KLOS.Serre

variable {X : Scheme.{u}} {k : Type u} [Field k]

/-- **H1.** Surjectivity of the restriction to an arbitrary closed subscheme, for `m ≫ 0`. -/
theorem serre_surjective' (f : X ⟶ Spec (.of k)) [IsProper f] (L : X.Modules)
    [IsInvertibleModule X L] (hL : Stacks.Ample.IsAmple X L) {T : Scheme.{u}} (ι : T ⟶ X)
    [IsClosedImmersion ι] :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, Function.Surjective
      (pullbackGlobalSections ι (tensorPowModule X L m)) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hL' : Scheme.Modules.IsAmple X L := Stacks.PowerFamilyBridge.modulesIsAmple_of_isAmple X L hL
  obtain ⟨n₀, hn₀⟩ := Scheme.Modules.hasEventualTwistCohomologyVanishing_of_isAmple L f hL' _
    (Stacks.AmpleSurjectiveThickening.isCoherent_idealSheaf ι)
  refine ⟨n₀, fun m hm => ?_⟩
  have hvan := (hn₀ m 1 hm Nat.one_pos).of_iso
    (((moduleGlobalSections X).rightDerived 1).mapIso
      (Stacks.RelativeVeryAmple.tensorModulesMapIso X (Iso.refl _)
        (Stacks.PowerFamilyBridge.invertibleTensorPowerModuleIso X L (m : ℤ))).symm)
  have := Stacks.AmpleSurjectiveThickening.surjective_pullbackGlobalSection_of_isZero_h1 ι
    (tensorPowModule X L m) hvan
  intro y
  obtain ⟨s, hs⟩ := this y
  exact ⟨s, (Stacks.NonvanishingPullback.pullbackGlobalSections_eq_pullbackGlobalSection ι _ s).trans hs⟩

theorem range_eq_support_ker {T : Scheme.{u}} (ι : T ⟶ X) [IsClosedImmersion ι] :
    Set.range ι.base = (ι.ker.support : Set X) := by
  have h1 : ι = ι.toImage ≫ ι.ker.subschemeι := ι.toImage_imageι.symm
  have hs : Function.Surjective ι.toImage.base := by
    have : IsIso ι.toImage := inferInstance
    exact (ConcreteCategory.bijective_of_isIso ι.toImage.base).2
  rw [← Scheme.IdealSheafData.range_subschemeι]
  conv_lhs => rw [h1]
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, hs.range_eq, Set.image_univ]

/-- **H1'.** For `m ≫ 0`, sections of `L^m` vanishing on a closed subscheme generate off it. -/
theorem serre_generated' (f : X ⟶ Spec (.of k)) [IsProper f] (L : X.Modules)
    [IsInvertibleModule X L] (hL : Stacks.Ample.IsAmple X L) {T : Scheme.{u}} (ι : T ⟶ X)
    [IsClosedImmersion ι] :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ x : X, x ∉ Set.range ι.base →
      ∃ s : Γ(tensorPowModule X L m, ⊤),
        pullbackGlobalSections ι (tensorPowModule X L m) s = 0 ∧
          x ∈ Stacks.Ample.nonvanishingLocus _ s := by
  obtain ⟨n₀, hn₀⟩ := Stacks.SectionsVanishingOnSubscheme.exists_bound_generatesOffSupport
    k f ι.ker L hL
  refine ⟨n₀.toNat, fun m hm x hx => ?_⟩
  have hx' : x ∈ ι.ker.support.compl := by
    show x ∉ (ι.ker.support : Set X)
    rw [← range_eq_support_ker]; exact hx
  have hgen := hn₀ (m : ℤ) (by omega) x hx'
  obtain ⟨⟨s, hs⟩, hxs⟩ := Stacks.StalkwiseGeneration.exists_mem_nvOpen_of_span_eq_top
    (tensorPowModule X L (m : ℤ))
    (fun s : Stacks.SectionsVanishingOnSubscheme.vanishingSections k f ι.ker L (m : ℤ) =>
      (show Γ(tensorPowModule X L (m : ℤ), ⊤) from
        (s : Stacks.Bertini.globalSections k f (tensorPowModule X L (m : ℤ))))) x hgen
  refine ⟨s, ?_, hxs⟩
  have h1 : Stacks.SectionsVanishingOnSubscheme.restrictionMap k f ι.ker
      (tensorPowModule X L (m : ℤ)) s = 0 := hs
  have h2 : resSec ι.ker.subschemeι (tensorPowModule X L (m : ℤ)) (show Γ(tensorPowModule X L (m : ℤ), ⊤) from s) = 0 := by
    rw [← restrictionMap_apply_eq_resSec]; exact h1
  have h3 := resSec_comp_eq_zero ι.toImage ι.ker.subschemeι _ _ h2
  rw [ι.toImage_imageι] at h3
  exact (Stacks.NonvanishingPullback.pullbackGlobalSections_eq_pullbackGlobalSection ι _ s).trans h3

end KLOS.Serre

end
