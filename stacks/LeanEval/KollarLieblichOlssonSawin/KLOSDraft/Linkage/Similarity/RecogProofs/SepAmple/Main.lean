module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.SepAmple.QF
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.SepAmple.Fibre
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.SepAmple.Gen
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.SepAmple.Finite
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.SepAmple.BaseFree
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.ZeroLocus
public import StacksFrontier.AlgebraicGeometry.AmplePowers.TensorPowerAmple
public import StacksFrontier.AlgebraicGeometry.TwistPullbackRatio.Comparison

set_option maxSynthPendingDepth 3

/-!
# Ampleness from separation of closed points by sections (EXTERNAL node, proved)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.Ample Stacks.AmpleProjectiveImmersion

universe u

namespace KLOS.Lsim

variable {X : Scheme.{u}} {k : Type u} [Field k]

theorem nv_eq_preimage {Y : Scheme.{u}} {n : ℕ} (g : Y ⟶ projectiveSpaceAtUniverse.{u} n)
    (M : Y.Modules) [IsInvertibleModule Y M]
    (α : (Scheme.Modules.pullback g).obj (twistingSheafAtUniverse.{u} n) ⟶ M) [IsIso α]
    (i : Fin (n + 1)) (c : Γ(M, ⊤))
    (hc : (Scheme.Modules.Hom.app α ⊤) (Stacks.TwistPullbackPinned.pullbackCoordSection g i) = c) :
    nonvanishingLocus M c = g.base ⁻¹' nonvanishingLocus (twistingSheafAtUniverse.{u} n)
      (Stacks.TwistPullbackPinned.coordGlobalSection n i) := by
  have e := Stacks.Ample.nonvanishingLocus_congr (asIso α)
    (Stacks.TwistPullbackPinned.pullbackCoordSection g i)
  have e2 : (asIso α).hom.app ⊤ (Stacks.TwistPullbackPinned.pullbackCoordSection g i) = c := hc
  rw [e2] at e
  rw [e]
  exact KLOS.Link.Lift.nonvanishingLocus_pullbackGlobalSections g _ _

/-- **Ampleness from separation** (Stacks-language form). -/
theorem isAmple_of_separation [IsIntegral X] (f : X ⟶ Spec (.of k)) [IsProper f]
    [IsLocallyNoetherian X] (L : X.Modules) [IsInvertibleModule X L]
    (hq : ∀ p : X, IsClosed ({p} : Set X) → ∃ q : X, IsClosed ({q} : Set X) ∧ q ≠ p)
    (hsep : ∀ a b : X, IsClosed ({a} : Set X) → IsClosed ({b} : Set X) → a ≠ b →
      ∃ (m : ℕ) (s : Γ(tensorPowModule X L m, ⊤)), 0 < m ∧ a ∈ nonvanishingLocus _ s ∧
        b ∉ nonvanishingLocus _ s) :
    IsAmple X L := by
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  haveI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  haveI : TopologicalSpace.NoetherianSpace X := by
    haveI : IsNoetherian X := isNoetherian_of_isProper_of_locallyOfFiniteType k f
    infer_instance
  haveI : Nonempty X := inferInstance
  have h1 : ∀ p : X, IsClosed ({p} : Set X) → ∃ (m : ℕ) (s : Γ(tensorPowModule X L m, ⊤)),
      0 < m ∧ p ∈ nonvanishingLocus _ s := fun p hp => by
    obtain ⟨q, hqc, hqp⟩ := hq p hp
    obtain ⟨m, s, hm, hps, -⟩ := hsep p q hp hqc hqp.symm
    exact ⟨m, s, hm, hps⟩
  obtain ⟨m₀, hm₀, hbpf⟩ := exists_bpf_degree L h1
  obtain ⟨r, t, ht⟩ := exists_generating_family f (tensorPowModule X L m₀) hbpf
  obtain ⟨p, hp, α, hα, hαc⟩ :=
    Stacks.TwistPullbackPinned.exists_hom_over_and_iso_pullback_twistingSheafAtUniverse
      t ht (S := Spec (.of k)) f
  haveI : IsIso α := hα
  have hp' : p ≫ (projectiveSpaceOver r (Spec (.of k)) ↘ Spec (.of k)) = f := hp
  haveI hpproper : IsProper p := by
    haveI : IsProper (p ≫ (projectiveSpaceOver r (Spec (.of k)) ↘ Spec (.of k))) := by
      rw [hp']; infer_instance
    exact IsProper.of_comp p (projectiveSpaceOver r (Spec (.of k)) ↘ Spec (.of k))
  haveI hplft : LocallyOfFiniteType p := by
    haveI : LocallyOfFiniteType (p ≫ (projectiveSpaceOver r (Spec (.of k)) ↘ Spec (.of k))) := by
      rw [hp']; infer_instance
    exact locallyOfFiniteType_of_comp p (projectiveSpaceOver r (Spec (.of k)) ↘ Spec (.of k))
  have hnv : ∀ i, nonvanishingLocus _ (t i) =
      (p ≫ projectiveSpaceOver.toIntegralAtUniverse r (Spec (.of k))).base ⁻¹'
      nonvanishingLocus (twistingSheafAtUniverse.{u} r)
        (Stacks.TwistPullbackPinned.coordGlobalSection r i) := fun i =>
    nv_eq_preimage (p ≫ projectiveSpaceOver.toIntegralAtUniverse r (Spec (.of k))) _ α i (t i) (hαc i)
  have hqf : LocallyQuasiFinite p := by
    refine locallyQuasiFinite_of_closed_fibres p fun x hx z hz => ?_
    obtain ⟨i, hi⟩ := Stacks.ProjectiveFromSections.exists_mem_nvCover_of_generatesStalks t ht x
    have hclosed : IsClosed (p.base '' {x}) := p.isClosedMap _ hx
    rw [Set.image_singleton] at hclosed
    have hFc : IsClosed (p.base ⁻¹' {p.base x}) := hclosed.preimage p.base.hom.continuous
    refine points_closed_in_fibre f L hm₀ t (p.base ⁻¹' {p.base x}) hFc i ?_ ?_ z hz
    · intro w hw
      have hw' : p.base w = p.base x := hw
      have hxi : x ∈ nonvanishingLocus _ (t i) := hi
      rw [hnv i] at hxi ⊢
      rw [Set.mem_preimage] at hxi ⊢
      have : (p ≫ projectiveSpaceOver.toIntegralAtUniverse r (Spec (.of k))).base w =
          (p ≫ projectiveSpaceOver.toIntegralAtUniverse r (Spec (.of k))).base x := by
        simp only [Scheme.Hom.comp_base, TopCat.comp_app, hw']
      rw [this]; exact hxi
    · exact hsep
  have hl : liftOver f (p ≫ projectiveSpaceOver.toIntegralAtUniverse r (Spec (.of k))) = p :=
    liftOver_eq f p hp'
  let e : (Scheme.Modules.pullback p).obj (projectiveSpaceTwistingSheaf r (Spec (.of k))) ≅
      tensorPowModule X L m₀ :=
    ((Scheme.Modules.pullbackCongr hl).app (projectiveSpaceTwistingSheaf r (Spec (.of k)))).symm ≪≫
      liftOverTwistIso f (p ≫ projectiveSpaceOver.toIntegralAtUniverse r (Spec (.of k))) ≪≫ asIso α
  have hM := isAmple_of_quasiFinite f p hp' (tensorPowModule X L m₀) e hqf
  exact (Stacks.AmplePowers.isAmple_tensorPowModule_iff L m₀ hm₀).2 ((Stacks.AmpleBridge.isAmple_iff_isAmple X _).2 hM)

end KLOS.Lsim

end
