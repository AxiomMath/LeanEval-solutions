module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LinkProofs.SecAPI
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.LayerA
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Gen.PullbackTpow
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.ConstantFieldBase
public import StacksFrontier.AlgebraicGeometry.NonvanishingPullback.GlobalSections

set_option maxSynthPendingDepth 3

/-!
# The single-orbit statement along a closed irreducible `Y` (from L-sim 8.3.7 (1))

Two sections `s₁, s₂ ∈ Γ(X, L^m)` with `Z(sᵢ) ∩ Y = H ∩ Y` (with `Y ∩ H` irreducible, proper in `Y`,
and disjoint from `Σ(Y)`) restrict to `Y` as `Γ(Y, 𝒪)ˣ`-multiples of each other.  This is
`KLOS.assocSec_of_mem_gammaEq` transported along `KLOS.Gen.toTpow`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample

universe u

namespace KLOS.Link.LP

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
  {f : X ⟶ Spec (.of k)} (L : X.Modules) [IsInvertibleModule X L]

theorem zeroSetOf_toTpow_eq [IsProper f] [LocallyOfFiniteType f] (Y : Set X)
    (hY : IsClosed Y) (H : CodimOne X) (m : ℕ) (s : Γ(tensorPowModule X L (m : ℤ), ⊤))
    (hs : zeroSet L s ∩ Y = PD H ∩ Y) :
    zeroSetOf (KLOS.tpow (redSub Y) ((Scheme.Modules.pullback (redSubι Y)).obj L) m)
      (KLOS.Gen.toTpow (redSubι Y) L m (pullbackGlobalSections (redSubι Y) _ s)) =
      redSubι Y ⁻¹' PD H := by
  have hrange : Set.range (redSubι Y) = Y := range_redSubι hY
  set ι := redSubι Y with hι
  set B : Set (redSub Y) := ι ⁻¹' PD H with hB
  unfold zeroSetOf
  rw [KLOS.Gen.nonvanishingLocus_toTpow]
  rw [← Stacks.NonvanishingPullback.preimage_nonvanishingLocus_pullbackGlobalSections]
  ext y
  have hyY : ι.base y ∈ Y := hrange.subset ⟨y, rfl⟩
  have := Set.ext_iff.1 hs (ι.base y)
  simp only [Set.mem_inter_iff, zeroSet, Set.mem_compl_iff] at this
  simp only [hB, Set.mem_compl_iff, Set.mem_preimage, Set.mem_inter_iff, hyY, and_true] at this ⊢
  exact this

theorem exists_unit_smul_of_zeroSet_eq [IsProper f] [LocallyOfFiniteType f] (Y : Set X)
    (hY : IsClosed Y) (H : CodimOne X) (hirr : IsIrreducible (Y ∩ PD H)) (hne : ¬ Y ⊆ PD H)
    (hSig : Disjoint (PD H) (redSubι Y '' Sigma (redSub Y))) (m : ℕ) (hm : 1 ≤ m)
    (s₁ s₂ : Γ(tensorPowModule X L (m : ℤ), ⊤)) (h₁ : zeroSet L s₁ ∩ Y = PD H ∩ Y)
    (h₂ : zeroSet L s₂ ∩ Y = PD H ∩ Y) :
    ∃ v : Γ(redSub Y, ⊤)ˣ, pullbackGlobalSections (redSubι Y) _ s₂ =
      (v : Γ(redSub Y, ⊤)) • pullbackGlobalSections (redSubι Y) _ s₁ := by
  classical
  haveI : IsProper (redSubι Y ≫ f) := inferInstance
  haveI : LocallyOfFiniteType (redSubι Y ≫ f) := inferInstance
  have hrange : Set.range (redSubι Y) = Y := range_redSubι hY
  set ι := redSubι Y with hι
  set B : Set (redSub Y) := ι ⁻¹' PD H with hB
  have hBclosed : IsClosed B := (isClosed_closure).preimage ι.continuous
  have hpre : ∀ s : Γ(tensorPowModule X L (m : ℤ), ⊤), zeroSet L s ∩ Y = PD H ∩ Y →
      zeroSetOf (KLOS.tpow (redSub Y) ((Scheme.Modules.pullback ι).obj L) m)
        (KLOS.Gen.toTpow ι L m (pullbackGlobalSections ι _ s)) = B :=
    fun s hs => zeroSetOf_toTpow_eq (f := f) L Y hY H m s hs
  have himg : ι.base '' B = Y ∩ PD H := by
    rw [hB, Set.image_preimage_eq_inter_range, hrange, Set.inter_comm]
  have hirrB : IsIrreducible B := by
    have hemb : Topology.IsInducing ι.base := ι.isClosedEmbedding.isInducing
    have hI : IsIrreducible (ι.base '' B) := himg ▸ hirr
    refine ⟨hI.nonempty.of_image, ?_⟩
    intro u v hu hv ⟨a, haB, hau⟩ ⟨b, hbB, hbv⟩
    obtain ⟨u', hu', rfl⟩ := hemb.isOpen_iff.1 hu
    obtain ⟨v', hv', rfl⟩ := hemb.isOpen_iff.1 hv
    obtain ⟨_, ⟨c, hcB, rfl⟩, hcu, hcv⟩ :=
      hI.2 u' v' hu' hv' ⟨_, ⟨a, haB, rfl⟩, hau⟩ ⟨_, ⟨b, hbB, rfl⟩, hbv⟩
    exact ⟨c, hcB, hcu, hcv⟩
  have hneB : B ≠ Set.univ := by
    intro h
    apply hne
    intro y hy
    have : y ∈ Set.range ι := hrange.symm.subset hy
    obtain ⟨z, rfl⟩ := this
    have hz : z ∈ B := by rw [h]; trivial
    exact hz
  have hSigB : Disjoint B (Sigma (redSub Y)) := by
    rw [Set.disjoint_left]
    intro y hyB hyS
    exact Set.disjoint_left.1 hSig hyB ⟨y, hyS, rfl⟩
  obtain ⟨u, hu⟩ := assocSec_of_mem_gammaEq (L := (Scheme.Modules.pullback ι).obj L)
    (redSubι Y ≫ f) B hBclosed hirrB hneB hSigB m hm (hpre s₁ h₁) (hpre s₂ h₂)
  exact ⟨u, KLOS.Gen.toTpow_injective ι L m (by rw [hu, KLOS.Gen.toTpow_smul])⟩

/-- A unit global function, as a section of `𝒪_X`, vanishes nowhere. -/
theorem mem_nonvanishingLocus_unitModule_of_isUnit' {Y : Scheme.{u}}
    (c : Γ(Stacks.Ample.unitModule Y, ⊤)) (hc : IsUnit (show Γ(Y, ⊤) from c)) (y : Y) :
    y ∈ Stacks.Ample.nonvanishingLocus (Stacks.Ample.unitModule Y) c := by
  intro h
  have hm := Stacks.Ample.mem_maximalIdeal_of_mem_maximalSmul Y y h
  rw [Stacks.Ample.unitStalkFun_Γgerm] at hm
  exact (IsLocalRing.mem_maximalIdeal _).1 hm (hc.map _)

/-- The `m = 0` case: sections of `𝒪` on the proper integral `Y` vanishing at a point are `0`
(`Γ(Y, 𝒪)` is a field), hence both pullbacks have the same image in `𝒪_Y`. -/
theorem exists_unit_smul_zero [IsProper f] [LocallyOfFiniteType f] (Y : Set X)
    (hY : IsClosed Y) (hYirr : IsIrreducible Y) (H : CodimOne X)
    (hirr : IsIrreducible (Y ∩ PD H))
    (s₁ s₂ : Γ(tensorPowModule X L ((0 : ℕ) : ℤ), ⊤)) (h₁ : zeroSet L s₁ ∩ Y = PD H ∩ Y)
    (h₂ : zeroSet L s₂ ∩ Y = PD H ∩ Y) :
    ∃ v : Γ(redSub Y, ⊤)ˣ, pullbackGlobalSections (redSubι Y) _ s₂ =
      (v : Γ(redSub Y, ⊤)) • pullbackGlobalSections (redSubι Y) _ s₁ := by
  classical
  haveI : IsIntegral (redSub Y) := redSub_isIntegral ⟨hY, hYirr⟩
  haveI : IsProper (redSubι Y ≫ f) := inferInstance
  have hF : IsField Γ(redSub Y, ⊤) := KLOS.constantField.isField (redSubι Y ≫ f)
  set ι := redSubι Y with hι
  let E : KLOS.tpow (redSub Y) ((Scheme.Modules.pullback ι).obj L) 0 ≅
      Stacks.Ample.unitModule (redSub Y) :=
    KLOS.Gen.tpowIso ((Scheme.Modules.pullback ι).obj L) 0 ≪≫
      Stacks.Ample.tensorPowModuleZeroIso (redSub Y) ((Scheme.Modules.pullback ι).obj L)
  obtain ⟨y, hyY, hyH⟩ := hirr.nonempty
  have hrange : Set.range ι = Y := range_redSubι hY
  obtain ⟨z, rfl⟩ : y ∈ Set.range ι := hrange.symm.subset hyY
  have key : ∀ s : Γ(tensorPowModule X L ((0 : ℕ) : ℤ), ⊤), zeroSet L s ∩ Y = PD H ∩ Y →
      E.hom.app ⊤ (KLOS.Gen.toTpow ι L 0 (pullbackGlobalSections ι _ s)) = 0 := by
    intro s hs
    by_contra hr
    set r := E.hom.app ⊤ (KLOS.Gen.toTpow ι L 0 (pullbackGlobalSections ι _ s)) with hrdef
    have hu : IsUnit (show Γ(redSub Y, ⊤) from r) := by
      obtain ⟨b, hb⟩ := hF.mul_inv_cancel (show (show Γ(redSub Y, ⊤) from r) ≠ 0 from hr)
      exact ⟨⟨_, b, hb, (mul_comm _ _).trans hb⟩, rfl⟩
    have h1 := mem_nonvanishingLocus_unitModule_of_isUnit' r hu z
    rw [hrdef, nonvanishingLocus_congr E] at h1
    have h2 : z ∈ zeroSetOf (KLOS.tpow (redSub Y) ((Scheme.Modules.pullback ι).obj L) 0)
        (KLOS.Gen.toTpow ι L 0 (pullbackGlobalSections ι _ s)) := by
      rw [zeroSetOf_toTpow_eq (f := f) L Y hY H 0 s hs]; exact hyH
    exact h2 h1
  refine ⟨1, ?_⟩
  have := (key s₂ h₂).trans (key s₁ h₁).symm
  have h3 : KLOS.Gen.toTpow ι L 0 (pullbackGlobalSections ι _ s₂) =
      KLOS.Gen.toTpow ι L 0 (pullbackGlobalSections ι _ s₁) := by
    have h4 := congrArg (fun w => E.inv.app ⊤ w) this
    simpa only [KLOS.Gen.app_hom_inv_id_top] using h4
  rw [Units.val_one, one_smul]
  exact KLOS.Gen.toTpow_injective ι L 0 h3

end KLOS.Link.LP

end
