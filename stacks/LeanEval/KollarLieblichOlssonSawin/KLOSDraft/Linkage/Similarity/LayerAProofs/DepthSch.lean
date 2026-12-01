module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.LayerAProofs.DepthAlg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.Defs
public import StacksFrontier.AlgebraicGeometry.Properties.Regular

set_option maxSynthPendingDepth 3

/-!
# Scheme-level local lemma and Noetherian induction for `finite_notDepthOK`

* `exists_open_two_le_depth`: if the stalk at `w` has positive depth then on a neighbourhood of
  `w` every proper specialization `y` of `w` has stalk depth `≥ 2`.
* `exists_open_depthOK`: in general, on a neighbourhood of `w` every proper specialization of `w`
  satisfies `DepthOK` (using openness of the regular locus at the points with depth `0`).
* `finite_notDepthOK_of_isOpen_regularLocus`: Noetherian induction on closed subsets.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace IsLocalRing

universe u

namespace KLOS.Lsim

variable {Y : Scheme.{u}}

/-- Depth of a stalk computed on an affine chart. -/
theorem depth_stalk_eq {U : Y.Opens} (hU : IsAffineOpen U) (y : U) :
    Module.depth (Y.presheaf.stalk y) (maximalIdeal (Y.presheaf.stalk y))
        (Y.presheaf.stalk y) =
      Module.depth (Localization.AtPrime (hU.primeIdealOf y).asIdeal)
        (maximalIdeal (Localization.AtPrime (hU.primeIdealOf y).asIdeal))
        (Localization.AtPrime (hU.primeIdealOf y).asIdeal) := by
  haveI := hU.isLocalization_stalk y
  exact (Module.depth_self_eq_of_ringEquiv
    (IsLocalization.algEquiv (hU.primeIdealOf y).asIdeal.primeCompl
      (Localization.AtPrime (hU.primeIdealOf y).asIdeal) (Y.presheaf.stalk y)).toRingEquiv).symm

/-- `DepthOK` follows from depth `≥ 2`. -/
theorem depthOK_of_two_le_depth {y : Y}
    (h : (2 : ℕ∞) ≤ Module.depth (Y.presheaf.stalk y) (maximalIdeal (Y.presheaf.stalk y))
      (Y.presheaf.stalk y)) : DepthOK Y y := by
  unfold DepthOK
  exact (min_le_left _ _).trans (WithBot.coe_le_coe.2 h)

/-- Regular points satisfy `DepthOK`. -/
theorem depthOK_of_isRegularLocalRing {y : Y} (h : IsRegularLocalRing (Y.presheaf.stalk y)) :
    DepthOK Y y := by
  unfold DepthOK
  have := (IsRegularLocalRing.isRegular_and_isRegularLocalRing_quotient_and_isMaximalCohenMacaulay
    (Y.presheaf.stalk y)).2
  rw [← this]
  exact min_le_right _ _

/-- **Local lemma, positive depth.** -/
theorem exists_open_two_le_depth [IsLocallyNoetherian Y] (w : Y)
    (hw : 1 ≤ Module.depth (Y.presheaf.stalk w) (maximalIdeal (Y.presheaf.stalk w))
      (Y.presheaf.stalk w)) :
    ∃ V : Set Y, IsOpen V ∧ w ∈ V ∧ ∀ y ∈ V, w ⤳ y → y ≠ w →
      2 ≤ Module.depth (Y.presheaf.stalk y) (maximalIdeal (Y.presheaf.stalk y))
        (Y.presheaf.stalk y) := by
  obtain ⟨-, ⟨U, hU, rfl⟩, hwU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ w) isOpen_univ
  haveI : IsNoetherianRing Γ(Y, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  set p : PrimeSpectrum Γ(Y, U) := hU.primeIdealOf ⟨w, hwU⟩ with hp
  rw [depth_stalk_eq hU ⟨w, hwU⟩] at hw
  obtain ⟨s, hsp, hs⟩ := DepthAlg.exists_notMem_two_le_depth p.asIdeal hw
  haveI := hU.isOpenImmersion_fromSpec
  refine ⟨hU.fromSpec '' (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum Γ(Y, U))),
    hU.fromSpec.isOpenEmbedding.isOpenMap _ (PrimeSpectrum.basicOpen s).2,
    ⟨p, hsp, hU.fromSpec_primeIdealOf ⟨w, hwU⟩⟩, ?_⟩
  rintro y ⟨(q : PrimeSpectrum Γ(Y, U)), hsq, rfl⟩ hwy hne
  have hyU : hU.fromSpec q ∈ U := by
    have : hU.fromSpec q ∈ Set.range hU.fromSpec := ⟨q, rfl⟩
    rwa [hU.range_fromSpec] at this
  have hq : hU.primeIdealOf ⟨hU.fromSpec q, hyU⟩ = q :=
    hU.fromSpec.isOpenEmbedding.injective (hU.fromSpec_primeIdealOf ⟨hU.fromSpec q, hyU⟩)
  have hpq : p ≤ q := by
    rw [PrimeSpectrum.le_iff_specializes]
    have : hU.fromSpec p ⤳ hU.fromSpec q := by
      have e : hU.fromSpec p = w := hU.fromSpec_primeIdealOf ⟨w, hwU⟩
      rw [e]; exact hwy
    exact (hU.fromSpec.isOpenEmbedding.isInducing.specializes_iff).1 this
  have hpq' : p.asIdeal < q.asIdeal := by
    refine lt_of_le_of_ne hpq fun h => hne ?_
    have : p = q := PrimeSpectrum.ext h
    rw [← this, hp, hU.fromSpec_primeIdealOf]
  haveI := q.isPrime
  have := hs q.asIdeal hpq' hsq
  rw [depth_stalk_eq hU ⟨hU.fromSpec q, hyU⟩, hq]
  exact this

/-- A reduced Noetherian local ring of depth zero is a field. -/
theorem maximalIdeal_eq_bot_of_not_one_le_depth {R : Type u} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] [IsReduced R]
    (h : ¬ 1 ≤ Module.depth R (maximalIdeal R) R) : maximalIdeal R = ⊥ := by
  rw [Module.one_le_depth_iff_exists_isSMulRegular,
    Ideal.exists_mem_isSMulRegular_iff_forall_associatedPrimes_not_le _ _
      (associatedPrimes.finite _ _)] at h
  push Not at h
  obtain ⟨q, hq, hle⟩ := h
  have hqm : q = maximalIdeal R := le_antisymm (le_maximalIdeal hq.isPrime.ne_top) hle
  obtain ⟨hprime, x, hx⟩ := hq
  have hmem : ∀ y : R, y ∈ maximalIdeal R → y * x = 0 := by
    intro y hy
    rw [← hqm, hx, Ideal.mem_radical_iff] at hy
    obtain ⟨n, hn⟩ := hy
    rw [Submodule.mem_colon_singleton, smul_eq_mul, Submodule.mem_bot] at hn
    refine IsReduced.eq_zero (y * x) ⟨n + 1, ?_⟩
    calc (y * x) ^ (n + 1) = y * (y ^ n * x) * x ^ n := by ring
      _ = 0 := by rw [hn]; ring
  have hxm : x ∉ maximalIdeal R := by
    intro hxm
    have hx0 : x = 0 := IsReduced.eq_zero x ⟨2, by rw [pow_two]; exact hmem x hxm⟩
    have h1 : (1 : R) ∈ q := by
      rw [hx]
      exact Ideal.le_radical (by simp [hx0, Submodule.mem_colon_singleton])
    exact hprime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  refine eq_bot_iff.2 fun y hy => ?_
  have hu : IsUnit x := by simpa using hxm
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have := hmem y hy
  calc y = y * (x * v) := by rw [hv, mul_one]
    _ = 0 := by rw [← mul_assoc, this, zero_mul]
  

/-- **Local lemma.** Given openness of the regular locus, every point `w` has an open
neighbourhood on which all proper specializations of `w` satisfy `DepthOK`. -/
theorem exists_open_depthOK [IsLocallyNoetherian Y] [IsReduced Y]
    (hopen : IsOpen (regularLocus Y)) (w : Y) :
    ∃ V : Set Y, IsOpen V ∧ w ∈ V ∧ ∀ y ∈ V, w ⤳ y → y ≠ w → DepthOK Y y := by
  by_cases h : 1 ≤ Module.depth (Y.presheaf.stalk w) (maximalIdeal (Y.presheaf.stalk w))
      (Y.presheaf.stalk w)
  · obtain ⟨V, hV, hwV, hVy⟩ := exists_open_two_le_depth w h
    exact ⟨V, hV, hwV, fun y hy hwy hne => depthOK_of_two_le_depth (hVy y hy hwy hne)⟩
  · have hm := maximalIdeal_eq_bot_of_not_one_le_depth h
    have hreg : IsRegularLocalRing (Y.presheaf.stalk w) := by
      apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
      rw [hm]
      simpa using ringKrullDim_nonneg_of_nontrivial (R := Y.presheaf.stalk w)
    exact ⟨regularLocus Y, hopen, hreg, fun y hy _ _ => depthOK_of_isRegularLocalRing hy⟩

/-- **Noetherian induction.** If every point has an open neighbourhood on which its proper
specializations satisfy `DepthOK`, then the set of points where `DepthOK` fails is finite. -/
theorem finite_notDepthOK_of_local [NoetherianSpace Y]
    (hloc : ∀ w : Y, ∃ V : Set Y, IsOpen V ∧ w ∈ V ∧ ∀ y ∈ V, w ⤳ y → y ≠ w → DepthOK Y y) :
    {y | ¬ DepthOK Y y}.Finite := by
  classical
  haveI : WellFoundedLT (Closeds Y) := inferInstance
  set T : Set Y := {y | ¬ DepthOK Y y} with hT
  have key : ∀ Z : Closeds Y, (T ∩ (Z : Set Y)).Finite := by
    intro Z
    induction Z using WellFoundedLT.induction with
    | _ Z ih =>
      obtain ⟨S, hSfin, hSc, hSi, hZS⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible Z.isClosed
      by_cases hZ : ∃ t ∈ S, t = (Z : Set Y)
      · obtain ⟨t, htS, htZ⟩ := hZ
        have hirr : IsIrreducible (Z : Set Y) := htZ ▸ hSi t htS
        obtain ⟨w, hgen⟩ := QuasiSober.sober hirr Z.isClosed
        have hwZ : w ∈ (Z : Set Y) := hgen.mem
        obtain ⟨V, hV, hwV, hVy⟩ := hloc w
        let Z' : Closeds Y := ⟨(Z : Set Y) ∩ Vᶜ, Z.isClosed.inter hV.isClosed_compl⟩
        have hlt : Z' < Z := by
          refine lt_of_le_of_ne (fun x hx => hx.1) fun h => ?_
          have : w ∈ Z' := h ▸ hwZ
          exact this.2 hwV
        refine ((ih Z' hlt).union (Set.finite_singleton w)).subset ?_
        rintro y ⟨hyT, hyZ⟩
        by_cases hyV : y ∈ V
        · right
          by_contra hne
          have hwy : w ⤳ y := hgen.specializes hyZ
          exact hyT (hVy y hyV hwy hne)
        · left
          exact ⟨hyT, hyZ, hyV⟩
      · push Not at hZ
        have hsub : T ∩ (Z : Set Y) ⊆ ⋃ t ∈ S, (T ∩ t) := by
          rintro y ⟨hyT, hyZ⟩
          rw [hZS] at hyZ
          obtain ⟨t, htS, hyt⟩ := hyZ
          exact Set.mem_biUnion htS ⟨hyT, hyt⟩
        refine (hSfin.biUnion fun t htS => ?_).subset hsub
        let Zt : Closeds Y := ⟨t, hSc t htS⟩
        have hlt : Zt < Z := by
          refine lt_of_le_of_ne ?_ fun h => hZ t htS (congrArg (fun W : Closeds Y => (W : Set Y)) h)
          intro x hx
          show x ∈ (Z : Set Y)
          rw [hZS]; exact ⟨t, htS, hx⟩
        exact ih Zt hlt
  simpa using key ⊤


end KLOS.Lsim

end
