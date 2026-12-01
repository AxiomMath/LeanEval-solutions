module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.CiRestrict
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.NonCartierProof.Regular

set_option maxSynthPendingDepth 3

/-!
# Local algebra for `detects_transfer`: Krull's Hauptidealsatz on the surface
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Order IsLocalRing

universe u

namespace KLOS.Lsim.CiR

section Krull

variable {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]

theorem coheight_fromSpecStalk (x : Y) (u : Spec (Y.presheaf.stalk x)) :
    coheight (Y.fromSpecStalk x u) = coheight u := by
  let g := Y.fromSpecStalk x
  have hemb : Topology.IsEmbedding g := g.isEmbedding
  have hmono : StrictMono g := by
    intro u v huv
    refine lt_of_le_not_ge (huv.le.map g.continuous) fun h ↦ huv.not_ge ?_
    exact hemb.isInducing.specializes_iff.mp h
  refine ((Order.coheight_eq_of_strictMono g hmono ?_) u).symm
  intro u v huv
  have hgu : g u ⤳ x := by
    have : g u ∈ Set.range g := ⟨u, rfl⟩
    rwa [Scheme.range_fromSpecStalk] at this
  have hv : v ⤳ g u := huv.le
  have hv' : v ⤳ x := Specializes.trans hv hgu
  have : v ∈ Set.range g := by rwa [Scheme.range_fromSpecStalk]
  obtain ⟨w, rfl⟩ := this
  refine ⟨w, lt_of_le_not_ge ?_ fun h ↦ huv.not_ge (h.map g.continuous), rfl⟩
  exact hemb.isInducing.specializes_iff.mp huv.le

theorem exists_codimOne_of_height_one {x : Y} (P : Ideal (Y.presheaf.stalk x)) [P.IsPrime]
    (hP : P.height = 1) :
    ∃ (y : Y) (h : y ⤳ x), coheight y = 1 ∧ KLOS.NCP.qid h = P := by
  let p : Spec (Y.presheaf.stalk x) := ⟨P, inferInstance⟩
  have hy : Y.fromSpecStalk x p ⤳ x := by
    have : Y.fromSpecStalk x p ∈ Set.range (Y.fromSpecStalk x) := ⟨p, rfl⟩
    rwa [Scheme.range_fromSpecStalk] at this
  refine ⟨Y.fromSpecStalk x p, hy, ?_, ?_⟩
  · rw [coheight_fromSpecStalk, ← idealHeight_eq_coheight]
    exact hP
  · have h2 : KLOS.NCP.pt hy = p :=
      (Y.fromSpecStalk x).isEmbedding.injective (KLOS.NCP.fromSpecStalk_pt hy)
    rw [← KLOS.NCP.pt_asIdeal, h2]

/-- **Krull's Hauptidealsatz in a stalk**: a nonzero nonunit `a` of the stalk of an integral
locally noetherian scheme at `x` lies in the prime of a codimension-one generization of `x`. -/
theorem exists_codimOne_of_nonunit {x : Y} {a : Y.presheaf.stalk x} (ha : a ≠ 0)
    (hna : ¬ IsUnit a) :
    ∃ (y : Y) (h : y ⤳ x), coheight y = 1 ∧ ¬ IsUnit (KLOS.NCP.phi h a) := by
  haveI : IsDomain (Y.presheaf.stalk x) := inferInstance
  have hle : Ideal.span {a} ≤ maximalIdeal (Y.presheaf.stalk x) := by
    rw [Ideal.span_le, Set.singleton_subset_iff]; exact hna
  obtain ⟨P, hP, -⟩ := Ideal.exists_minimalPrimes_le hle
  haveI : P.IsPrime := hP.1.1
  have h1 : P.height ≤ 1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ P hP
  have haP : a ∈ P := hP.1.2 (Ideal.subset_span rfl)
  have h0 : P.height ≠ 0 := by
    intro h0
    rw [Ideal.height_eq_zero_iff] at h0
    have : P ≤ ⊥ := h0.2 (y := ⊥) ⟨(inferInstance : (⊥ : Ideal (Y.presheaf.stalk x)).IsPrime), le_rfl⟩ bot_le
    exact ha (by simpa using this haP)
  have h2 : P.height = 1 := le_antisymm h1 (ENat.one_le_iff_ne_zero.2 h0)
  obtain ⟨y, hy, hcy, hq⟩ := exists_codimOne_of_height_one P h2
  refine ⟨y, hy, hcy, ?_⟩
  rw [KLOS.NCP.isUnit_phi_iff, hq]
  exact not_not.2 haP

end Krull

end KLOS.Lsim.CiR

end
