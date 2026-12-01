module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.PN.Defs
public import StacksFrontier.RingTheory.GradedAlgebra.Proj.HomogeneousPrimes

set_option maxSynthPendingDepth 3

/-!
# Auxiliary lemmas on homogeneous ideals and projective zero loci

Small facts used in the proof of (CD): a proper homogeneous ideal lies in the irrelevant ideal,
the projective zero locus of a sum of ideals is the intersection of zero loci, minimal primes of a
homogeneous ideal are homogeneous, and (when `V₊(J)` is nonempty) are relevant.

## Main results
* `KLOS.Bertini.Hartshorne.PN.le_irr_of_isHomogeneous` : a proper homogeneous ideal is `≤ irr`.
* `KLOS.Bertini.Hartshorne.PN.projZeroLocus_inter` : `V₊(I ⊔ I') = V₊(I) ∩ V₊(I')`.
* `KLOS.Bertini.Hartshorne.PN.isHomogeneous_of_mem_minimalPrimes` : minimal primes over a
  homogeneous ideal are homogeneous.
* `KLOS.Bertini.Hartshorne.PN.not_irr_le_of_mem_minimalPrimes` : if `V₊(J) ≠ ∅`, no minimal prime
  of `J` contains `irr`.
-/

@[expose] public noncomputable section

open Order TopologicalSpace IsLocalRing

universe u

namespace KLOS.Bertini.Hartshorne.PN

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type u} [Field K] {N : ℕ}

/-- A proper homogeneous ideal lies in the irrelevant ideal. -/
theorem le_irr_of_isHomogeneous {I : Ideal (S K N)} (hI : I.IsHomogeneous (grading K N))
    (hI1 : I ≠ ⊤) : I ≤ irr K N := by
  intro a ha
  show a ∈ HomogeneousIdeal.irrelevant (grading K N)
  rw [HomogeneousIdeal.mem_irrelevant_iff]
  by_contra h
  have h1 : GradedRing.proj (grading K N) 0 a ∈ I := hI 0 ha
  have h2 : GradedRing.proj (grading K N) 0 a ∈ grading K N 0 := SetLike.coe_mem _
  have h3 := (MvPolynomial.totalDegree_eq_zero_iff_eq_C (p := GradedRing.proj (grading K N) 0 a)).1
    (by simpa [h] using (MvPolynomial.IsHomogeneous.totalDegree h2 h))
  rw [h3] at h1
  apply hI1
  refine Ideal.eq_top_of_isUnit_mem _ h1 ?_
  refine (isUnit_iff_ne_zero.2 fun hc => h ?_).map MvPolynomial.C
  rw [h3, hc, map_zero]

theorem mem_projZeroLocus_iff {I : Ideal (S K N)} {x : Pn K N} :
    x ∈ projZeroLocus K N I ↔ I ≤ x.asHomogeneousIdeal.toIdeal :=
  ProjectiveSpectrum.mem_zeroLocus _ _ _ |>.trans SetLike.coe_subset_coe

theorem projZeroLocus_inter (I I' : Ideal (S K N)) :
    projZeroLocus K N I ∩ projZeroLocus K N I' = projZeroLocus K N (I ⊔ I') := by
  ext x
  simp only [Set.mem_inter_iff, mem_projZeroLocus_iff, sup_le_iff]

/-- Minimal primes over a homogeneous ideal are homogeneous. -/
theorem isHomogeneous_of_mem_minimalPrimes {J q : Ideal (S K N)} (hJ : J.IsHomogeneous (grading K N))
    (hq : q ∈ J.minimalPrimes) : q.IsHomogeneous (grading K N) :=
  Ideal.IsHomogeneous.isHomogeneous_of_mem_minimalPrimes _ hJ hq

/-- Minimal primes of a homogeneous ideal with a nonempty projective zero locus are relevant. -/
theorem not_irr_le_of_mem_minimalPrimes {J q : Ideal (S K N)} (hJ : J.IsHomogeneous (grading K N))
    (hne : (projZeroLocus K N J).Nonempty) (hq : q ∈ J.minimalPrimes) : ¬ irr K N ≤ q := by
  intro h
  obtain ⟨x, hx⟩ := hne
  rw [mem_projZeroLocus_iff] at hx
  have hqp : q.IsPrime := hq.1.1
  have hq1 : q ≠ ⊤ := hqp.ne_top
  have hqirr : q ≤ irr K N :=
    le_irr_of_isHomogeneous (isHomogeneous_of_mem_minimalPrimes hJ hq) hq1
  have hx1 : x.asHomogeneousIdeal.toIdeal ≤ irr K N :=
    le_irr_of_isHomogeneous x.asHomogeneousIdeal.isHomogeneous x.isPrime.ne_top
  have := hq.2 ⟨x.isPrime, hx⟩ (hx1.trans (le_antisymm hqirr h ▸ le_rfl))
  exact x.not_irrelevant_le (h.trans this)

theorem ringKrullDim_le_zero_of_projZeroLocus_empty {I : Ideal (S K N)}
    (hI : I.IsHomogeneous (grading K N)) (h : ¬ (projZeroLocus K N I).Nonempty) :
    ringKrullDim (S K N ⧸ I) ≤ 0 := by
  have : Ring.KrullDimLE 0 (S K N ⧸ I) := by
    rw [Ring.krullDimLE_zero_iff]
    intro P hP
    set p := P.comap (Ideal.Quotient.mk I) with hp
    have hpp : p.IsPrime := Ideal.comap_isPrime _ _
    have hIp : I ≤ p := by
      intro a ha
      show Ideal.Quotient.mk I a ∈ P
      rw [Ideal.Quotient.eq_zero_iff_mem.2 ha]; exact P.zero_mem
    set c := (p.homogeneousCore (grading K N)).toIdeal with hc
    have hcp : c.IsPrime := hpp.homogeneousCore
    have hcle : c ≤ p := Ideal.toIdeal_homogeneousCore_le _ _
    have hIc : I ≤ c := hI.toIdeal_homogeneousCore_eq_self ▸ Ideal.homogeneousCore_mono _ hIp
    have hirr : irr K N ≤ c := by
      by_contra hn
      exact h ⟨⟨⟨c, (p.homogeneousCore (grading K N)).isHomogeneous⟩, hcp, hn⟩, hIc⟩
    have hmax : p.IsMaximal := by
      have := (irr_isMaximal K N).eq_of_le hpp.ne_top (hirr.trans hcle)
      rw [← this]; exact irr_isMaximal K N
    have hsurj : Function.Surjective (Ideal.Quotient.mk I) := Ideal.Quotient.mk_surjective
    have := Ideal.map_eq_top_or_isMaximal_of_surjective _ hsurj hmax
    rw [hp, Ideal.map_comap_of_surjective _ hsurj] at this
    exact this.resolve_left hP.ne_top
  exact_mod_cast Ring.krullDimLE_iff.1 this

end KLOS.Bertini.Hartshorne.PN

end
