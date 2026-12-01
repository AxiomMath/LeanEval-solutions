module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.PN.CDAux
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.PN.ConeDim
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.PN.MinPr
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import StacksFrontier.RingTheory.AdicCompletion.Flat

set_option maxSynthPendingDepth 3

/-!
# Closed subsets of the completed cone

For ideals `J ≤ I` of `S`, we study the closed subset `V(I B_J) ⊆ Spec B_J` of the completed cone
`B_J = Ŝ / JŜ`: its dimension equals `dim S/I`, the contraction of extended primes inside `irr`
is the identity (via faithful flatness of `S_irr → Ŝ`), and the irreducible components of
`Spec B_J` are the `V(qB_J)` for the relevant minimal primes `q`.  These are the cone-side inputs
of (CD), see `CD.lean`.

## Main results
* `KLOS.Bertini.Hartshorne.PN.coneIdealB`, `coneZeroLocus` : the ideal `I B_J` and its zero locus.
* `KLOS.Bertini.Hartshorne.PN.topologicalKrullDim_coneZeroLocus` : dimension of `V(I B_J)`.
* `KLOS.Bertini.Hartshorne.PN.faithfullyFlat_Sloc_Shat` : `S_irr → Ŝ` is faithfully flat.
* `KLOS.Bertini.Hartshorne.PN.comap_map_toShat` : `qŜ ∩ S = q` for primes `q ≤ irr`.
* `KLOS.Bertini.Hartshorne.PN.irreducibleComponents_cone` : irreducible components of `Spec B_J`.
* `KLOS.Bertini.Hartshorne.PN.coneZeroLocus_injOn` : injectivity of `q ↦ V(qB_J)` on relevant
  minimal primes.
-/

@[expose] public noncomputable section

open Order TopologicalSpace IsLocalRing

universe u

namespace KLOS.Bertini.Hartshorne.PN

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type u} [Field K] {N : ℕ}

/-- The ideal `I B_J` of the completed cone `B_J`, for `I` an ideal of `S`. -/
def coneIdealB (J I : Ideal (S K N)) : Ideal (coneRing K N J) :=
  (I.map (toShat K N)).map (Ideal.Quotient.mk (J.map (toShat K N)))

/-- The closed subset `V(I B_J)` of `Spec B_J`. -/
def coneZeroLocus (J I : Ideal (S K N)) : Set (PrimeSpectrum (coneRing K N J)) :=
  PrimeSpectrum.zeroLocus (coneIdealB J I : Set (coneRing K N J))

theorem coneIdealB_sup (J I I' : Ideal (S K N)) :
    coneIdealB J (I ⊔ I') = coneIdealB J I ⊔ coneIdealB J I' := by
  simp only [coneIdealB, Ideal.map_sup]

theorem coneZeroLocus_inter (J I I' : Ideal (S K N)) :
    coneZeroLocus J I ∩ coneZeroLocus J I' = coneZeroLocus J (I ⊔ I') := by
  ext x
  simp only [coneZeroLocus, coneIdealB_sup, Set.mem_inter_iff, PrimeSpectrum.mem_zeroLocus,
    SetLike.coe_subset_coe, sup_le_iff]

theorem ringKrullDim_quot_coneIdealB {J I : Ideal (S K N)} (hJI : J ≤ I) :
    ringKrullDim (coneRing K N J ⧸ coneIdealB J I) = ringKrullDim (coneRing K N I) :=
  ringKrullDim_eq_of_ringEquiv
    (DoubleQuot.quotQuotEquivQuotOfLE (Ideal.map_mono hJI))

theorem topologicalKrullDim_coneZeroLocus {J I : Ideal (S K N)} (hJI : J ≤ I) :
    topologicalKrullDim (coneZeroLocus J I) = ringKrullDim (coneRing K N I) := by
  rw [coneZeroLocus, topologicalKrullDim_zeroLocus, ringKrullDim_quot_coneIdealB hJI]

theorem faithfullyFlat_Sloc_Shat : Module.FaithfullyFlat (Sloc K N) (Shat K N) :=
  AdicCompletion.faithfullyFlat_of_le_ringJacobson _
    (IsLocalRing.ringJacobson_eq_maximalIdeal (Sloc K N)).ge

/-- Contraction of extended primes inside the irrelevant ideal. -/
theorem comap_map_toShat (q : Ideal (S K N)) [q.IsPrime] (hq : q ≤ irr K N) :
    (q.map (toShat K N)).comap (toShat K N) = q := by
  haveI := faithfullyFlat_Sloc_Shat (K := K) (N := N)
  have h1 : q.map (toShat K N) = (q.map (algebraMap (S K N) (Sloc K N))).map
      (algebraMap (Sloc K N) (Shat K N)) := by
    rw [Ideal.map_map]; rfl
  have h2 : (q.map (toShat K N)).comap (toShat K N) =
      ((q.map (algebraMap (S K N) (Sloc K N))).map (algebraMap (Sloc K N) (Shat K N))).comap
        ((algebraMap (Sloc K N) (Shat K N)).comp (algebraMap (S K N) (Sloc K N))) := by
    rw [h1]; rfl
  rw [h2, ← Ideal.comap_comap, Ideal.comap_map_eq_self_of_faithfullyFlat]
  exact IsLocalization.comap_map_of_isPrime_disjoint (Ideal.primeCompl (irr K N)) (Sloc K N)
    inferInstance (Set.disjoint_left.2 fun x hx hxq => hx (hq hxq))

theorem irreducibleComponents_cone (J : Ideal (S K N)) (hJ : J.IsHomogeneous (grading K N))
    (hJ1 : J ≠ ⊤) :
    irreducibleComponents (PrimeSpectrum (coneRing K N J)) =
      coneZeroLocus J '' J.minimalPrimes := by
  rw [← PrimeSpectrum.zeroLocus_minimalPrimes, minimalPrimes_coneRing J hJ hJ1, Set.image_image]
  rfl

theorem coneIdealB_isPrime {J q : Ideal (S K N)} (hJ : J.IsHomogeneous (grading K N))
    (hJ1 : J ≠ ⊤) (hq : q ∈ J.minimalPrimes) : (coneIdealB J q).IsPrime := by
  have : coneIdealB J q ∈ minimalPrimes (coneRing K N J) := by
    rw [minimalPrimes_coneRing J hJ hJ1]; exact ⟨q, hq, rfl⟩
  exact this.1.1

theorem comap_coneIdealB {J I : Ideal (S K N)} (hJI : J ≤ I) :
    (coneIdealB J I).comap (Ideal.Quotient.mk (J.map (toShat K N))) = I.map (toShat K N) := by
  rw [coneIdealB, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
    ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
  exact sup_eq_left.2 (Ideal.map_mono hJI)

theorem coneZeroLocus_injOn {J : Ideal (S K N)} (hJ : J.IsHomogeneous (grading K N))
    (hJ1 : J ≠ ⊤) : Set.InjOn (coneZeroLocus J) J.minimalPrimes := by
  intro q hq q' hq' h
  have hP := coneIdealB_isPrime hJ hJ1 hq
  have hP' := coneIdealB_isPrime hJ hJ1 hq'
  have h1 : coneIdealB J q' ≤ coneIdealB J q := by
    have hm : (⟨coneIdealB J q, hP⟩ : PrimeSpectrum (coneRing K N J)) ∈ coneZeroLocus J q :=
      (PrimeSpectrum.mem_zeroLocus _ _).2 subset_rfl
    rw [h] at hm
    exact SetLike.coe_subset_coe.1 ((PrimeSpectrum.mem_zeroLocus _ _).1 hm)
  have h2 : coneIdealB J q ≤ coneIdealB J q' := by
    have hm : (⟨coneIdealB J q', hP'⟩ : PrimeSpectrum (coneRing K N J)) ∈ coneZeroLocus J q' :=
      (PrimeSpectrum.mem_zeroLocus _ _).2 subset_rfl
    rw [← h] at hm
    exact SetLike.coe_subset_coe.1 ((PrimeSpectrum.mem_zeroLocus _ _).1 hm)
  have h3 := congrArg (Ideal.comap (Ideal.Quotient.mk (J.map (toShat K N))))
    (le_antisymm h1 h2)
  rw [comap_coneIdealB hq.1.2, comap_coneIdealB hq'.1.2] at h3
  have := hq.1.1
  have := hq'.1.1
  rw [← comap_map_toShat q (le_irr_of_isHomogeneous (isHomogeneous_of_mem_minimalPrimes hJ hq)
    (hq.1.1.ne_top)), ← comap_map_toShat q' (le_irr_of_isHomogeneous
    (isHomogeneous_of_mem_minimalPrimes hJ hq') (hq'.1.1.ne_top)), h3]

end KLOS.Bertini.Hartshorne.PN

end
