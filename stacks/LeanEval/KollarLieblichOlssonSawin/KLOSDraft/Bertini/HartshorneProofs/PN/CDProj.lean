module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.PN.CDAux
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.NoetherianSpace

set_option maxSynthPendingDepth 3

/-!
# The projective side of (CD)

For a homogeneous ideal `J` we describe the topological space `V₊(J) ⊆ ProjectiveSpectrum S` in
terms of `Spec S`: `Pn` embeds topologically into `PrimeSpectrum S`, is Noetherian, and the
subsets `V₊(I) ∩ V₊(J)` of `V₊(J)` (`projSub`) are closed with dimension controlled by
`V₊(I)`.  Irreducible components of `V₊(J)` correspond to relevant minimal primes of `J`.

## Main results
* `KLOS.Bertini.Hartshorne.PN.toPrimeSpec`, `isInducing_toPrimeSpec` : the topological embedding
  `Pn → Spec S`.
* `KLOS.Bertini.Hartshorne.PN.projSub`, `topologicalKrullDim_projSub` : the closed subsets
  `V₊(I) ∩ V₊(J)` and their dimension.
* `KLOS.Bertini.Hartshorne.PN.irreducibleComponents_projZeroLocus` : irreducible components of
  `V₊(J)`.
* `KLOS.Bertini.Hartshorne.PN.projSub_injOn` : injectivity of the component parametrisation.
-/

@[expose] public noncomputable section

open Order TopologicalSpace

universe u

namespace KLOS.Bertini.Hartshorne.PN

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type u} [Field K] {N : ℕ}

theorem topologicalKrullDim_preimage_val {X : Type*} [TopologicalSpace X] {V W : Set X}
    (h : W ⊆ V) : topologicalKrullDim ((Subtype.val : V → X) ⁻¹' W : Set V) =
      topologicalKrullDim W := by
  let e : ((Subtype.val : V → X) ⁻¹' W : Set V) ≃ₜ W :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun y => ⟨⟨y.1, h y.2⟩, y.2⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact IsHomeomorph.topologicalKrullDim_eq e e.isHomeomorph

/-- The underlying prime ideal of a point of `Pn`. -/
def toPrimeSpec (x : Pn K N) : PrimeSpectrum (S K N) := ⟨x.asHomogeneousIdeal.toIdeal, x.isPrime⟩

theorem toPrimeSpec_preimage_zeroLocus (s : Set (S K N)) :
    toPrimeSpec ⁻¹' PrimeSpectrum.zeroLocus s = ProjectiveSpectrum.zeroLocus (grading K N) s := rfl

theorem isInducing_toPrimeSpec : Topology.IsInducing (toPrimeSpec (K := K) (N := N)) := by
  refine ⟨TopologicalSpace.ext_isClosed fun s => ?_⟩
  rw [isClosed_induced_iff, ProjectiveSpectrum.isClosed_iff_zeroLocus]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨PrimeSpectrum.zeroLocus t, PrimeSpectrum.isClosed_zeroLocus t, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨u, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus t).1 ht
    exact ⟨u, rfl⟩

instance : NoetherianSpace (Pn K N) :=
  isInducing_toPrimeSpec.noetherianSpace

theorem closure_singleton_pn (x : Pn K N) :
    closure {x} = projZeroLocus K N x.asHomogeneousIdeal.toIdeal := by
  rw [← ProjectiveSpectrum.zeroLocus_vanishingIdeal_eq_closure,
    ProjectiveSpectrum.vanishingIdeal_singleton]
  rfl

section

variable (J : Ideal (S K N))

/-- `V₊(I) ∩ V₊(J)` seen as a subset of the space `V₊(J)`. -/
def projSub (I : Ideal (S K N)) : Set (projZeroLocus K N J) :=
  Subtype.val ⁻¹' projZeroLocus K N I

variable {J}

theorem mem_projSub_iff {I : Ideal (S K N)} {y : projZeroLocus K N J} :
    y ∈ projSub J I ↔ I ≤ y.1.asHomogeneousIdeal.toIdeal := mem_projZeroLocus_iff

theorem isClosed_projSub (I : Ideal (S K N)) : IsClosed (projSub J I) :=
  (ProjectiveSpectrum.isClosed_zeroLocus _ _).preimage continuous_subtype_val

theorem projSub_inter (I I' : Ideal (S K N)) :
    projSub J I ∩ projSub J I' = projSub J (I ⊔ I') := by
  rw [projSub, projSub, projSub, ← Set.preimage_inter, projZeroLocus_inter]

theorem projZeroLocus_subset {I : Ideal (S K N)} (hJI : J ≤ I) :
    projZeroLocus K N I ⊆ projZeroLocus K N J := fun _ hx =>
  mem_projZeroLocus_iff.2 (hJI.trans (mem_projZeroLocus_iff.1 hx))

theorem topologicalKrullDim_projSub {I : Ideal (S K N)} (hJI : J ≤ I) :
    topologicalKrullDim (projSub J I) = topologicalKrullDim (projZeroLocus K N I) :=
  topologicalKrullDim_preimage_val (projZeroLocus_subset hJI)

/-- The generic point of `V₊(q)`. -/
def projPoint (q : Ideal (S K N)) [hp : q.IsPrime] (hq : q.IsHomogeneous (grading K N))
    (h : ¬ irr K N ≤ q) : Pn K N :=
  ⟨⟨q, hq⟩, hp, h⟩

theorem exists_point {q : Ideal (S K N)} (hJ : J.IsHomogeneous (grading K N))
    (hne : (projZeroLocus K N J).Nonempty) (hq : q ∈ J.minimalPrimes) :
    ∃ y : projZeroLocus K N J, y.1.asHomogeneousIdeal.toIdeal = q := by
  have := hq.1.1
  exact ⟨⟨projPoint q (isHomogeneous_of_mem_minimalPrimes hJ hq)
    (not_irr_le_of_mem_minimalPrimes hJ hne hq), mem_projZeroLocus_iff.2 hq.1.2⟩, rfl⟩

theorem isIrreducible_projSub {q : Ideal (S K N)} (hJ : J.IsHomogeneous (grading K N))
    (hne : (projZeroLocus K N J).Nonempty) (hq : q ∈ J.minimalPrimes) :
    IsIrreducible (projSub J q) := by
  obtain ⟨y, hy⟩ := exists_point hJ hne hq
  have : projSub J q = closure {y} := by
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.image_singleton,
      closure_singleton_pn, hy]
    rfl
  rw [this]
  exact isIrreducible_singleton.closure

theorem exists_projSub_of_isIrreducible (hJ : J.IsHomogeneous (grading K N))
    {Z : Set (projZeroLocus K N J)} (hZ : IsIrreducible Z) :
    ∃ q ∈ J.minimalPrimes, Z ⊆ projSub J q := by
  classical
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing (S K N) J
  obtain ⟨z, hz, hZz⟩ := isIrreducible_iff_sUnion_isClosed.1 hZ (hfin.toFinset.image (projSub J))
    (by
      intro z hz
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hz
      exact isClosed_projSub q)
    (by
      intro y _
      have := y.1.isPrime
      obtain ⟨q, hq, hqy⟩ := Ideal.exists_minimalPrimes_le (mem_projZeroLocus_iff.1 y.2)
      refine ⟨projSub J q, Finset.mem_coe.2 (Finset.mem_image.2 ⟨q, hfin.mem_toFinset.2 hq, rfl⟩), ?_⟩
      exact mem_projSub_iff.2 hqy)
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hz
  exact ⟨q, hfin.mem_toFinset.1 hq, hZz⟩

theorem irreducibleComponents_projZeroLocus (hJ : J.IsHomogeneous (grading K N))
    (hne : (projZeroLocus K N J).Nonempty) :
    irreducibleComponents (projZeroLocus K N J) = projSub J '' J.minimalPrimes := by
  ext C
  constructor
  · intro hC
    obtain ⟨q, hq, hCq⟩ := exists_projSub_of_isIrreducible hJ hC.1
    exact ⟨q, hq, (hC.eq_of_le (isIrreducible_projSub hJ hne hq) hCq).symm⟩
  · rintro ⟨q, hq, rfl⟩
    refine ⟨isIrreducible_projSub hJ hne hq, fun Z hZ hle => ?_⟩
    obtain ⟨q', hq', hZq'⟩ := exists_projSub_of_isIrreducible hJ hZ
    obtain ⟨y, hy⟩ := exists_point hJ hne hq
    have h1 : q' ≤ q := by
      have := mem_projSub_iff.1 (hZq' (hle (mem_projSub_iff.2 hy.ge)))
      rwa [hy] at this
    have h2 : q ≤ q' := hq.2 ⟨hq'.1.1, hq'.1.2⟩ h1
    refine hZq'.trans fun y hy => ?_
    exact mem_projSub_iff.2 (h2.trans (mem_projSub_iff.1 hy))

theorem projSub_injOn (hJ : J.IsHomogeneous (grading K N))
    (hne : (projZeroLocus K N J).Nonempty) : Set.InjOn (projSub J) J.minimalPrimes := by
  intro q hq q' hq' h
  obtain ⟨y, hy⟩ := exists_point hJ hne hq
  obtain ⟨y', hy'⟩ := exists_point hJ hne hq'
  have h1 : q' ≤ q := by
    have : y ∈ projSub J q' := h ▸ mem_projSub_iff.2 hy.ge
    rwa [mem_projSub_iff, hy] at this
  have h2 : q ≤ q' := by
    have : y' ∈ projSub J q := h ▸ mem_projSub_iff.2 hy'.ge
    rwa [mem_projSub_iff, hy'] at this
  exact le_antisymm h2 h1

end

end KLOS.Bertini.Hartshorne.PN

end
