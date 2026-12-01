module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.PN.Defs
import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.PN.DimAux
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Dimension.AffineCone
import StacksFrontier.RingTheory.GradedAlgebra.Proj.HomogeneousPrimes
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian

set_option maxSynthPendingDepth 3

/-!
# Dimension of projective zero loci

For a homogeneous ideal `I` of `S = K[X₀,…,X_N]` with `V₊(I) ≠ ∅`, we have
`dim V₊(I) + 1 = dim S/I`.  The prime case is Stacks 0B2R-style
(`Stacks.ProjectiveSpace.topologicalKrullDim_projectiveSpectrum_zeroLocus_add_one`); the general
case follows by taking the maximum over the (homogeneous) minimal primes of `I`.

## Main results
* `KLOS.Bertini.Hartshorne.PN.dim_projZeroLocus_add_one` : `dim V₊(I) + 1 = dim S/I` when
  `V₊(I)` is nonempty.
-/

@[expose] public noncomputable section

open Order TopologicalSpace IsLocalRing

universe u

namespace KLOS.Bertini.Hartshorne.PN

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type u} [Field K] {N : ℕ}

/-- **Dimension of a projective zero locus** (Stacks 0B2R, for arbitrary homogeneous ideals):
if `V₊(I) ≠ ∅` then `dim V₊(I) + 1 = dim S/I`.  (Prime case: `Stacks.ProjectiveSpace.
topologicalKrullDim_projectiveSpectrum_zeroLocus_add_one`; in general take the max over the
minimal primes of `I`, which are homogeneous, and note `V₊(q) ≠ ∅` iff `q ≠ irr`; the components
`q = irr` cannot occur when `V₊(I) ≠ ∅` since then `irr` is not minimal over `I`.) -/
theorem dim_projZeroLocus_add_one (I : Ideal (S K N)) (hI : I.IsHomogeneous (grading K N))
    (hne : (projZeroLocus K N I).Nonempty) :
    topologicalKrullDim (projZeroLocus K N I) + 1 = ringKrullDim (S K N ⧸ I) := by
  classical
  let Jset : Set (Ideal (S K N)) := {q | q ∈ I.minimalPrimes ∧ ¬ irr K N ≤ q}
  have hfin : Finite Jset :=
    ((Ideal.finite_minimalPrimes_of_isNoetherianRing (S K N) I).subset
      (fun q hq => hq.1)).to_subtype
  have hprime : ∀ q : Jset, q.1.IsPrime := fun q => q.2.1.1.1
  have hhom : ∀ q : Jset, q.1.IsHomogeneous (grading K N) := fun q =>
    Ideal.IsHomogeneous.isHomogeneous_of_mem_minimalPrimes (grading K N) hI q.2.1
  -- the point of `Pn` given by `q`
  let pt : Jset → Pn K N := fun q =>
    { asHomogeneousIdeal := ⟨q.1, hhom q⟩
      isPrime := hprime q
      not_irrelevant_le := q.2.2 }
  have hpt : ∀ q : Jset, (projZeroLocus K N q.1).Nonempty := fun q =>
    ⟨pt q, by
      intro x hx
      exact hx⟩
  have hU : projZeroLocus K N I = ⋃ q : Jset, projZeroLocus K N q.1 := by
    ext x
    simp only [projZeroLocus, ProjectiveSpectrum.mem_zeroLocus, Set.mem_iUnion,
      SetLike.coe_subset_coe]
    constructor
    · intro h
      have hp : x.asHomogeneousIdeal.toIdeal.IsPrime := x.isPrime
      obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le h
      refine ⟨⟨q, hq, fun hirr => x.not_irrelevant_le ?_⟩, hqp⟩
      exact hirr.trans hqp
    · rintro ⟨q, hq⟩
      exact q.2.1.1.2.trans hq
  have hclosed : ∀ q : Jset, IsClosed (projZeroLocus K N q.1) := fun q =>
    ProjectiveSpectrum.isClosed_zeroLocus _ _
  have hdim : topologicalKrullDim (projZeroLocus K N I) =
      ⨆ q : Jset, topologicalKrullDim (projZeroLocus K N q.1) := by
    rw [hU]
    exact topologicalKrullDim_iUnion _ hclosed
  have hq : ∀ q : Jset, topologicalKrullDim (projZeroLocus K N q.1) + 1 =
      ringKrullDim (S K N ⧸ q.1) := fun q => by
    haveI := hprime q
    exact Stacks.ProjectiveSpace.topologicalKrullDim_projectiveSpectrum_zeroLocus_add_one
      q.1 (hhom q) (hpt q)
  obtain ⟨x₀, hx₀⟩ := hne
  have hx₀' := hU ▸ hx₀
  obtain ⟨q₁, -⟩ := Set.mem_iUnion.1 hx₀'
  haveI : Nonempty Jset := ⟨q₁⟩
  obtain ⟨q₀, hq₀⟩ := Finite.exists_max (fun q : Jset => topologicalKrullDim (projZeroLocus K N q.1))
  have hV : topologicalKrullDim (projZeroLocus K N I) =
      topologicalKrullDim (projZeroLocus K N q₀.1) :=
    hdim.trans (le_antisymm (iSup_le hq₀) (le_iSup (fun q : Jset => topologicalKrullDim (projZeroLocus K N q.1)) q₀))
  rw [hV, hq q₀, ringKrullDim_quotient_eq_iSup_minimalPrimes I]
  refine le_antisymm (le_iSup (fun q : I.minimalPrimes => ringKrullDim (S K N ⧸ q.1))
    ⟨q₀.1, q₀.2.1⟩) (iSup_le fun q => ?_)
  by_cases hqirr : irr K N ≤ q.1
  · haveI := hprime q₀
    have h0 : q₀.1 ≤ irr K N :=
      Stacks.ProjectiveSpace.le_irrelevant_of_isHomogeneous_of_ne_top (hhom q₀)
        (hprime q₀).ne_top
    exact ringKrullDim_le_of_surjective (Ideal.Quotient.factor (h0.trans hqirr))
      (Ideal.Quotient.factor_surjective _)
  · have hmem : q.1 ∈ Jset := ⟨q.2, hqirr⟩
    rw [← hq ⟨q.1, hmem⟩]
    rw [← hq q₀]
    exact add_le_add_left (hq₀ ⟨q.1, hmem⟩) _


end KLOS.Bertini.Hartshorne.PN

end
