module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.PN.ConeLocal
public import StacksFrontier.RingTheory.Spectrum.Prime.LocalDimension
public import Mathlib.RingTheory.GradedAlgebra.Radical

set_option maxSynthPendingDepth 3

/-!
# Auxiliary results for the dimension of the completed cone

For a proper homogeneous ideal `J`, the image of the irrelevant ideal in `S ⧸ J` is maximal and
`dim S/J` equals its height.  Used in `ConeDim.lean`.

## Main results
* `KLOS.Bertini.Hartshorne.PN.irrMap_isMaximal` : the image of `irr` in `S ⧸ J` is maximal.
* `KLOS.Bertini.Hartshorne.PN.ringKrullDim_quot_eq_height` : `dim S/J = ht (irr/J)`.
-/

@[expose] public noncomputable section

open Order TopologicalSpace IsLocalRing

universe u

namespace KLOS.Bertini.Hartshorne.PN

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type u} [Field K] {N : ℕ}

/-- The image of the irrelevant ideal in `S ⧸ J` is a maximal ideal. -/
theorem irrMap_isMaximal (J : Ideal (S K N)) (hJ : J.IsHomogeneous (grading K N)) (hJ1 : J ≠ ⊤) :
    ((irr K N).map (Ideal.Quotient.mk J)).IsMaximal :=
  Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
    (by rw [Ideal.mk_ker]; exact Stacks.ProjectiveSpace.le_irrelevant_of_isHomogeneous_of_ne_top hJ hJ1)

/-- `dim S/J = ht (irr/J)` for a homogeneous ideal `J ≠ ⊤`. -/
theorem ringKrullDim_quot_eq_height (J : Ideal (S K N)) (hJ : J.IsHomogeneous (grading K N))
    (hJ1 : J ≠ ⊤) :
    ringKrullDim (S K N ⧸ J) = (((irr K N).map (Ideal.Quotient.mk J)).height : WithBot ℕ∞) := by
  have hle : J ≤ irr K N :=
    Stacks.ProjectiveSpace.le_irrelevant_of_isHomogeneous_of_ne_top hJ hJ1
  set m : Ideal (S K N ⧸ J) := (irr K N).map (Ideal.Quotient.mk J) with hm
  haveI hmax : m.IsMaximal := irrMap_isMaximal J hJ hJ1
  haveI : m.IsPrime := hmax.isPrime
  apply le_antisymm
  · rw [ringKrullDim, Order.krullDim_eq_iSup_coheight]
    refine iSup_le fun P => ?_
    haveI := P.2
    set Q : Ideal (S K N) := P.asIdeal.comap (Ideal.Quotient.mk J) with hQ
    have hJQ : J ≤ Q := by
      intro x hx
      rw [hQ, Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact P.asIdeal.zero_mem
    set q : Ideal (S K N) := (Ideal.homogeneousCore (grading K N) Q).toIdeal with hq
    haveI hqp : q.IsPrime := Ideal.IsPrime.homogeneousCore (inferInstance : Q.IsPrime)
    have hJq : J ≤ q :=
      ((Ideal.homogeneousCore.gc (grading K N) (⟨J, hJ⟩ : HomogeneousIdeal (grading K N))) Q).mp hJQ
    have hqirr : q ≤ irr K N :=
      Stacks.ProjectiveSpace.le_irrelevant_of_isHomogeneous_of_ne_top
        (Ideal.homogeneousCore (grading K N) Q).isHomogeneous hqp.ne_top
    haveI : (q.map (Ideal.Quotient.mk J)).IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hJq
    have hqP : q.map (Ideal.Quotient.mk J) ≤ P.asIdeal := by
      calc q.map (Ideal.Quotient.mk J) ≤ Q.map (Ideal.Quotient.mk J) :=
            Ideal.map_mono (Ideal.toIdeal_homogeneousCore_le _ _)
        _ = P.asIdeal := Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective _
    have hqm : q.map (Ideal.Quotient.mk J) ≤ m := Ideal.map_mono hqirr
    let q' : PrimeSpectrum (S K N ⧸ J) := ⟨q.map (Ideal.Quotient.mk J), inferInstance⟩
    have h1 : (coheight P : WithBot ℕ∞) ≤ coheight q' :=
      WithBot.coe_le_coe.mpr (Order.coheight_anti ((PrimeSpectrum.asIdeal_le_asIdeal _ _).mpr hqP))
    rw [coheight_eq_ringKrullDim_quotient q'] at h1
    refine h1.trans ?_
    have h2 := Stacks.Spectrum.LocalDimensionFormula.ringKrullDim_quotient_le_height_add_trdeg K
      (q.map (Ideal.Quotient.mk J)) m hqm
    have h3 : Cardinal.toENat (Algebra.trdeg K m.ResidueField) = 0 := by
      have hh := Stacks.Spectrum.LocalDimensionFormula.ringKrullDim_quotient_eq_trdeg_residueField K m
      letI := Ideal.Quotient.field m
      have h0 : ringKrullDim ((S K N ⧸ J) ⧸ m) = 0 := ringKrullDim_eq_zero_of_field ((S K N ⧸ J) ⧸ m)
      rw [h0] at hh
      exact_mod_cast hh.symm
    rw [h3, add_zero] at h2
    exact h2
  · exact Ideal.height_le_ringKrullDim_of_ne_top hmax.ne_top

end KLOS.Bertini.Hartshorne.PN

end
