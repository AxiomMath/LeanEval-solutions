module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.PN.Defs
public import StacksFrontier.RingTheory.AdicCompletion.Algebraization
public import StacksFrontier.RingTheory.AdicCompletion.QuotientDimensionSplit
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Dimension.AffineCone
public import Mathlib.RingTheory.AdicCompletion.Topology

set_option maxSynthPendingDepth 3

/-!
# The completed cone is a complete Noetherian local ring

`B_J = Ŝ / J Ŝ` is the completion of the Noetherian local ring `(S/J)_irr`.
-/

@[expose] public noncomputable section

open Order TopologicalSpace IsLocalRing

universe u

namespace KLOS.Bertini.Hartshorne.PN

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type u} [Field K] {N : ℕ}

/-- The ideal `J` extended to `S_irr`. -/
abbrev coneIdeal (J : Ideal (S K N)) : Ideal (Sloc K N) := J.map (algebraMap (S K N) (Sloc K N))

theorem coneIdeal_ne_top (J : Ideal (S K N)) (hJ : J.IsHomogeneous (grading K N)) (hJ1 : J ≠ ⊤) :
    coneIdeal J ≠ ⊤ := by
  have hle : J ≤ irr K N := Stacks.ProjectiveSpace.le_irrelevant_of_isHomogeneous_of_ne_top hJ hJ1
  have h2 : coneIdeal J ≤ maximalIdeal (Sloc K N) := by
    have := Ideal.map_mono (f := algebraMap (S K N) (Sloc K N)) hle
    refine this.trans (le_of_eq ?_)
    exact IsLocalization.AtPrime.map_eq_maximalIdeal (irr K N) (Sloc K N)
  exact ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top h2

/-- Local ring structure on `S_irr / J S_irr`. -/
theorem coneQuot_isLocalRing (J : Ideal (S K N)) (hJ : J.IsHomogeneous (grading K N))
    (hJ1 : J ≠ ⊤) : IsLocalRing (Sloc K N ⧸ coneIdeal J) := by
  haveI : Nontrivial (Sloc K N ⧸ coneIdeal J) :=
    Ideal.Quotient.nontrivial_iff.mpr (coneIdeal_ne_top J hJ hJ1)
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk (coneIdeal J)) Ideal.Quotient.mk_surjective

/-- The image of the maximal ideal of `S_irr` is the maximal ideal of the quotient. -/
theorem coneQuot_map_maximalIdeal (J : Ideal (S K N)) (hJ : J.IsHomogeneous (grading K N))
    (hJ1 : J ≠ ⊤) :
    letI := coneQuot_isLocalRing J hJ hJ1
    (maximalIdeal (Sloc K N)).map (algebraMap (Sloc K N) (Sloc K N ⧸ coneIdeal J)) =
      maximalIdeal (Sloc K N ⧸ coneIdeal J) := by
  letI := coneQuot_isLocalRing J hJ hJ1
  have hle : coneIdeal J ≤ maximalIdeal (Sloc K N) :=
    le_maximalIdeal (coneIdeal_ne_top J hJ hJ1)
  have : (Ideal.map (Ideal.Quotient.mk (coneIdeal J)) (maximalIdeal (Sloc K N))).IsMaximal :=
    Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
      (by rwa [Ideal.mk_ker])
  exact eq_maximalIdeal this

/-- `B_J` is the completion of the local ring `S_irr / J S_irr`. -/
def coneEquiv (J : Ideal (S K N)) (hJ : J.IsHomogeneous (grading K N)) (hJ1 : J ≠ ⊤) :
    coneRing K N J ≃+*
      AdicCompletion ((maximalIdeal (Sloc K N)).map
        (algebraMap (Sloc K N) (Sloc K N ⧸ coneIdeal J))) (Sloc K N ⧸ coneIdeal J) :=
  (Ideal.quotEquivOfEq (by
      rw [Ideal.map_map]; rfl :
      J.map (toShat K N) = (coneIdeal J).map (algebraMap (Sloc K N) (Shat K N)))).trans
    (adicCompletionQuotientAlgEquiv (maximalIdeal (Sloc K N)) (coneIdeal J)).toRingEquiv

/-- Properties of the completion at an ideal equal to the maximal ideal. -/
theorem complete_aux {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (I : Ideal A) (hI : I = maximalIdeal A) :
    IsLocalRing (AdicCompletion I A) ∧ IsNoetherianRing (AdicCompletion I A) ∧
      ∃ _ : IsLocalRing (AdicCompletion I A), IsAdicComplete (maximalIdeal (AdicCompletion I A))
        (AdicCompletion I A) := by
  subst hI
  haveI : IsLocalRing (AdicCompletion (maximalIdeal A) A) := inferInstance
  refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
  rw [AdicCompletion.maximalIdeal_eq_map]
  exact AdicCompletion.isAdicComplete_self _ (maximalIdeal A).fg_of_isNoetherianRing

theorem coneRing_isLocalRing (J : Ideal (S K N)) (hJ : J.IsHomogeneous (grading K N))
    (hJ1 : J ≠ ⊤) : IsLocalRing (coneRing K N J) := by
  letI := coneQuot_isLocalRing J hJ hJ1
  haveI := (complete_aux (A := Sloc K N ⧸ coneIdeal J) _
    (coneQuot_map_maximalIdeal J hJ hJ1)).1
  exact (coneEquiv J hJ hJ1).symm.isLocalRing

theorem coneRing_isNoetherianRing (J : Ideal (S K N)) (hJ : J.IsHomogeneous (grading K N))
    (hJ1 : J ≠ ⊤) : IsNoetherianRing (coneRing K N J) := by
  letI := coneQuot_isLocalRing J hJ hJ1
  haveI : IsNoetherianRing (Sloc K N ⧸ coneIdeal J) := inferInstance
  have h := (complete_aux (A := Sloc K N ⧸ coneIdeal J) _
    (coneQuot_map_maximalIdeal J hJ hJ1)).2.1
  exact isNoetherianRing_of_ringEquiv _ (coneEquiv J hJ hJ1).symm

theorem coneRing_isAdicComplete (J : Ideal (S K N)) (hJ : J.IsHomogeneous (grading K N))
    (hJ1 : J ≠ ⊤) [IsLocalRing (coneRing K N J)] :
    IsAdicComplete (maximalIdeal (coneRing K N J)) (coneRing K N J) := by
  letI := coneQuot_isLocalRing J hJ hJ1
  obtain ⟨hl, -, hl2, hc⟩ := complete_aux (A := Sloc K N ⧸ coneIdeal J) _
    (coneQuot_map_maximalIdeal J hJ hJ1)
  let e := coneEquiv J hJ hJ1
  have hm : (maximalIdeal (coneRing K N J)).map e = maximalIdeal _ :=
    eq_maximalIdeal (Ideal.map_isMaximal_of_equiv e)
  rw [← IsAdicComplete.congr_ringEquiv _ e, hm]
  exact hc

end KLOS.Bertini.Hartshorne.PN

end
