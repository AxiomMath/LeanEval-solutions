module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.BianchiPresentationContinuity
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SisterBundleCoverEmbedding
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.StrongCompleteBaire

@[expose] public section

/-!
# The exact index-two continuity input for the sister-bundle tower

For an abstract equivalence of completions, continuity of the transported
canonical index-two quotient follows from openness of just the square verbal
subgroup of the source.  Baire category reduces that openness further to the
purely algebraic assertion that the square subgroup has finite index.
-/

namespace Submission.SisterBundleIndexTwoAbstractContinuity

open AbsoluteProfiniteRigidity
open AbsoluteProfiniteRigidity.CompletionReconstruct
open AbsoluteProfiniteRigidity.CompletionSurjection
open Submission.BianchiPresentationContinuity
open Submission.SisterBundleCoverEmbedding
open Submission.SisterBundleMappingTorus
open Submission.StrongCompleteAttempt

universe u

noncomputable section

/-- A map from a profinite completion to a finite completion is continuous
as soon as the source's cardinality-power subgroup is open. -/
theorem continuous_finiteCompletionHom_of_open_card_powerSubgroup
    {G Q : Type u} [Group G] [Group Q] [Finite Q]
    (f : profiniteCompletion G →* profiniteCompletion Q)
    (hpower : IsOpen
      (powerSubgroup (profiniteCompletion G) (Nat.card Q) :
        Set (profiniteCompletion G))) :
    Continuous f := by
  let eQ := finiteMulEquivCompletion Q
  let _ : Finite (profiniteCompletion Q) :=
    Finite.of_injective eQ.symm eQ.symm.injective
  let r : profiniteCompletion G →* Q :=
    eQ.symm.toMonoidHom.comp f
  have hker : r.ker = f.ker := by
    ext x
    simp only [MonoidHom.mem_ker, r, MonoidHom.comp_apply]
    exact eQ.symm.map_eq_one_iff
  have hopenR : IsOpen (r.ker : Set (profiniteCompletion G)) :=
    Subgroup.isOpen_mono (powerSubgroup_natCard_le_ker r) hpower
  have hopenF : IsOpen (f.ker : Set (profiniteCompletion G)) := by
    rwa [hker] at hopenR
  exact (finiteImagePairCoveredByEta_iff_continuous f).1
    ((finiteImagePairCoveredByEta_iff_isOpen_ker f).2 hopenF)

/-- Openness of the square subgroup is the exact local input needed to make
the canonical index-two quotient of the degree-two cover continuous after
transport through an arbitrary abstract completion equivalence. -/
theorem continuous_transport_degreeTwo_indexTwoQuotient_of_open_squareSubgroup
    (e : profiniteCompletion (CyclicCoverGroup 1) ≃*
      profiniteCompletion (CyclicCoverGroup 2))
    (hpower : IsOpen
      (powerSubgroup (profiniteCompletion (CyclicCoverGroup 1)) 2 :
        Set (profiniteCompletion (CyclicCoverGroup 1)))) :
    Continuous
      ((completionMap (cyclicCoverBaseModHom 2 2)).hom.toMonoidHom.comp
        e.toMonoidHom) := by
  apply continuous_finiteCompletionHom_of_open_card_powerSubgroup
  have hcard : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    calc
      Nat.card (Multiplicative (ZMod 2)) = Nat.card (ZMod 2) :=
        Nat.card_congr Multiplicative.toAdd
      _ = 2 := Nat.card_zmod 2
  rwa [hcard]

/-- By the Baire power-word argument, the preceding continuity conclusion
needs only finite index of the source's algebraic square subgroup. -/
theorem continuous_transport_degreeTwo_indexTwoQuotient_of_finiteIndex_squareSubgroup
    (e : profiniteCompletion (CyclicCoverGroup 1) ≃*
      profiniteCompletion (CyclicCoverGroup 2))
    (hindex :
      (powerSubgroup (profiniteCompletion (CyclicCoverGroup 1)) 2).FiniteIndex) :
    Continuous
      ((completionMap (cyclicCoverBaseModHom 2 2)).hom.toMonoidHom.comp
        e.toMonoidHom) := by
  apply
    continuous_transport_degreeTwo_indexTwoQuotient_of_open_squareSubgroup
      e
  exact isOpen_powerSubgroup_of_finiteIndex_baire
    (ProfiniteGrp.ProfiniteCompletion.completion
      (.mk (CyclicCoverGroup 1))) 2 hindex

end

end Submission.SisterBundleIndexTwoAbstractContinuity
