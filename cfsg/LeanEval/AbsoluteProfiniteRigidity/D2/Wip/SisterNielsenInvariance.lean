module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.NielsenGeneratingPair
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SisterRankTwoPeripheralReduction

@[expose] public section

/-! Unconditional Nielsen boundary invariance for the actual sister fibre. -/

namespace Submission.SisterNielsenInvariance

open Submission.SisterBundleMappingTorus
open Submission.SisterPeripheralConjugacy
open Submission.SisterRankTwoPeripheralReduction
open Submission.NielsenPairMoves
open scoped commutatorElement

/-- Every automorphism of the actual rank-two fibre preserves the unoriented
peripheral conjugacy class. -/
theorem nielsenBoundaryPreserving : NielsenBoundaryPreserving := by
  intro e
  have hgen : generatedPair (e fibreGeneratorA, e fibreGeneratorB) = ⊤ := by
    have hm := congrArg (fun U : Subgroup FibreGroup => U.map e.toMonoidHom)
      Submission.NielsenShortPair.standardPair_generates
    simpa only [generatedPair, MonoidHom.map_closure, Set.image_pair,
      Subgroup.map_top_of_surjective e.toMonoidHom e.surjective,
      Submission.NielsenShortPair.generatorA, Submission.NielsenShortPair.generatorB,
      fibreGeneratorA, fibreGeneratorB, MulEquiv.coe_toMonoidHom] using hm
  have he : ⁅e fibreGeneratorA, e fibreGeneratorB⁆ = e peripheral := by
    simp only [peripheral, commutatorElement_def, map_mul, map_inv]
  have hnoncomm : ⁅e fibreGeneratorA, e fibreGeneratorB⁆ ≠ 1 := by
    rw [he]
    intro h
    apply peripheral_ne_one
    apply e.injective
    simpa only [map_one] using h
  have hn := Submission.NielsenGeneratingPair.standard_pair_nielsen_of_generates
    (e fibreGeneratorA, e fibreGeneratorB) hgen hnoncomm
  have hc := hn.commutator.symm
  change UnorientedConj ⁅e fibreGeneratorA, e fibreGeneratorB⁆ peripheral at hc
  rw [he] at hc
  exact hc

end Submission.SisterNielsenInvariance
