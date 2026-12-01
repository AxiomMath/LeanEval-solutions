module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.FreeByCyclicCoinvariants
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.LaurentCoinvariantFinite
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.FreeGroupFiniteRationalRank

@[expose] public section

/-! A finitely generated free-by-cyclic group with first Betti number one has
finitely generated free kernel. No preferred finite presentation is assumed. -/

namespace Submission.FreeByCyclicFiniteKernel

open Submission.FreeGroupRationalHomology
open Submission.FreeByCyclicLaurentFinite
open Submission.FreeByCyclicCoinvariants
open Submission.FreeGroupFiniteRationalRank
open Submission.Section7PowerAbelianizationWitness

noncomputable section

/-- The rational homology of the free kernel is finite dimensional when the
finitely generated total group has no two integral homology directions. -/
theorem finite_rationalHomology_of_not_twoHomology
    {N : Type*} [Group N] [IsFreeGroup N]
    (φ : Multiplicative ℤ →* MulAut N)
    [Group.FG (N ⋊[φ] Multiplicative ℤ)]
    (hnot : ¬ HasTwoIntegralHomologyDirections (N ⋊[φ] Multiplicative ℤ)) :
    Module.Finite ℚ (HomologyWithAction φ) := by
  have : Module.Finite (LaurentPolynomial ℚ) (HomologyWithAction φ) :=
    finite_laurentHomology_of_fg φ
  exact AbsoluteProfiniteRigidity.LaurentCoinvariant.finite_of_surjective_sub_one
    (difference_surjective_of_not_twoHomology φ hnot)

/-- Finite rational homology rank equals finite free rank. -/
theorem fg_of_not_twoHomology
    {N : Type*} [Group N] [IsFreeGroup N]
    (φ : Multiplicative ℤ →* MulAut N)
    [Group.FG (N ⋊[φ] Multiplicative ℤ)]
    (hnot : ¬ HasTwoIntegralHomologyDirections (N ⋊[φ] Multiplicative ℤ)) :
    Group.FG N := by
  have h := finite_rationalHomology_of_not_twoHomology φ hnot
  have : Module.Finite ℚ (IsFreeGroup.Generators N →₀ ℚ) := h
  exact fg_of_finite_rational_rank N

/-- Equivalently, a non-finitely-generated free kernel forces two integral
homology directions in the finitely generated total group. -/
theorem twoHomology_of_not_fg
    {N : Type*} [Group N] [IsFreeGroup N]
    (φ : Multiplicative ℤ →* MulAut N)
    [Group.FG (N ⋊[φ] Multiplicative ℤ)] (hN : ¬ Group.FG N) :
    HasTwoIntegralHomologyDirections (N ⋊[φ] Multiplicative ℤ) := by
  by_contra h
  exact hN (fg_of_not_twoHomology φ h)

end

end Submission.FreeByCyclicFiniteKernel
