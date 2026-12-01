module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.BianchiPresentationGenerators
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7AbelianQuotients

@[expose] public section

open Group

namespace Submission.BianchiPresentationConsequences

open AbsoluteProfiniteRigidity
open AbsoluteProfiniteRigidity.Section7AbelianQuotients
open BianchiPresentationGenerators

/-- The concrete Eisenstein Bianchi group has no subgroup of index two. -/
theorem bianchi_no_index_two_subgroup (H : Subgroup PSL3) :
    H.index ≠ 2 :=
  no_index_two_subgroup bianchi_relators bianchi_generators H

/-- A homomorphism into the concrete Bianchi group whose image has finite
index at most two is necessarily onto. -/
theorem bianchi_surjective_of_range_index_le_two
    {Lambda : Type} [Group Lambda] (rho : Lambda →* PSL3)
    [rho.range.FiniteIndex] (hindex : rho.range.index ≤ 2) :
    Function.Surjective rho :=
  surjective_of_range_index_le_two bianchi_relators bianchi_generators
    rho hindex

/-- For every group with continuously equivalent profinite completion, each
nontrivial finite commutative quotient has exactly three elements. -/
theorem competitor_commutative_quotient_natCard_eq_three
    {Lambda : Type*} {A : Type} [Group Lambda] [CommGroup A] [Finite A]
    [Nontrivial A]
    (e : profiniteCompletion PSL3 ≃ₜ* profiniteCompletion Lambda)
    (q : Lambda →* A) (hq : Function.Surjective q) :
    Nat.card A = 3 :=
  finite_nontrivial_commutative_quotient_natCard_eq_three
    bianchi_relators bianchi_generators e q hq

end Submission.BianchiPresentationConsequences
