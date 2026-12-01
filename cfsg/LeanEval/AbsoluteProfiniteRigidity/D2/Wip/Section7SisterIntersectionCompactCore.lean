module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7BettiHomology
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7FreeHomology

@[expose] public section

/-!
# The sister-intersection compact-core reduction

The compact-core argument in Section 7 does not need an unspecified
finite-index subgroup of an exceptional image.  The paper uses one fixed
finite-index torsion-free sister subgroup `S` of the Eisenstein Bianchi
group and takes the intersection with the image `L`.

This file discharges the entire index calculation for that construction.
Consequently, the remaining geometric input says only that the literal
intersection `L ∩ S`, represented by `S.subgroupOf L`, has two integral
homology directions.  No low-index enumeration or further choice of a
finite cover remains in that input.
-/

open Group

namespace Submission.Section7SisterIntersectionCompactCore

open Submission.BianchiPresentationGenerators
open Submission.Section7BettiHomology
open Submission.Section7FreeHomology
open Submission.Section7PowerAbelianizationWitness

noncomputable section

universe u

/-- The two subtype presentations of an intersection are canonically
equivalent: the left side views it as a subgroup of `L`, while the right
side views it as a subgroup of the fixed sister group `S`. -/
def subgroupOfSwapMulEquiv {G : Type u} [Group G]
    (L S : Subgroup G) : S.subgroupOf L ≃* L.subgroupOf S where
  toFun a := ⟨⟨a.1.1, a.2⟩, a.1.2⟩
  invFun a := ⟨⟨a.1.1, a.2⟩, a.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- The sister intersection is finitely generated whenever `L` is: viewed
inside `L`, it has finite index bounded by the index of `S`; the canonical
intersection equivalence then transports finite generation to the natural
view inside `S`. -/
theorem sisterIntersection_fg {G : Type u} [Group G]
    (L S : Subgroup G) (hL : Group.FG L) (hS : S.FiniteIndex) :
    Group.FG (L.subgroupOf S) := by
  letI : Group.FG L := hL
  letI : S.FiniteIndex := hS
  let K : Subgroup L := S.subgroupOf L
  letI : K.FiniteIndex := Subgroup.instFiniteIndex_subgroupOf S L
  letI : Group.FG K := Subgroup.fg_of_index_ne_zero K
  exact Group.fg_of_surjective
    (f := (subgroupOfSwapMulEquiv L S).toMonoidHom)
    (subgroupOfSwapMulEquiv L S).surjective

/-- A finite-index sister intersection of an infinite subgroup is itself
infinite.  Again the only transport is the canonical swap of the two
subtype presentations of the intersection. -/
theorem sisterIntersection_infinite {G : Type u} [Group G]
    (L S : Subgroup G) (hL : Infinite L) (hS : S.FiniteIndex) :
    Infinite (L.subgroupOf S) := by
  letI : Infinite L := hL
  letI : S.FiniteIndex := hS
  let K : Subgroup L := S.subgroupOf L
  letI : K.FiniteIndex := Subgroup.instFiniteIndex_subgroupOf S L
  have hKinf : Infinite K := by
    apply not_finite_iff_infinite.mp
    intro hKfinite
    letI : Finite K := hKfinite
    letI : Finite L :=
      (Subgroup.finite_iff_finite_and_finiteIndex K).mpr
        ⟨inferInstance, inferInstance⟩
    exact Infinite.false (inferInstance : Infinite L)
  letI : Infinite K := hKinf
  exact Infinite.of_injective (subgroupOfSwapMulEquiv L S)
    (subgroupOfSwapMulEquiv L S).injective

/-- If `L` has infinite index in the ambient group and `S` has finite
index, then the same literal intersection has infinite index in `S`.  This
is the group-theoretic infinite-volume bookkeeping used before applying the
compact-core theorem. -/
theorem sisterIntersection_index_eq_zero {G : Type u} [Group G]
    (L S : Subgroup G) (hL : L.index = 0) (hS : S.FiniteIndex) :
    (L.subgroupOf S).index = 0 := by
  letI : S.FiniteIndex := hS
  have hS0 : S.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  have hInf : (L ⊓ S).index = 0 := by
    rw [← Subgroup.relIndex_top_right]
    apply Subgroup.relIndex_eq_zero_of_le_left inf_le_left
    simpa only [Subgroup.relIndex_top_right] using hL
  have hRel : (L ⊓ S).relIndex S = 0 := by
    have hprod : (L ⊓ S).relIndex S * S.index = 0 := by
      rw [Subgroup.relIndex_mul_index inf_le_right, hInf]
    exact (Nat.mul_eq_zero.mp hprod).resolve_right hS0
  change L.relIndex S = 0
  rw [← Subgroup.inf_relIndex_right L S]
  exact hRel

/-- Intersecting with a fixed subgroup of index at most `bound` supplies the
bounded-index witness as soon as that literal intersection has two integral
homology directions. -/
theorem boundedIndexTwoHomologyWitness_of_subgroupOf
    {G : Type u} [Group G] (L S : Subgroup G) [S.FiniteIndex]
    {bound : ℕ} (hS : S.index ≤ bound)
    (htwo : HasTwoIntegralHomologyDirections (S.subgroupOf L)) :
    BoundedIndexTwoHomologyWitness L bound := by
  let K : Subgroup L := S.subgroupOf L
  have hKfinite : K.FiniteIndex := by
    exact Subgroup.instFiniteIndex_subgroupOf S L
  have hS0 : S.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  have hKbound : K.index ≤ bound := by
    calc
      K.index = S.relIndex L := rfl
      _ ≤ S.relIndex ⊤ := Subgroup.relIndex_le_of_le_right le_top
        (by simpa only [Subgroup.relIndex_top_right] using hS0)
      _ = S.index := Subgroup.relIndex_top_right S
      _ ≤ bound := hS
  exact ⟨K, hKfinite, hKbound, htwo⟩

/-- Natural sister-side version of the preceding lemma. -/
theorem boundedIndexTwoHomologyWitness_of_sisterIntersection
    {G : Type u} [Group G] (L S : Subgroup G) [S.FiniteIndex]
    {bound : ℕ} (hS : S.index ≤ bound)
    (htwo : HasTwoIntegralHomologyDirections (L.subgroupOf S)) :
    BoundedIndexTwoHomologyWitness L bound := by
  apply boundedIndexTwoHomologyWitness_of_subgroupOf L S hS
  exact hasTwoIntegralHomologyDirections_of_mulEquiv
    (subgroupOfSwapMulEquiv L S).symm htwo

/-- Pointwise Betti-number form of the sister-intersection construction.
This is the shortest conversion needed for an actual representation image:
finite generation of the intersection and the index bound are derived from
the ambient image and the fixed finite-index sister subgroup. -/
theorem boundedIndexTwoHomologyWitness_of_sisterIntersection_betti
    {G : Type u} [Group G] (L S : Subgroup G)
    (hL : Group.FG L) [S.FiniteIndex]
    {bound : ℕ} (hS : S.index ≤ bound)
    (hbetti : 2 ≤ integralFirstBettiNumber (L.subgroupOf S)) :
    BoundedIndexTwoHomologyWitness L bound := by
  letI : Group.FG (L.subgroupOf S) :=
    sisterIntersection_fg L S hL inferInstance
  exact boundedIndexTwoHomologyWitness_of_sisterIntersection L S hS
    (hasTwoIntegralHomologyDirections_of_two_le_integralFirstBettiNumber
      (L.subgroupOf S) hbetti)

/-- The exact geometric assertion left by the paper's compact-core route
after fixing its sister subgroup.  All hypotheses shown here already occur
in the infinite-index exceptional branch; the conclusion concerns the
literal sister intersection rather than an existentially chosen cover. -/
def ExceptionalSisterIntersectionsHaveTwoHomology
    (S : Subgroup PSL3) : Prop :=
  ∀ L : Subgroup PSL3,
    Group.FG L → Infinite L → L ≠ ⊤ → L.index = 0 →
      (Subsingleton (Abelianization L) ∨
        Nat.card (Abelianization L) = 3) →
      HasTwoIntegralHomologyDirections (L.subgroupOf S)

/-- Literal integral-Betti-number form of the half-lives/half-dies output.
This is the conventional conclusion of the compact-core argument before
the already-formalized conversion from rank to a quotient onto `ℤ²`. -/
def ExceptionalSisterIntersectionsHaveBettiTwo
    (S : Subgroup PSL3) : Prop :=
  ∀ L : Subgroup PSL3,
    Group.FG L → Infinite L → L ≠ ⊤ → L.index = 0 →
      (Subsingleton (Abelianization L) ∨
        Nat.card (Abelianization L) = 3) →
      2 ≤ integralFirstBettiNumber (L.subgroupOf S)

/-- The conventional Betti-number statement implies the two-direction
intersection statement.  Finite generation of the intersection is derived,
not retained as geometric input. -/
theorem exceptionalSisterIntersectionsHaveTwoHomology_of_betti
    (S : Subgroup PSL3) (hSfinite : S.FiniteIndex)
    (hbetti : ExceptionalSisterIntersectionsHaveBettiTwo S) :
    ExceptionalSisterIntersectionsHaveTwoHomology S := by
  intro L hfg hinfinite hproper hindex hexceptional
  letI : Group.FG (L.subgroupOf S) :=
    sisterIntersection_fg L S hfg hSfinite
  exact hasTwoIntegralHomologyDirections_of_two_le_integralFirstBettiNumber
    (L.subgroupOf S)
    (hbetti L hfg hinfinite hproper hindex hexceptional)

/-- A fixed sister subgroup of index at most `bound`, together with the
literal half-lives/half-dies conclusion on every exceptional intersection,
implies the formerly existential compact-core interface. -/
theorem infiniteIndexExceptionalSubgroupsHaveBoundedTwoHomology_of_sister
    {bound : ℕ} (S : Subgroup PSL3) (hSfinite : S.FiniteIndex)
    (hSindex : S.index ≤ bound)
    (hintersection : ExceptionalSisterIntersectionsHaveTwoHomology S) :
    InfiniteIndexExceptionalSubgroupsHaveBoundedTwoHomology bound := by
  letI : S.FiniteIndex := hSfinite
  intro L hfg hinfinite hproper hindex hexceptional
  exact boundedIndexTwoHomologyWitness_of_sisterIntersection L S hSindex
    (hintersection L hfg hinfinite hproper hindex hexceptional)

/-- The numerical specialization used in Theorem 7.1. -/
theorem infiniteIndexExceptionalSubgroupsHaveBoundedTwoHomology_twelve_of_sister
    (S : Subgroup PSL3) (hSfinite : S.FiniteIndex)
    (hSindex : S.index ≤ 12)
    (hintersection : ExceptionalSisterIntersectionsHaveTwoHomology S) :
    InfiniteIndexExceptionalSubgroupsHaveBoundedTwoHomology 12 :=
  infiniteIndexExceptionalSubgroupsHaveBoundedTwoHomology_of_sister
    S hSfinite hSindex hintersection

/-- Final compact-core conversion with the only residual geometric
conclusion stated as `b₁(L ∩ S) ≥ 2`. -/
theorem infiniteIndexExceptionalSubgroupsHaveBoundedTwoHomology_twelve_of_sister_betti
    (S : Subgroup PSL3) (hSfinite : S.FiniteIndex)
    (hSindex : S.index ≤ 12)
    (hbetti : ExceptionalSisterIntersectionsHaveBettiTwo S) :
    InfiniteIndexExceptionalSubgroupsHaveBoundedTwoHomology 12 :=
  infiniteIndexExceptionalSubgroupsHaveBoundedTwoHomology_twelve_of_sister
    S hSfinite hSindex
    (exceptionalSisterIntersectionsHaveTwoHomology_of_betti
      S hSfinite hbetti)

end

end Submission.Section7SisterIntersectionCompactCore
