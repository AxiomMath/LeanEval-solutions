module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7SisterIntersectionRightHomSplit
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

@[expose] public section

/-!
# The commutative case of the sister-intersection homology obstruction

The free-by-cyclic sister group has no nontrivial element of finite order.
Its finitely generated commutative subgroups are therefore free abelian.
The exceptional ambient abelianization rules out a cyclic sister
intersection, so any commutative intersection has two homology directions.
-/

open Group

namespace Submission.Section7SisterCommutativeHomology

open Submission.BianchiPresentationGenerators
open Submission.Section7PowerAbelianizationWitness
open Submission.Section7SisterHolonomyFaithful
open Submission.Section7SisterIntersectionAlgebraicReduction
open Submission.Section7SisterIntersectionFibreReduction
open Submission.Section7SisterIntersectionRightHomSplit
open Submission.SisterBundleMappingTorus

noncomputable section

/-- Every finite-order element of a sister cyclic cover is trivial. -/
theorem cyclicCover_eq_one_of_isOfFinOrder {d : ℕ}
    (x : CyclicCoverGroup d) (hx : IsOfFinOrder x) : x = 1 := by
  have hr : x.right = 1 :=
    ((SemidirectProduct.rightHom : CyclicCoverGroup d →*
      Multiplicative ℤ).isOfFinOrder hx).eq_one'
  have hxl : SemidirectProduct.inl x.left = x := by
    simpa only [hr, map_one, mul_one] using
      SemidirectProduct.inl_left_mul_inr_right x
  have hl : IsOfFinOrder x.left := by
    apply (SemidirectProduct.inl_injective.isOfFinOrder_iff
      (f := (SemidirectProduct.inl : FibreGroup →* CyclicCoverGroup d))).mp
    rwa [hxl]
  rw [← hxl, hl.eq_one', map_one]

/-- A commutative subgroup of a sister cyclic cover is torsion-free. -/
theorem cyclicCoverSubgroup_isMulTorsionFree {d : ℕ}
    (K : Subgroup (CyclicCoverGroup d)) (hcomm : IsMulCommutative K) :
    IsMulTorsionFree K := by
  letI : IsMulCommutative K := hcomm
  letI : CommGroup K := IsMulCommutative.instCommGroup
  apply IsMulTorsionFree.of_not_isOfFinOrder
  intro x hx hfinite
  apply hx
  apply Subtype.ext
  exact cyclicCover_eq_one_of_isOfFinOrder (x : CyclicCoverGroup d)
    (K.subtype.isOfFinOrder hfinite)

/-- A finitely generated torsion-free abelian group which is not cyclic
surjects onto the rank-two integral lattice. -/
theorem hasTwoIntegralHomologyDirections_of_commGroup_of_not_isCyclic
    (G : Type*) [CommGroup G] [Group.FG G] [IsMulTorsionFree G]
    (hnotcyclic : ¬ IsCyclic G) : HasTwoIntegralHomologyDirections G := by
  let A := Additive G
  letI : AddGroup.FG A := AddGroup.fg_iff_mul_fg.mpr inferInstance
  letI : Module.Finite ℤ A := AddMonoid.FG.to_moduleFinite_int
  letI : IsAddTorsionFree A := inferInstance
  letI : HasUniqueDiv A :=
    ⟨fun n hn a b h ↦ (AddCommute.all a b).eq_of_nsmul_eq_nsmul hn h⟩
  letI : Module.Free ℤ A := Module.free_iff_isTorsionFree.mpr inferInstance
  have hrank : 2 ≤ Module.finrank ℤ A := by
    by_contra h
    have hcases : Module.finrank ℤ A = 0 ∨ Module.finrank ℤ A = 1 := by omega
    rcases hcases with hzero | hone
    · have hsub : Subsingleton A := Module.finrank_zero_iff.mp hzero
      letI : Subsingleton G :=
        ⟨fun x y ↦ Additive.ofMul.injective (hsub.elim _ _)⟩
      exact hnotcyclic inferInstance
    · obtain ⟨e⟩ := Module.nonempty_linearEquiv_of_finrank_eq_one hone
      let em : Multiplicative ℤ ≃* G := e.toAddEquiv.toMultiplicative
      exact hnotcyclic (isCyclic_of_surjective em.toMonoidHom em.surjective)
  let b := Module.finBasis ℤ A
  let restrict : (Fin (Module.finrank ℤ A) → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) :=
    LinearMap.pi (fun i : Fin 2 ↦
      (LinearMap.proj (R := ℤ) (Fin.castLE hrank i) :
        (Fin (Module.finrank ℤ A) → ℤ) →ₗ[ℤ] ℤ))
  have hrestrict : Function.Surjective restrict := by
    let ι : Fin 2 → Fin (Module.finrank ℤ A) := Fin.castLE hrank
    have hι : Function.Injective ι := Fin.castLE_injective hrank
    intro y
    refine ⟨Function.extend ι y 0, ?_⟩
    funext i
    exact hι.extend_apply y 0 i
  let coordinates : A →ₗ[ℤ] (Fin 2 → ℤ) :=
    restrict.comp b.equivFun.toLinearMap
  have hcoordinates : Function.Surjective coordinates :=
    hrestrict.comp b.equivFun.surjective
  let q : G →* Multiplicative (Fin 2 → ℤ) :=
    AddMonoidHom.toMultiplicativeRight coordinates.toAddMonoidHom
  have hq : Function.Surjective q := by
    intro y
    obtain ⟨x, hx⟩ := hcoordinates y.toAdd
    exact ⟨x.toMul, congrArg Multiplicative.ofAdd hx⟩
  exact ⟨q.comp Abelianization.equivOfComm.symm.toMonoidHom,
    hq.comp Abelianization.equivOfComm.symm.surjective⟩

/-- The commutative sister intersection of an infinite finitely generated
exceptional subgroup has two integral homology directions. -/
theorem sisterIntersection_hasTwo_of_commutative
    (L : Subgroup PSL3) (hfg : Group.FG L) (hinfinite : Infinite L)
    (hexceptional : Subsingleton (Abelianization L) ∨
      Nat.card (Abelianization L) = 3)
    (hcomm : IsMulCommutative
      (cyclicCoverModelIntersection cyclicCoverToHolonomy_bijective L)) :
    HasTwoIntegralHomologyDirections
      (cyclicCoverModelIntersection cyclicCoverToHolonomy_bijective L) := by
  let K := cyclicCoverModelIntersection cyclicCoverToHolonomy_bijective L
  letI : Group.FG K := cyclicCoverModelIntersection_fg L hfg
  letI : IsMulCommutative K := hcomm
  letI : CommGroup K := IsMulCommutative.instCommGroup
  letI : IsMulTorsionFree K := cyclicCoverSubgroup_isMulTorsionFree K hcomm
  exact hasTwoIntegralHomologyDirections_of_commGroup_of_not_isCyclic K
    (cyclicCoverModelIntersection_not_isCyclic_of_exceptional
      L hinfinite hexceptional)

end

end Submission.Section7SisterCommutativeHomology
