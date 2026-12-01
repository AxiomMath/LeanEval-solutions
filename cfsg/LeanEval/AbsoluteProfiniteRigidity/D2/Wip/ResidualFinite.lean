module

public import LeanEval.AbsoluteProfiniteRigidity.ChallengeDeps
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Norm

@[expose] public section

open Group Polynomial

noncomputable section

namespace Submission

/-- A residually finite group remains residually finite after quotienting by its center. -/
theorem residuallyFinite_quotient_center
    {G : Type*} [Group G] [ResiduallyFinite G] :
    ResiduallyFinite (G ⧸ Subgroup.center G) := by
  apply residuallyFinite_of_forall_exists_finite_monoidHom
  intro q hq
  induction q using QuotientGroup.induction_on with
  | _ g =>
    have hg : g ∉ Subgroup.center G := by
      intro hg
      exact hq ((QuotientGroup.eq_one_iff g).2 hg)
    rw [Subgroup.mem_center_iff] at hg
    push Not at hg
    obtain ⟨x, hx⟩ := hg
    obtain ⟨N, hN⟩ :=
      exists_finiteIndexNormalSubgroup_of_residuallyFinite (x * g) (g * x) hx
    let f : G →* G ⧸ N.toSubgroup := QuotientGroup.mk' N.toSubgroup
    let Q := G ⧸ N.toSubgroup
    let C : Subgroup Q := Subgroup.center Q
    let p : Q →* Q ⧸ C := QuotientGroup.mk' C
    have hcenter : Subgroup.center G ≤ C.comap f := by
      intro z hz
      rw [Subgroup.mem_comap, Subgroup.mem_center_iff]
      intro y
      obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective N.toSubgroup y
      change f w * f z = f z * f w
      simpa only [map_mul] using congrArg f (Subgroup.mem_center_iff.mp hz w)
    have hker : Subgroup.center G ≤ (p.comp f).ker := by
      intro z hz
      rw [MonoidHom.mem_ker]
      exact (QuotientGroup.eq_one_iff (f z)).2 (hcenter hz)
    let φ : (G ⧸ Subgroup.center G) →* (Q ⧸ C) :=
      QuotientGroup.lift (Subgroup.center G) (p.comp f) hker
    refine ⟨Q ⧸ C, inferInstance, inferInstance, φ, ?_⟩
    intro hφ
    have hfgCenter : f g ∈ C := by
      apply (QuotientGroup.eq_one_iff (f g)).1
      exact hφ
    apply hN
    change f (x * g) = f (g * x)
    simpa only [map_mul] using Subgroup.mem_center_iff.mp hfgCenter (f x)

/-- If a commutative ring has finite quotients and infinitely many ideals, then its special
linear groups are residually finite. -/
theorem residuallyFinite_specialLinearGroup_of_infinite_ideal
    {n R : Type*} [DecidableEq n] [Fintype n] [CommRing R]
    [Ring.HasFiniteQuotients R] [Infinite (Ideal R)] :
    ResiduallyFinite (Matrix.SpecialLinearGroup n R) := by
  apply residuallyFinite_of_forall_exists_finite_monoidHom
  intro g hg
  have hg' : ¬ ∀ i j, g i j = (1 : Matrix n n R) i j := fun h =>
    hg ((Matrix.SpecialLinearGroup.ext_iff g 1).2 h)
  push Not at hg'
  obtain ⟨i, j, hij⟩ := hg'
  let x : R := g i j - (1 : Matrix n n R) i j
  have hx : x ≠ 0 := sub_ne_zero.mpr hij
  have hs : ({I : Ideal R | x ∈ I} ∪ {⊥}).Finite :=
    (Ring.HasFiniteQuotients.finite_setOfPred_mem x hx).union
      (Set.finite_singleton (⊥ : Ideal R))
  obtain ⟨I, hI⟩ := hs.exists_notMem
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, not_or] at hI
  letI : Finite (R ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient hI.2
  let f : Matrix.SpecialLinearGroup n R →*
      Matrix.SpecialLinearGroup n (R ⧸ I) :=
    Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk I)
  refine ⟨Matrix.SpecialLinearGroup n (R ⧸ I), inferInstance, inferInstance, f, ?_⟩
  intro hfg
  have hentry := congrArg
    (fun A : Matrix.SpecialLinearGroup n (R ⧸ I) => (A : Matrix n n (R ⧸ I)) i j) hfg
  apply hI.1
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  change Ideal.Quotient.mk I (g i j - (1 : Matrix n n R) i j) = 0
  rw [map_sub]
  apply sub_eq_zero.mpr
  have hentry' : Ideal.Quotient.mk I (g i j) =
      (1 : Matrix n n (R ⧸ I)) i j := by
    simpa only [f, Matrix.SpecialLinearGroup.map_apply_coe,
      RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.SpecialLinearGroup.coe_one] using hentry
  have honeMatrix : (Ideal.Quotient.mk I).mapMatrix (1 : Matrix n n R) =
      (1 : Matrix n n (R ⧸ I)) :=
    (Ideal.Quotient.mk I).mapMatrix.map_one
  have hone := congrFun (congrFun honeMatrix i) j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply] at hone
  exact hentry'.trans hone.symm

/-- Special linear groups over the ring of integers of a number field are residually finite. -/
theorem residuallyFinite_specialLinearGroup_ringOfIntegers
    {n K : Type*} [DecidableEq n] [Fintype n] [Field K] [NumberField K] :
    ResiduallyFinite
      (Matrix.SpecialLinearGroup n (NumberField.RingOfIntegers K)) := by
  letI : Module.Finite ℤ (NumberField.RingOfIntegers K) :=
    Module.Finite.iff_addGroup_fg.mpr inferInstance
  letI : Ring.HasFiniteQuotients (NumberField.RingOfIntegers K) := inferInstance
  letI : Infinite (Ideal (NumberField.RingOfIntegers K)) := by
    obtain ⟨I, hI0, hI1⟩ :=
      Ring.not_isField_iff_exists_ideal_bot_lt_and_lt_top.mp
        (NumberField.RingOfIntegers.not_isField K)
    exact Infinite.of_injective (fun m : ℕ => I ^ m)
      (pow_injective_of_not_isUnit
        (Ideal.isUnit_iff.not.mpr (ne_of_lt hI1)) (ne_of_gt hI0))
  exact residuallyFinite_specialLinearGroup_of_infinite_ideal

/-- Projective special linear groups over the ring of integers of a number field are residually
finite. -/
theorem residuallyFinite_projectiveSpecialLinearGroup_ringOfIntegers
    {n K : Type*} [DecidableEq n] [Fintype n] [Field K] [NumberField K] :
    ResiduallyFinite
      (Matrix.ProjectiveSpecialLinearGroup n (NumberField.RingOfIntegers K)) := by
  letI : ResiduallyFinite
      (Matrix.SpecialLinearGroup n (NumberField.RingOfIntegers K)) :=
    residuallyFinite_specialLinearGroup_ringOfIntegers
  exact residuallyFinite_quotient_center

/-- The residual-finiteness conjunct needed for every `BianchiGroup d`. -/
theorem bianchiGroup_residuallyFinite (d : ℕ) :
    ResiduallyFinite (AbsoluteProfiniteRigidity.BianchiGroup d) := by
  letI : NumberField (SplittingField (X ^ 2 + C (d : ℚ))) :=
    NumberField.of_module_finite ℚ _
  exact residuallyFinite_projectiveSpecialLinearGroup_ringOfIntegers

end Submission
