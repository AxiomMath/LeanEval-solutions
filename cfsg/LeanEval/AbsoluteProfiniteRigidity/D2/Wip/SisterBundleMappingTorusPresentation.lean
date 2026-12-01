module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SisterBundleMappingTorus
public import Mathlib.GroupTheory.PresentedGroup

@[expose] public section

/-!
# A presentation of the sister free-by-cyclic group

This file identifies the explicit semidirect-product model of the sister
bundle with its standard mapping-torus presentation.  It leaves the separate
Reidemeister--Schreier calculation inside the ambient Bianchi group as a
finite presentation-comparison problem.
-/

namespace Submission.SisterBundleMappingTorusPresentation

open Submission.SisterBundleMappingTorus

noncomputable section

inductive MappingTorusGenerator
  | a
  | b
  | t
  deriving DecidableEq

open MappingTorusGenerator

abbrev freeA : FreeGroup MappingTorusGenerator := FreeGroup.of a
abbrev freeB : FreeGroup MappingTorusGenerator := FreeGroup.of b
abbrev freeT : FreeGroup MappingTorusGenerator := FreeGroup.of t

abbrev freePhiA : FreeGroup MappingTorusGenerator :=
  freeA ^ (-3 : ℤ) * freeB⁻¹

abbrev freePhiB : FreeGroup MappingTorusGenerator := freeA

/-- The two mapping-torus relations `t a t⁻¹ = φ(a)` and
`t b t⁻¹ = φ(b)`. -/
def mappingTorusRelations : Set (FreeGroup MappingTorusGenerator) :=
  {freeT * freeA * freeT⁻¹ * freePhiA⁻¹,
    freeT * freeB * freeT⁻¹ * freePhiB⁻¹}

abbrev MappingTorusPresentedGroup :=
  PresentedGroup mappingTorusRelations

abbrev presentedA : MappingTorusPresentedGroup := PresentedGroup.of a
abbrev presentedB : MappingTorusPresentedGroup := PresentedGroup.of b
abbrev presentedT : MappingTorusPresentedGroup := PresentedGroup.of t

theorem presented_conj_a :
    presentedT * presentedA * presentedT⁻¹ =
      presentedA ^ (-3 : ℤ) * presentedB⁻¹ := by
  apply eq_of_mul_inv_eq_one
  exact PresentedGroup.one_of_mem (by
    simp [mappingTorusRelations])

theorem presented_conj_b :
    presentedT * presentedB * presentedT⁻¹ = presentedA := by
  apply eq_of_mul_inv_eq_one
  exact PresentedGroup.one_of_mem (by
    simp [mappingTorusRelations])

/-- Images of the presentation generators in the explicit semidirect
product. -/
def generatorToCyclicCover : MappingTorusGenerator → CyclicCoverGroup 1
  | a => SemidirectProduct.inl fibreGeneratorA
  | b => SemidirectProduct.inl fibreGeneratorB
  | t => SemidirectProduct.inr (Multiplicative.ofAdd 1)

theorem generatorToCyclicCover_relations :
    ∀ r ∈ mappingTorusRelations,
      FreeGroup.lift generatorToCyclicCover r = 1 := by
  intro r hr
  simp only [mappingTorusRelations, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    change
      (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) *
          SemidirectProduct.inl fibreGeneratorA *
          (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)))⁻¹) *
        (SemidirectProduct.inl
          (fibreGeneratorA ^ (-3 : ℤ) * fibreGeneratorB⁻¹))⁻¹ = 1
    rw [← map_inv (SemidirectProduct.inr :
      Multiplicative ℤ →* CyclicCoverGroup 1),
      ← SemidirectProduct.inl_aut]
    simp [zpowersHom_apply, sisterMonodromyAut, sisterMonodromyHom,
      fibreGeneratorA, fibreGeneratorB]
    exact mul_inv_cancel _
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    change
      (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) *
          SemidirectProduct.inl fibreGeneratorB *
          (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)))⁻¹) *
        (SemidirectProduct.inl fibreGeneratorA)⁻¹ = 1
    rw [← map_inv (SemidirectProduct.inr :
      Multiplicative ℤ →* CyclicCoverGroup 1),
      ← SemidirectProduct.inl_aut]
    simp [zpowersHom_apply, sisterMonodromyAut, sisterMonodromyHom,
      fibreGeneratorA, fibreGeneratorB]
    exact mul_inv_cancel _

/-- The homomorphism from the mapping-torus presentation to the explicit
semidirect product. -/
def presentedToCyclicCover :
    MappingTorusPresentedGroup →* CyclicCoverGroup 1 :=
  PresentedGroup.toGroup generatorToCyclicCover_relations

/-- The free fibre maps to the presented `a,b` subgroup. -/
def fibreToPresented : FibreGroup →* MappingTorusPresentedGroup :=
  FreeGroup.lift ![presentedA, presentedB]

/-- The base copy of `ℤ` maps to powers of the stable letter. -/
def baseToPresented : Multiplicative ℤ →* MappingTorusPresentedGroup :=
  zpowersHom MappingTorusPresentedGroup presentedT

@[simp] theorem baseToPresented_apply (n : Multiplicative ℤ) :
    baseToPresented n = presentedT ^ n.toAdd := rfl

theorem fibreToPresented_monodromy :
    fibreToPresented.comp sisterMonodromyAut.toMonoidHom =
      (MulAut.conj presentedT).toMonoidHom.comp fibreToPresented := by
  apply FreeGroup.ext_hom
  intro i
  fin_cases i
  · simpa [fibreToPresented, sisterMonodromyAut, sisterMonodromyHom,
      fibreGeneratorA, fibreGeneratorB, MulAut.conj_apply] using
        presented_conj_a.symm
  · simpa [fibreToPresented, sisterMonodromyAut, sisterMonodromyHom,
      fibreGeneratorA, fibreGeneratorB, MulAut.conj_apply] using
        presented_conj_b.symm

theorem fibreToPresented_monodromy_apply (x : FibreGroup) :
    fibreToPresented (sisterMonodromyAut x) =
      presentedT * fibreToPresented x * presentedT⁻¹ := by
  exact DFunLike.congr_fun fibreToPresented_monodromy x

theorem fibreToPresented_monodromy_inv_apply (x : FibreGroup) :
    fibreToPresented (sisterMonodromyAut⁻¹ x) =
      presentedT⁻¹ * fibreToPresented x * presentedT := by
  have h : fibreToPresented x =
      presentedT * fibreToPresented (sisterMonodromyAut⁻¹ x) *
        presentedT⁻¹ := by
    simpa using
      fibreToPresented_monodromy_apply (sisterMonodromyAut⁻¹ x)
  calc
    fibreToPresented (sisterMonodromyAut⁻¹ x) =
        presentedT⁻¹ *
          (presentedT * fibreToPresented (sisterMonodromyAut⁻¹ x) *
            presentedT⁻¹) * presentedT := by group
    _ = presentedT⁻¹ * fibreToPresented x * presentedT := by rw [← h]

theorem fibreToPresented_monodromy_zpow_apply
    (n : ℤ) (x : FibreGroup) :
    fibreToPresented ((sisterMonodromyAut ^ n) x) =
      presentedT ^ n * fibreToPresented x * (presentedT ^ n)⁻¹ := by
  induction n using Int.induction_on generalizing x with
  | zero => simp
  | succ n ih =>
      rw [zpow_add_one, MulAut.mul_apply, zpow_add_one, ih,
        fibreToPresented_monodromy_apply]
      group
  | pred n ih =>
      rw [zpow_sub_one, MulAut.mul_apply, zpow_sub_one, ih,
        fibreToPresented_monodromy_inv_apply]
      group

theorem cyclicCoverLiftCompatibility (g : Multiplicative ℤ) :
    fibreToPresented.comp
        ((zpowersHom (MulAut FibreGroup) (sisterMonodromyAut ^ 1)) g).toMonoidHom =
      (MulAut.conj (baseToPresented g)).toMonoidHom.comp fibreToPresented := by
  apply MonoidHom.ext
  intro x
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply, baseToPresented_apply, zpowersHom_apply, pow_one]
  exact fibreToPresented_monodromy_zpow_apply g.toAdd x

/-- The inverse homomorphism, obtained from the universal property of the
semidirect product. -/
def cyclicCoverToPresented :
    CyclicCoverGroup 1 →* MappingTorusPresentedGroup :=
  SemidirectProduct.lift fibreToPresented baseToPresented
    cyclicCoverLiftCompatibility

theorem presentedToCyclicCover_comp_fibreToPresented :
    presentedToCyclicCover.comp fibreToPresented = SemidirectProduct.inl := by
  apply FreeGroup.ext_hom
  intro i
  fin_cases i <;>
    rfl

theorem presentedToCyclicCover_comp_baseToPresented :
    presentedToCyclicCover.comp baseToPresented = SemidirectProduct.inr := by
  apply MonoidHom.ext
  intro n
  simp only [MonoidHom.comp_apply, baseToPresented_apply, map_zpow,
    presentedToCyclicCover, PresentedGroup.toGroup.of,
    generatorToCyclicCover]
  change
    (SemidirectProduct.inr (Multiplicative.ofAdd 1) : CyclicCoverGroup 1) ^
        n.toAdd = SemidirectProduct.inr n
  rw [← map_zpow]
  congr 1
  apply Multiplicative.toAdd.injective
  simp

theorem cyclicCover_rightInverse :
    Function.RightInverse cyclicCoverToPresented presentedToCyclicCover := by
  intro x
  suffices h : presentedToCyclicCover.comp cyclicCoverToPresented =
      MonoidHom.id (CyclicCoverGroup 1) by
    exact DFunLike.congr_fun h x
  apply SemidirectProduct.hom_ext
  · apply MonoidHom.ext
    intro n
    change presentedToCyclicCover
      (cyclicCoverToPresented (SemidirectProduct.inl n)) =
        SemidirectProduct.inl n
    rw [cyclicCoverToPresented, SemidirectProduct.lift_inl]
    exact DFunLike.congr_fun
      presentedToCyclicCover_comp_fibreToPresented n
  · apply MonoidHom.ext
    intro g
    change presentedToCyclicCover
      (cyclicCoverToPresented (SemidirectProduct.inr g)) =
        SemidirectProduct.inr g
    rw [cyclicCoverToPresented, SemidirectProduct.lift_inr]
    exact DFunLike.congr_fun
      presentedToCyclicCover_comp_baseToPresented g

theorem cyclicCover_leftInverse :
    Function.LeftInverse cyclicCoverToPresented presentedToCyclicCover := by
  intro x
  suffices h : cyclicCoverToPresented.comp presentedToCyclicCover =
      MonoidHom.id MappingTorusPresentedGroup by
    exact DFunLike.congr_fun h x
  apply PresentedGroup.ext
  intro g
  cases g with
  | a => rfl
  | b => rfl
  | t => rfl

/-- The standard mapping-torus presentation is isomorphic to the explicit
free-by-cyclic sister bundle group. -/
def mappingTorusPresentedGroupEquivCyclicCover :
    MappingTorusPresentedGroup ≃* CyclicCoverGroup 1 :=
  MulEquiv.ofBijective presentedToCyclicCover ⟨
    cyclicCover_leftInverse.injective,
    cyclicCover_rightInverse.surjective⟩

end

end Submission.SisterBundleMappingTorusPresentation
