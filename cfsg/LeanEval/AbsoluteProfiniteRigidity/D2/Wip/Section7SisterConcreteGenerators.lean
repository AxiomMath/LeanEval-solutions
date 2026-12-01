module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7SisterReductionSurjective
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SisterBundleMappingTorusPresentation

@[expose] public section

/-!
# Concrete holonomy generators for the figure-eight sister subgroup

This file packages the standard `m003` holonomy matrices over the
Eisenstein integers and checks their defining one-relator presentation and
their landing in the finite-index sister subgroup.
-/

namespace Submission.Section7SisterConcreteGenerators

open Matrix
open Submission.BianchiPresentationGenerators
open Submission.Section7ModelRepresentation
open Submission.Section7SisterFiniteIndex
open Submission.SisterBundleMappingTorus
open Submission.SisterBundleMappingTorusPresentation

noncomputable section

/-- The standard stable-letter holonomy matrix for the sister manifold. -/
def holonomyTMatrix : Matrix (Fin 2) (Fin 2) R3 :=
  !![-2 * omega, 2 * omega - 1; -1, omega]

theorem holonomyTMatrix_det : holonomyTMatrix.det = 1 := by
  rw [Matrix.det_fin_two]
  simp [holonomyTMatrix]
  linear_combination -2 * omega_sq

/-- The standard second holonomy matrix for the sister manifold. -/
def holonomyCMatrix : Matrix (Fin 2) (Fin 2) R3 :=
  !![0, 1; -1, 2 - omega]

theorem holonomyCMatrix_det : holonomyCMatrix.det = 1 := by
  rw [Matrix.det_fin_two]
  simp [holonomyCMatrix]

/-- The stable-letter holonomy lifted to `SL₂` over the Eisenstein ring. -/
def holonomyTLift : SL3 :=
  ⟨holonomyTMatrix, holonomyTMatrix_det⟩

/-- The second holonomy generator lifted to `SL₂` over the Eisenstein ring. -/
def holonomyCLift : SL3 :=
  ⟨holonomyCMatrix, holonomyCMatrix_det⟩

@[simp] theorem holonomyTLift_coe :
    ((holonomyTLift : SL3) : Matrix (Fin 2) (Fin 2) R3) =
      holonomyTMatrix := rfl

@[simp] theorem holonomyCLift_coe :
    ((holonomyCLift : SL3) : Matrix (Fin 2) (Fin 2) R3) =
      holonomyCMatrix := rfl

theorem reductionHom_holonomyTLift :
    reductionHom holonomyTLift = orderFiveSL := by
  unfold reductionHom specialLinearModelHom
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  rw [Matrix.SpecialLinearGroup.map_apply_coe, holonomyTLift_coe]
  fin_cases i <;> fin_cases j <;>
    simp [holonomyTMatrix, orderFiveSL, orderFiveMatrix,
      map_ofNat, CharTwo.neg_eq, CharTwo.ofNat_eq_mod]

theorem reductionHom_holonomyCLift :
    reductionHom holonomyCLift = orderFiveSL := by
  unfold reductionHom specialLinearModelHom
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  rw [Matrix.SpecialLinearGroup.map_apply_coe, holonomyCLift_coe]
  fin_cases i <;> fin_cases j <;>
    simp [holonomyCMatrix, orderFiveSL, orderFiveMatrix,
      map_ofNat, CharTwo.neg_eq, CharTwo.ofNat_eq_mod]

/-- The standard `m003` one-relator word is satisfied by the concrete
holonomy matrices. -/
theorem holonomy_relation :
    holonomyTLift * holonomyCLift * holonomyTLift ^ (-2 : ℤ) *
        holonomyCLift * holonomyTLift * holonomyCLift ^ 3 = 1 := by
  have homega4 : omega ^ 4 = -omega := by
    calc
      omega ^ 4 = omega ^ 3 * omega := by ring
      _ = -omega := by rw [omega_cube]; ring
  have homega5 : omega ^ 5 = 1 - omega := by
    calc
      omega ^ 5 = omega ^ 3 * omega ^ 2 := by ring
      _ = 1 - omega := by rw [omega_cube, omega_sq]; ring
  have homega6 : omega ^ 6 = 1 := by
    calc
      omega ^ 6 = (omega ^ 3) ^ 2 := by ring
      _ = 1 := by rw [omega_cube]; ring
  have homega7 : omega ^ 7 = omega := by
    calc
      omega ^ 7 = omega ^ 6 * omega := by ring
      _ = omega := by rw [homega6]; ring
  have homega8 : omega ^ 8 = omega - 1 := by
    calc
      omega ^ 8 = omega ^ 6 * omega ^ 2 := by ring
      _ = omega - 1 := by rw [homega6, omega_sq]; ring
  have homega9 : omega ^ 9 = -1 := by
    calc
      omega ^ 9 = (omega ^ 3) ^ 3 := by ring
      _ = -1 := by rw [omega_cube]; ring
  have hneg : holonomyTLift ^ (-2 : ℤ) = (holonomyTLift⁻¹) ^ 2 := by
    rw [show (-2 : ℤ) = Int.negSucc 1 by rfl, zpow_negSucc]
    simp [inv_pow]
  rw [hneg]
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two_of, pow_succ,
      holonomyTLift_coe, holonomyCLift_coe,
      holonomyTMatrix, holonomyCMatrix,
      Matrix.mul_apply] <;>
    ring_nf <;>
    simp [omega_sq, omega_cube, homega4, homega5, homega6,
      homega7, homega8, homega9] <;>
    ring

theorem holonomyTLift_mem_sisterSL : holonomyTLift ∈ sisterSL := by
  change reductionHom holonomyTLift ∈ Subgroup.zpowers orderFiveSL
  rw [reductionHom_holonomyTLift]
  exact Subgroup.mem_zpowers _

theorem holonomyCLift_mem_sisterSL : holonomyCLift ∈ sisterSL := by
  change reductionHom holonomyCLift ∈ Subgroup.zpowers orderFiveSL
  rw [reductionHom_holonomyCLift]
  exact Subgroup.mem_zpowers _

def holonomyT : sisterSubgroup :=
  ⟨project holonomyTLift,
    ⟨holonomyTLift, holonomyTLift_mem_sisterSL, rfl⟩⟩

def holonomyC : sisterSubgroup :=
  ⟨project holonomyCLift,
    ⟨holonomyCLift, holonomyCLift_mem_sisterSL, rfl⟩⟩

theorem holonomy_relation_in_sisterSubgroup :
    holonomyT * holonomyC * holonomyT ^ (-2 : ℤ) *
        holonomyC * holonomyT * holonomyC ^ 3 = 1 := by
  apply Subtype.ext
  change project
      (holonomyTLift * holonomyCLift * holonomyTLift ^ (-2 : ℤ) *
        holonomyCLift * holonomyTLift * holonomyCLift ^ 3) = project 1
  rw [holonomy_relation]

/-- The one-relator identity rewritten as the first mapping-torus
conjugation relation.  The eliminated second fibre generator is
`t⁻¹ c t`. -/
theorem holonomy_conj_c :
    holonomyT * holonomyC * holonomyT⁻¹ =
      holonomyC ^ (-3 : ℤ) *
        (holonomyT⁻¹ * holonomyC * holonomyT)⁻¹ := by
  apply eq_of_mul_inv_eq_one
  calc
    (holonomyT * holonomyC * holonomyT⁻¹) *
        (holonomyC ^ (-3 : ℤ) *
          (holonomyT⁻¹ * holonomyC * holonomyT)⁻¹)⁻¹ =
      holonomyT * holonomyC * holonomyT ^ (-2 : ℤ) *
        holonomyC * holonomyT * holonomyC ^ 3 := by group
    _ = 1 := holonomy_relation_in_sisterSubgroup

/-- The eliminated fibre generator satisfies the second mapping-torus
conjugation relation. -/
theorem holonomy_conj_eliminated_c :
    holonomyT * (holonomyT⁻¹ * holonomyC * holonomyT) * holonomyT⁻¹ =
      holonomyC := by
  group

/-- Images of the standard three mapping-torus generators under the
concrete sister holonomy. -/
def mappingTorusGeneratorToHolonomy :
    MappingTorusGenerator → sisterSubgroup
  | .a => holonomyC
  | .b => holonomyT⁻¹ * holonomyC * holonomyT
  | .t => holonomyT

theorem mappingTorusGeneratorToHolonomy_relations :
    ∀ r ∈ mappingTorusRelations,
      FreeGroup.lift mappingTorusGeneratorToHolonomy r = 1 := by
  intro r hr
  simp only [mappingTorusRelations, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl
  · simp only [map_mul, map_inv, map_zpow, FreeGroup.lift_apply_of]
    change
      (holonomyT * holonomyC * holonomyT⁻¹) *
        (holonomyC ^ (-3 : ℤ) *
          (holonomyT⁻¹ * holonomyC * holonomyT)⁻¹)⁻¹ = 1
    rw [holonomy_conj_c]
    group
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    change
      (holonomyT * (holonomyT⁻¹ * holonomyC * holonomyT) *
          holonomyT⁻¹) * holonomyC⁻¹ = 1
    rw [holonomy_conj_eliminated_c]
    simp

/-- The homomorphism from the standard sister mapping-torus presentation
to its concrete holonomy inside the index-twelve Bianchi subgroup. -/
def mappingTorusPresentedToHolonomy :
    MappingTorusPresentedGroup →* sisterSubgroup :=
  PresentedGroup.toGroup mappingTorusGeneratorToHolonomy_relations

/-- Equivalently, the explicit free-by-cyclic sister group has its concrete
holonomy homomorphism into the Bianchi subgroup. -/
def cyclicCoverToHolonomy : CyclicCoverGroup 1 →* sisterSubgroup :=
  mappingTorusPresentedToHolonomy.comp
    mappingTorusPresentedGroupEquivCyclicCover.symm.toMonoidHom

end

end Submission.Section7SisterConcreteGenerators
