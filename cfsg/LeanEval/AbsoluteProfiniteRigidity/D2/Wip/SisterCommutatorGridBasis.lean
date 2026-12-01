module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.FreeGroupAugmentationKernel
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.FreeGroupIntegerDifferenceBasis
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SisterPeripheralConjugacy

@[expose] public section

/-! An explicit lattice-indexed free basis of the rank-two commutator subgroup. -/

namespace Submission.SisterCommutatorGridBasis

open Submission.SisterBundleMappingTorus
open Submission.SisterPeripheralConjugacy
open Submission.FreeGroupAugmentationKernel

abbrev Z := Multiplicative ℤ

def exponentCoordinate (i : Fin 2) : Multiplicative (Fin 2 → ℤ) →* Z where
  toFun v := Multiplicative.ofAdd (v.toAdd i)
  map_one' := rfl
  map_mul' _ _ := rfl

def aDegree : FibreGroup →* Z := (exponentCoordinate 0).comp fibreExponent
def bDegree : FibreGroup →* Z := (exponentCoordinate 1).comp fibreExponent

@[simp] theorem aDegree_a : aDegree fibreGeneratorA = Multiplicative.ofAdd 1 := by
  simp [aDegree, exponentCoordinate, fibreExponent, fibreGeneratorA]
@[simp] theorem aDegree_b : aDegree fibreGeneratorB = 1 := by
  simp [aDegree, exponentCoordinate, fibreExponent, fibreGeneratorB]
@[simp] theorem bDegree_a : bDegree fibreGeneratorA = 1 := by
  simp [bDegree, exponentCoordinate, fibreExponent, fibreGeneratorA]
@[simp] theorem bDegree_b : bDegree fibreGeneratorB = Multiplicative.ofAdd 1 := by
  simp [bDegree, exponentCoordinate, fibreExponent, fibreGeneratorB]

def generatorLabels : Option Unit ≃ Fin 2 where
  toFun x := match x with | none => 1 | some _ => 0
  invFun i := if i=0 then some () else none
  left_inv x := by cases x <;> simp
  right_inv i := by fin_cases i <;> rfl

def generatorEquiv : FreeGroup (Option Unit) ≃* FibreGroup :=
  FreeGroup.freeGroupCongr generatorLabels

@[simp] theorem generatorEquiv_none : generatorEquiv (FreeGroup.of none) = fibreGeneratorB := rfl
@[simp] theorem generatorEquiv_some : generatorEquiv (FreeGroup.of (some ())) = fibreGeneratorA := rfl

theorem bDegree_generatorEquiv :
    bDegree.comp generatorEquiv.toMonoidHom = FreeGroupIntegerKernel.degree Unit := by
  apply FreeGroup.ext_hom
  intro i
  cases i with
  | none => simp [FreeGroupIntegerKernel.degree]
  | some u => cases u; simp [FreeGroupIntegerKernel.degree]

def integerUnitLabels : ℤ ≃ ℤ × Unit where
  toFun n := (n, ())
  invFun p := p.1
  left_inv _ := rfl
  right_inv p := by rcases p with ⟨n, u⟩; cases u; rfl

def firstKernelEquiv : FreeGroup ℤ ≃* bDegree.ker :=
  (FreeGroup.freeGroupCongr integerUnitLabels).trans
    ((FreeGroupIntegerKernel.kernelEquiv Unit).trans
      (kernelCongr generatorEquiv (FreeGroupIntegerKernel.degree Unit) bDegree
        (fun x => DFunLike.congr_fun bDegree_generatorEquiv x)))

@[simp] theorem firstKernelEquiv_of (n : ℤ) :
    ((firstKernelEquiv (FreeGroup.of n) : bDegree.ker) : FibreGroup) =
      fibreGeneratorB ^ n * fibreGeneratorA * (fibreGeneratorB ^ n)⁻¹ := by
  change generatorEquiv (↑(FreeGroupIntegerKernel.kernelEquiv Unit
    (FreeGroup.of (n, ())))) = _
  rw [FreeGroupIntegerKernel.kernelEquiv_of]
  simp only [FreeGroupIntegerKernel.stable, map_mul, map_inv, map_zpow,
    generatorEquiv_none, generatorEquiv_some]

def restrictedA : bDegree.ker →* Z := aDegree.comp bDegree.ker.subtype

theorem restrictedA_firstKernel :
    restrictedA.comp firstKernelEquiv.toMonoidHom = augmentation ℤ := by
  apply FreeGroup.ext_hom
  intro n
  change aDegree (↑(firstKernelEquiv (FreeGroup.of n))) = _
  rw [firstKernelEquiv_of]
  simp [augmentation]

/-- Flatten the two coordinate kernels to the exact exponent kernel. -/
def coordinateKernelEquiv : restrictedA.ker ≃* fibreExponent.ker where
  toFun x := ⟨x.1.1, by
    apply Multiplicative.toAdd.injective
    funext i
    fin_cases i
    · exact congrArg Multiplicative.toAdd x.property
    · exact congrArg Multiplicative.toAdd x.1.property⟩
  invFun x := ⟨⟨x.1, by
    change exponentCoordinate 1 (fibreExponent x.1) = 1
    rw [x.property]
    rfl⟩, by
    change exponentCoordinate 0 (fibreExponent x.1) = 1
    rw [x.property]
    rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- The usual Schreier basis, with the n=0 generators omitted. -/
def schreierEquiv : FreeGroup (ℤ × {n : ℤ // n ≠ 0}) ≃* fibreExponent.ker :=
  (FreeGroupAugmentationKernel.kernelEquiv ℤ 0).trans
    ((kernelCongr firstKernelEquiv (augmentation ℤ) restrictedA
      (fun x => DFunLike.congr_fun restrictedA_firstKernel x)).trans coordinateKernelEquiv)

@[simp] theorem schreierEquiv_of (m : ℤ) (n : {n : ℤ // n ≠ 0}) :
    ((schreierEquiv (FreeGroup.of (m,n)) : fibreExponent.ker) : FibreGroup) =
      fibreGeneratorA ^ m * fibreGeneratorB ^ n.1 * fibreGeneratorA *
        (fibreGeneratorB ^ n.1)⁻¹ * fibreGeneratorA ^ (-(m+1)) := by
  change (↑(firstKernelEquiv (↑(FreeGroupAugmentationKernel.kernelEquiv ℤ 0
    (FreeGroup.of (m,n))))) : FibreGroup) = _
  rw [FreeGroupAugmentationKernel.kernelEquiv_of]
  simp only [map_mul, map_zpow, Subgroup.coe_mul, Subgroup.coe_zpow, firstKernelEquiv_of,
    zpow_zero, one_mul, inv_one, mul_one]
  group

theorem schreierEquiv_vertex (m n : ℤ) :
    ((schreierEquiv (FreeGroupIntegerDifferenceBasis.vertex ℤ m n) : fibreExponent.ker) :
      FibreGroup) = fibreGeneratorA ^ m * fibreGeneratorB ^ n * fibreGeneratorA *
        (fibreGeneratorB ^ n)⁻¹ * fibreGeneratorA ^ (-(m+1)) := by
  by_cases hn : n=0
  · subst n
    simp only [FreeGroupIntegerDifferenceBasis.vertex_zero, map_one, Subgroup.coe_one,
      zpow_zero, mul_one, inv_one]
    group
  · simp only [FreeGroupIntegerDifferenceBasis.vertex, dite_eq_right hn, schreierEquiv_of]

/-- The lattice-indexed peripheral free basis. -/
def gridBasisEquiv : FreeGroup (ℤ × ℤ) ≃* fibreExponent.ker :=
  (FreeGroupIntegerDifferenceBasis.differenceEquiv ℤ).trans schreierEquiv

@[simp] theorem gridBasisEquiv_of (m n : ℤ) :
    ((gridBasisEquiv (FreeGroup.of (m,n)) : fibreExponent.ker) : FibreGroup) =
      (fibreGeneratorA ^ m * fibreGeneratorB ^ n) * peripheral *
        (fibreGeneratorA ^ m * fibreGeneratorB ^ n)⁻¹ := by
  change (↑(schreierEquiv (FreeGroupIntegerDifferenceBasis.differenceEquiv ℤ
    (FreeGroup.of (m,n)))) : FibreGroup) = _
  rw [FreeGroupIntegerDifferenceBasis.differenceEquiv_of]
  simp only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv, schreierEquiv_vertex]
  simp only [peripheral]
  group

end Submission.SisterCommutatorGridBasis
