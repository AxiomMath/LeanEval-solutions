module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7RepresentationClassification

@[expose] public section

namespace Submission.Section7ModelRepresentation

open AbsoluteProfiniteRigidity
open QuadraticAlgebra
open Submission.BianchiPresentationGenerators
open Submission.Section7CharacterRigidity
open Submission.Section7ExceptionalFinite

universe u

noncomputable section

abbrev SL2 (K : Type u) [CommRing K] :=
  Matrix.SpecialLinearGroup (Fin 2) K

abbrev PSL2 (K : Type u) [CommRing K] :=
  Matrix.ProjectiveSpecialLinearGroup (Fin 2) K

/-- Evaluation of the Eisenstein quadratic algebra at a root of its defining
polynomial. -/
def eisensteinEval {K : Type u} [Field K] (w : K)
    (hw : w ^ 2 - w + 1 = 0) : EisensteinInt →+* K :=
  (QuadraticAlgebra.lift
    (⟨w, by
      change w * w = (-1 : ℤ) • (1 : K) + (1 : ℤ) • w
      simp only [neg_smul, one_smul, Int.reduceNeg]
      linear_combination hw⟩ :
      {z : K // z * z = (-1 : ℤ) • (1 : K) + (1 : ℤ) • z})).toRingHom

theorem eisensteinEval_eq_zero_iff
    {K : Type u} [Field K] [CharZero K] (w : K)
    (hw : w ^ 2 - w + 1 = 0) (z : EisensteinInt) :
    eisensteinEval w hw z = 0 ↔ z = 0 := by
  constructor
  · intro hz
    have hz' : (z.re : K) + (z.im : K) * w = 0 := by
      simpa [eisensteinEval, QuadraticAlgebra.lift_apply_apply] using hz
    have hprod :
        ((z.re : K) + (z.im : K) * w) *
          ((z.re : K) + (z.im : K) * (1 - w)) = 0 := by
      rw [hz']
      simp
    have hpoly :
        ((z.re : K) + (z.im : K) * w) *
            ((z.re : K) + (z.im : K) * (1 - w)) =
          (z.re : K) ^ 2 + (z.re : K) * (z.im : K) +
            (z.im : K) ^ 2 := by
      linear_combination -((z.im : K) ^ 2) * hw
    have hcast :
        (((z.re ^ 2 + z.re * z.im + z.im ^ 2 : ℤ) : K)) = 0 := by
      calc
        (((z.re ^ 2 + z.re * z.im + z.im ^ 2 : ℤ) : K)) =
            (z.re : K) ^ 2 + (z.re : K) * (z.im : K) +
              (z.im : K) ^ 2 := by push_cast; rfl
        _ = ((z.re : K) + (z.im : K) * w) *
            ((z.re : K) + (z.im : K) * (1 - w)) := hpoly.symm
        _ = 0 := hprod
    apply (EisensteinInt.norm_eq_zero_iff z).mp
    rw [EisensteinInt.norm_eq]
    exact Int.cast_eq_zero.mp hcast
  · rintro rfl
    exact map_zero (eisensteinEval w hw)

theorem eisensteinEval_injective
    {K : Type u} [Field K] [CharZero K] (w : K)
    (hw : w ^ 2 - w + 1 = 0) :
    Function.Injective (eisensteinEval w hw) := by
  intro x y hxy
  rw [← sub_eq_zero]
  apply (eisensteinEval_eq_zero_iff w hw (x - y)).mp
  rw [map_sub, hxy, sub_self]

/-- The corresponding coefficient map from the challenge's canonical ring
of integers of `ℚ(√-3)`. -/
def ringOfIntegersThreeEval {K : Type u} [Field K] (w : K)
    (hw : w ^ 2 - w + 1 = 0) :
    AbsoluteProfiniteRigidity.RingOfIntegers 3 →+* K :=
  (eisensteinEval w hw).comp
    ringOfIntegersThreeEquivEisenstein.toRingHom

theorem ringOfIntegersThreeEval_injective
    {K : Type u} [Field K] [CharZero K] (w : K)
    (hw : w ^ 2 - w + 1 = 0) :
    Function.Injective (ringOfIntegersThreeEval w hw) :=
  (eisensteinEval_injective w hw).comp
    ringOfIntegersThreeEquivEisenstein.injective

@[simp] theorem ringOfIntegersThreeEval_omega
    {K : Type u} [Field K] (w : K)
    (hw : w ^ 2 - w + 1 = 0) :
    ringOfIntegersThreeEval w hw omega = w := by
  change eisensteinEval w hw
    (ringOfIntegersThreeEquivEisenstein
      (ringOfIntegersThreeEquivEisenstein.symm eisensteinTheta)) = w
  rw [ringOfIntegersThreeEquivEisenstein.apply_symm_apply]
  simp [eisensteinEval, eisensteinTheta,
    QuadraticAlgebra.lift_apply_apply]

/-- Entrywise evaluation on the two-dimensional special linear group. -/
def specialLinearModelHom {K : Type u} [Field K] (w : K)
    (hw : w ^ 2 - w + 1 = 0) : SL3 →* SL2 K :=
  Matrix.SpecialLinearGroup.map (ringOfIntegersThreeEval w hw)

def modelA {K : Type u} [Field K] : SL2 K :=
  ⟨modelAMatrix, modelAMatrix_det⟩

def modelB {K : Type u} [Field K] (w : K)
    (hw : w ^ 2 - w + 1 = 0) : SL2 K :=
  ⟨modelBMatrix w, modelBMatrix_det w hw⟩

def modelC {K : Type u} [Field K] (w : K)
    (hw : w ^ 2 - w + 1 = 0) : SL2 K :=
  ⟨modelCMatrix w, modelCMatrix_det w hw⟩

@[simp] theorem specialLinearModelHom_xLift
    {K : Type u} [Field K] (w : K)
    (hw : w ^ 2 - w + 1 = 0) :
    specialLinearModelHom w hw xLift = modelA := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [specialLinearModelHom, Matrix.SpecialLinearGroup.map_apply_coe,
      xLift_coe, modelA, modelAMatrix]

@[simp] theorem specialLinearModelHom_yLift
    {K : Type u} [Field K] (w : K)
    (hw : w ^ 2 - w + 1 = 0) :
    specialLinearModelHom w hw yLift = modelB w hw := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [specialLinearModelHom, Matrix.SpecialLinearGroup.map_apply_coe,
      yLift_coe, modelB, modelBMatrix]

@[simp] theorem specialLinearModelHom_zLift
    {K : Type u} [Field K] (w : K)
    (hw : w ^ 2 - w + 1 = 0) :
    specialLinearModelHom w hw zLift = modelC w hw := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [specialLinearModelHom, Matrix.SpecialLinearGroup.map_apply_coe,
      zLift_coe, modelC, modelCMatrix] <;> ring

lemma specialLinearModelHom_maps_center
    {K : Type u} [Field K] (w : K)
    (hw : w ^ 2 - w + 1 = 0) :
    Subgroup.center SL3 ≤
      (Subgroup.center (SL2 K)).comap (specialLinearModelHom w hw) := by
  intro A hA
  rw [Matrix.SpecialLinearGroup.mem_center_iff] at hA
  change specialLinearModelHom w hw A ∈ Subgroup.center (SL2 K)
  rw [Matrix.SpecialLinearGroup.mem_center_iff]
  obtain ⟨r, hrpow, hrscalar⟩ := hA
  refine ⟨ringOfIntegersThreeEval w hw r, ?_, ?_⟩
  · simpa only [map_pow, map_one] using
      congrArg (ringOfIntegersThreeEval w hw) hrpow
  · change (Matrix.scalar (Fin 2)) (ringOfIntegersThreeEval w hw r) =
      ↑((Matrix.SpecialLinearGroup.map
        (ringOfIntegersThreeEval w hw)) A)
    rw [Matrix.SpecialLinearGroup.map_apply_coe, ← hrscalar]
    ext i j
    by_cases hij : i = j <;>
      simp [Matrix.scalar_apply, hij]

/-- The explicit coefficient embedding descends from `SL₂` to the projective
special linear quotient. -/
def modelProjectiveRepresentation {K : Type u} [Field K] (w : K)
    (hw : w ^ 2 - w + 1 = 0) : PSL3 →* PSL2 K :=
  QuotientGroup.lift (Subgroup.center SL3)
    ((projectivizationHom K).comp (specialLinearModelHom w hw)) (by
      intro A hA
      change projectivizationHom K (specialLinearModelHom w hw A) = 1
      exact (QuotientGroup.eq_one_iff _).2
        (specialLinearModelHom_maps_center w hw hA))

theorem modelProjectiveRepresentation_comp_project
    {K : Type u} [Field K] (w : K)
    (hw : w ^ 2 - w + 1 = 0) :
    (modelProjectiveRepresentation w hw).comp project =
      (projectivizationHom K).comp (specialLinearModelHom w hw) := by
  unfold modelProjectiveRepresentation project
  apply QuotientGroup.lift_comp_mk'

@[simp] theorem modelProjectiveRepresentation_x
    {K : Type u} [Field K] (w : K)
    (hw : w ^ 2 - w + 1 = 0) :
    modelProjectiveRepresentation w hw x = projectivizationHom K modelA := by
  change (((modelProjectiveRepresentation w hw).comp project) xLift) = _
  rw [modelProjectiveRepresentation_comp_project]
  simp

@[simp] theorem modelProjectiveRepresentation_y
    {K : Type u} [Field K] (w : K)
    (hw : w ^ 2 - w + 1 = 0) :
    modelProjectiveRepresentation w hw y =
      projectivizationHom K (modelB w hw) := by
  change (((modelProjectiveRepresentation w hw).comp project) yLift) = _
  rw [modelProjectiveRepresentation_comp_project]
  simp

@[simp] theorem modelProjectiveRepresentation_z
    {K : Type u} [Field K] (w : K)
    (hw : w ^ 2 - w + 1 = 0) :
    modelProjectiveRepresentation w hw z =
      projectivizationHom K (modelC w hw) := by
  change (((modelProjectiveRepresentation w hw).comp project) zLift) = _
  rw [modelProjectiveRepresentation_comp_project]
  simp

end

end Submission.Section7ModelRepresentation
