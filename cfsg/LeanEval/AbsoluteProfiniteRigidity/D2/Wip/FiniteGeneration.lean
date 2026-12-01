module

public import LeanEval.AbsoluteProfiniteRigidity.ChallengeDeps
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.RingTheory.EuclideanDomain

@[expose] public section

open Matrix

namespace Submission

abbrev SL2 (R : Type*) [CommRing R] := Matrix.SpecialLinearGroup (Fin 2) R

def transvectionHom {R : Type*} [CommRing R] {i j : Fin 2} (hij : i ≠ j) :
    Multiplicative R →* SL2 R where
  toFun x := Matrix.SpecialLinearGroup.transvection hij x.toAdd
  map_one' := Matrix.SpecialLinearGroup.transvection_coeff_zero hij
  map_mul' x y := Matrix.SpecialLinearGroup.transvection_add hij x.toAdd y.toAdd

section Euclidean

variable {R : Type*} [EuclideanDomain R]

local instance euclideanWellFoundedRelation : WellFoundedRelation R where
  rel := EuclideanDomain.r
  wf := EuclideanDomain.r_wellFounded

def swap : SL2 R :=
  Matrix.SpecialLinearGroup.transvection (show (0 : Fin 2) ≠ 1 by decide) (-1) *
  Matrix.SpecialLinearGroup.transvection (show (1 : Fin 2) ≠ 0 by decide) 1 *
  Matrix.SpecialLinearGroup.transvection (show (0 : Fin 2) ≠ 1 by decide) (-1)

lemma swap_coe : ((swap : SL2 R) : Matrix (Fin 2) (Fin 2) R) = !![0, -1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swap, Matrix.SpecialLinearGroup.transvection_coe, Matrix.mul_apply]

def reduceStep (A : SL2 R) : SL2 R :=
  swap * Matrix.SpecialLinearGroup.transvection
    (show (0 : Fin 2) ≠ 1 by decide)
    (-EuclideanDomain.quotient (A.1 0 0) (A.1 1 0)) * A

lemma reduceStep_entry (A : SL2 R) :
    (reduceStep A).1 1 0 = EuclideanDomain.remainder (A.1 0 0) (A.1 1 0) := by
  rw [reduceStep, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, swap_coe,
    Matrix.SpecialLinearGroup.transvection_coe]
  simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]
  have hdiv := EuclideanDomain.quotient_mul_add_remainder_eq (A.1 0 0) (A.1 1 0)
  linear_combination -hdiv

@[elab_as_elim]
noncomputable def reduce_rec {C : SL2 R → Sort*}
    (base : ∀ A : SL2 R, A.1 1 0 = 0 → C A)
    (step : ∀ A : SL2 R, A.1 1 0 ≠ 0 → C (reduceStep A) → C A) :
    ∀ A, C A := fun A => by
  by_cases h : A.1 1 0 = 0
  · exact base A h
  · exact step A h (reduce_rec base step (reduceStep A))
  termination_by A => A.1 1 0
  decreasing_by
    rw [reduceStep_entry]
    exact EuclideanDomain.remainder_lt _ h

def elementary : Subgroup (SL2 R) :=
  (transvectionHom (R := R) (show (0 : Fin 2) ≠ 1 by decide)).range ⊔
    (transvectionHom (R := R) (show (1 : Fin 2) ≠ 0 by decide)).range

lemma upper_mem_elementary (x : R) :
    Matrix.SpecialLinearGroup.transvection (show (0 : Fin 2) ≠ 1 by decide) x ∈
      elementary (R := R) := by
  apply Subgroup.mem_sup_left
  exact ⟨Multiplicative.ofAdd x, rfl⟩

lemma lower_mem_elementary (x : R) :
    Matrix.SpecialLinearGroup.transvection (show (1 : Fin 2) ≠ 0 by decide) x ∈
      elementary (R := R) := by
  apply Subgroup.mem_sup_right
  exact ⟨Multiplicative.ofAdd x, rfl⟩

lemma swap_mem_elementary : swap (R := R) ∈ elementary (R := R) := by
  exact (elementary (R := R)).mul_mem
    ((elementary (R := R)).mul_mem (upper_mem_elementary (-1)) (lower_mem_elementary 1))
    (upper_mem_elementary (-1))

lemma triangular_mem_elementary (A : SL2 R) (hc : A.1 1 0 = 0) :
    A ∈ elementary (R := R) := by
  let a := A.1 0 0
  let b := A.1 0 1
  let d := A.1 1 1
  have had : a * d = 1 := by
    have hdet := A.2
    rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hdet
    exact hdet
  have hda : d * a = 1 := by simpa [mul_comm] using had
  let W : R → SL2 R := fun u =>
    Matrix.SpecialLinearGroup.transvection (show (0 : Fin 2) ≠ 1 by decide) u *
    Matrix.SpecialLinearGroup.transvection (show (1 : Fin 2) ≠ 0 by decide) (-d) *
    Matrix.SpecialLinearGroup.transvection (show (0 : Fin 2) ≠ 1 by decide) u
  let D : SL2 R := W a * swap
  have hD : D ∈ elementary (R := R) := by
    exact (elementary (R := R)).mul_mem
      ((elementary (R := R)).mul_mem
        ((elementary (R := R)).mul_mem (upper_mem_elementary a) (lower_mem_elementary (-d)))
        (upper_mem_elementary a)) swap_mem_elementary
  have hU := upper_mem_elementary (d * b)
  have hmem : D * Matrix.SpecialLinearGroup.transvection
      (show (0 : Fin 2) ≠ 1 by decide) (d * b) ∈ elementary (R := R) :=
    (elementary (R := R)).mul_mem hD hU
  rw [show A = D * Matrix.SpecialLinearGroup.transvection
      (show (0 : Fin 2) ≠ 1 by decide) (d * b) by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [D, W, swap_coe, Matrix.SpecialLinearGroup.transvection_coe,
        Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, a, b, d, hc, had, hda,
        ← mul_assoc]]
  exact hmem

lemma elementary_eq_top : elementary (R := R) = ⊤ := by
  apply (Subgroup.eq_top_iff' _).mpr
  intro A
  induction A using reduce_rec with
  | base A hc => exact triangular_mem_elementary A hc
  | step A hc ih =>
      have ht := upper_mem_elementary
        (-EuclideanDomain.quotient (A.1 0 0) (A.1 1 0))
      have hleft : swap * Matrix.SpecialLinearGroup.transvection
          (show (0 : Fin 2) ≠ 1 by decide)
          (-EuclideanDomain.quotient (A.1 0 0) (A.1 1 0)) ∈ elementary (R := R) :=
        (elementary (R := R)).mul_mem swap_mem_elementary ht
      have hprod : (swap * Matrix.SpecialLinearGroup.transvection
          (show (0 : Fin 2) ≠ 1 by decide)
          (-EuclideanDomain.quotient (A.1 0 0) (A.1 1 0))) * A ∈ elementary (R := R) := by
        simpa [reduceStep, mul_assoc] using ih
      have hcancel := (elementary (R := R)).mul_mem
        ((elementary (R := R)).inv_mem hleft) hprod
      simpa [mul_assoc] using hcancel

/-- Any subgroup containing all upper and lower transvections is the whole
special linear group over a Euclidean domain. -/
theorem sl2_subgroup_eq_top_of_transvections_mem
    (H : Subgroup (SL2 R))
    (hupper : ∀ r : R, Matrix.SpecialLinearGroup.transvection
      (show (0 : Fin 2) ≠ 1 by decide) r ∈ H)
    (hlower : ∀ r : R, Matrix.SpecialLinearGroup.transvection
      (show (1 : Fin 2) ≠ 0 by decide) r ∈ H) : H = ⊤ := by
  apply top_unique
  rw [← elementary_eq_top (R := R)]
  apply sup_le
  · rintro _ ⟨r, rfl⟩
    exact hupper r.toAdd
  · rintro _ ⟨r, rfl⟩
    exact hlower r.toAdd

theorem fg_sl2_of_euclidean [AddGroup.FG R] : Group.FG (SL2 R) := by
  have hmul : Group.FG (Multiplicative R) := inferInstance
  have hu : ((transvectionHom (R := R)
      (show (0 : Fin 2) ≠ 1 by decide)).range : Subgroup (SL2 R)).FG :=
    (Group.fg_iff_subgroup_fg _).mp inferInstance
  have hl : ((transvectionHom (R := R)
      (show (1 : Fin 2) ≠ 0 by decide)).range : Subgroup (SL2 R)).FG :=
    (Group.fg_iff_subgroup_fg _).mp inferInstance
  apply Group.fg_def.mpr
  rw [← elementary_eq_top (R := R)]
  exact hu.sup hl

theorem fg_psl2_of_euclidean [AddGroup.FG R] :
    Group.FG (Matrix.ProjectiveSpecialLinearGroup (Fin 2) R) := by
  let _ : Group.FG (SL2 R) := fg_sl2_of_euclidean
  infer_instance

end Euclidean

end Submission
