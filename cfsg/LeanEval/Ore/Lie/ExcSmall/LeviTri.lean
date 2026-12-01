module

public import LeanEval.Ore.Lie.ExcSmall.LeviTransport
public import CFSG.LieType.Steinberg.Classical.SpecialLinearSteinberg

/-! Lower/upper unitriangular subgroups of `SL_n(K)` and transvections in them. -/

public section

namespace CFSG.LeanEval.Ore.ExcSmall

open Matrix

variable {n : ℕ} {K : Type} [Field K]

theorem LowerUni.mul {A B : Matrix (Fin n) (Fin n) K} (hA : LowerUni A) (hB : LowerUni B) :
    LowerUni (A * B) := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : i < k
    · rw [hA.1 i k hk, zero_mul]
    · rw [hB.1 k j (lt_of_le_of_lt (not_lt.1 hk) hij), mul_zero]
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [hA.2, hB.2, one_mul]
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with h | h
      · rw [hB.1 k i h, mul_zero]
      · rw [hA.1 i k h, zero_mul]
    · simp

theorem UpperUni.mul {A B : Matrix (Fin n) (Fin n) K} (hA : UpperUni A) (hB : UpperUni B) :
    UpperUni (A * B) := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k < i
    · rw [hA.1 i k hk, zero_mul]
    · rw [hB.1 k j (lt_of_lt_of_le hij (not_lt.1 hk)), mul_zero]
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [hA.2, hB.2, one_mul]
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with h | h
      · rw [hA.1 i k h, zero_mul]
      · rw [hB.1 k i h, mul_zero]
    · simp

theorem LowerUni.one : LowerUni (1 : Matrix (Fin n) (Fin n) K) :=
  ⟨fun i j hij => by simp [Matrix.one_apply, ne_of_lt hij], fun i => by simp⟩

theorem UpperUni.one : UpperUni (1 : Matrix (Fin n) (Fin n) K) :=
  ⟨fun i j hij => by simp [Matrix.one_apply, ne_of_gt hij], fun i => by simp⟩

/-- lower unitriangular subgroup of `SL_n` -/
@[expose] def LoSub (n : ℕ) (K : Type) [Field K] : Subgroup (Matrix.SpecialLinearGroup (Fin n) K) where
  carrier := {g | LowerUni (g : Matrix (Fin n) (Fin n) K) ∧
    LowerUni ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K)}
  one_mem' := ⟨by simpa using (LowerUni.one (n := n) (K := K)), by simpa using (LowerUni.one (n := n) (K := K))⟩
  mul_mem' {a b} ha hb := ⟨by simpa using ha.1.mul hb.1, by
    rw [_root_.mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul]; exact hb.2.mul ha.2⟩
  inv_mem' {a} ha := ⟨ha.2, by simpa using ha.1⟩

/-- upper unitriangular subgroup of `SL_n` -/
@[expose] def UpSub (n : ℕ) (K : Type) [Field K] : Subgroup (Matrix.SpecialLinearGroup (Fin n) K) where
  carrier := {g | UpperUni (g : Matrix (Fin n) (Fin n) K) ∧
    UpperUni ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K)}
  one_mem' := ⟨by simpa using (UpperUni.one (n := n) (K := K)), by simpa using (UpperUni.one (n := n) (K := K))⟩
  mul_mem' {a b} ha hb := ⟨by simpa using ha.1.mul hb.1, by
    rw [_root_.mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul]; exact hb.2.mul ha.2⟩
  inv_mem' {a} ha := ⟨ha.2, by simpa using ha.1⟩

theorem transvection_inv_eq {i j : Fin n} (hij : i ≠ j) (c : K) :
    (Matrix.SpecialLinearGroup.transvection hij c)⁻¹ = Matrix.SpecialLinearGroup.transvection hij (-c) := by
  rw [eq_comm, ← mul_eq_one_iff_eq_inv, ← Matrix.SpecialLinearGroup.transvection_add, neg_add_cancel]
  apply Subtype.ext
  simp [Matrix.SpecialLinearGroup.transvection]

theorem transvection_mem_LoSub {i j : Fin n} (hji : j < i) (c : K) :
    Matrix.SpecialLinearGroup.transvection (ne_of_gt hji) c ∈ LoSub n K := by
  have key : ∀ d : K, LowerUni
      ((Matrix.SpecialLinearGroup.transvection (ne_of_gt hji) d : Matrix.SpecialLinearGroup (Fin n) K) :
        Matrix (Fin n) (Fin n) K) := by
    intro d
    refine ⟨fun a b hab => ?_, fun a => ?_⟩
    · simp only [Matrix.SpecialLinearGroup.transvection, Matrix.transvection, Matrix.add_apply,
        Matrix.one_apply, Matrix.single_apply]
      have h1 : a ≠ b := ne_of_lt hab
      have h2 : ¬ (i = a ∧ j = b) := fun ⟨ha, hb⟩ => by subst ha; subst hb; exact absurd hab (not_lt.2 hji.le)
      simp [h1, h2]
    · simp only [Matrix.SpecialLinearGroup.transvection, Matrix.transvection, Matrix.add_apply,
        Matrix.one_apply, Matrix.single_apply]
      have h2 : ¬ (i = a ∧ j = a) := fun ⟨ha, hb⟩ => by subst ha; subst hb; exact absurd hji (lt_irrefl _)
      simp [h2]
  refine ⟨key c, ?_⟩
  rw [transvection_inv_eq]; exact key (-c)

theorem transvection_mem_UpSub {i j : Fin n} (hij : i < j) (c : K) :
    Matrix.SpecialLinearGroup.transvection (ne_of_lt hij) c ∈ UpSub n K := by
  have key : ∀ d : K, UpperUni
      ((Matrix.SpecialLinearGroup.transvection (ne_of_lt hij) d : Matrix.SpecialLinearGroup (Fin n) K) :
        Matrix (Fin n) (Fin n) K) := by
    intro d
    refine ⟨fun a b hab => ?_, fun a => ?_⟩
    · simp only [Matrix.SpecialLinearGroup.transvection, Matrix.transvection, Matrix.add_apply,
        Matrix.one_apply, Matrix.single_apply]
      have h1 : a ≠ b := ne_of_gt hab
      have h2 : ¬ (i = a ∧ j = b) := fun ⟨ha, hb⟩ => by subst ha; subst hb; exact absurd hab (not_lt.2 hij.le)
      simp [h1, h2]
    · simp only [Matrix.SpecialLinearGroup.transvection, Matrix.transvection, Matrix.add_apply,
        Matrix.one_apply, Matrix.single_apply]
      have h2 : ¬ (i = a ∧ j = a) := fun ⟨ha, hb⟩ => by subst ha; subst hb; exact absurd hij (lt_irrefl _)
      simp [h2]
  refine ⟨key c, ?_⟩
  rw [transvection_inv_eq]; exact key (-c)

end CFSG.LeanEval.Ore.ExcSmall
