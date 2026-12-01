module

public import Mathlib
public import LeanEval.Ore.Lie.PSU.RankGauss.Defs
public import LeanEval.Ore.Lie.PSU.Three.Field

/-!
# An orthonormal basis for the antidiagonal Hermitian form (S1)
-/

public section

namespace CFSG.LeanEval.Ore.SUn

open Matrix

variable {K : Type} [Field K]

theorem sum_two_support {n : ℕ} (x y : K) (j : Fin n) (f : Fin n → K) :
    ∑ i, (if i = j then x else if i = Fin.rev j then y else 0) * f i =
      if Fin.rev j = j then x * f j else x * f j + y * f (Fin.rev j) := by
  classical
  by_cases h : Fin.rev j = j
  · have : ∀ i, (if i = j then x else if i = Fin.rev j then y else 0) * f i =
        if i = j then x * f i else 0 := by
      intro i
      by_cases h1 : i = j
      · simp [h1]
      · simp [h1, h, ite_mul]
    rw [Finset.sum_congr rfl (fun i _ => this i), if_pos h]
    simp
  · have : ∀ i, (if i = j then x else if i = Fin.rev j then y else 0) * f i =
        (if i = j then x * f i else 0) + (if i = Fin.rev j then y * f i else 0) := by
      intro i
      by_cases h1 : i = j
      · subst h1; simp [Ne.symm h]
      · by_cases h2 : i = Fin.rev j <;> simp [h1, h2, h]
    simp [h, this, Finset.sum_add_distrib]

/-- Column data of the basis: diagonal and antidiagonal entries. -/
def oa {n : ℕ} (σ : K →+* K) (β γ : K) (j : Fin n) : K :=
  if Fin.rev j < j then -(σ β * γ) else 1

def ob {n : ℕ} (σ : K →+* K) (β γ : K) (j : Fin n) : K :=
  if j < Fin.rev j then β else γ

def oe {n : ℕ} (σ : K →+* K) (β γ : K) (i j : Fin n) : K :=
  if i = j then oa σ β γ j else if i = Fin.rev j then ob σ β γ j else 0

theorem orthoMat_adj_mul {n : ℕ} (σ : K →+* K) (hσσ : ∀ x, σ (σ x) = x) (β γ : K)
    (hβ : β + σ β = 1) (hγ : γ * σ γ = -1) (j k : Fin n) :
    ((adjN σ (Matrix.of (oe σ β γ)) * Jn n * Matrix.of (oe σ β γ) : Matrix (Fin n) (Fin n) K))
      j k = (1 : Matrix (Fin n) (Fin n) K) j k := by
  classical
  have h1 : ((adjN σ (Matrix.of (oe σ β γ)) * Jn n * Matrix.of (oe σ β γ) :
      Matrix (Fin n) (Fin n) K)) j k = ∑ i, σ (oe σ β γ i j) * oe σ β γ (Fin.rev i) k := by
    have hAJ : ∀ i : Fin n, ((adjN σ (Matrix.of (oe σ β γ)) * Jn n : Matrix (Fin n) (Fin n) K)) j i =
        σ (oe σ β γ (Fin.rev i) j) := by
      intro i
      simp only [Matrix.mul_apply, adjN, Matrix.transpose_apply, Matrix.map_apply, Jn,
        Matrix.of_apply]
      have : ∀ l : Fin n, (l.val + i.val + 1 = n) ↔ l = Fin.rev i := by
        intro l; rw [Fin.ext_iff, Fin.val_rev]; omega
      simp [this]
    rw [Matrix.mul_apply]
    simp only [hAJ, Matrix.of_apply]
    rw [← Equiv.sum_comp Fin.revPerm (fun i => σ (oe σ β γ i j) * oe σ β γ (Fin.rev i) k)]
    simp
  rw [h1]
  have h3 : ∀ i, σ (oe σ β γ i j) =
      if i = j then σ (oa σ β γ j) else if i = Fin.rev j then σ (ob σ β γ j) else 0 := by
    intro i
    unfold oe
    split_ifs <;> simp
  simp only [h3]
  rw [sum_two_support]
  have hr : ∀ a b : Fin n, (Fin.rev a = Fin.rev b) ↔ a = b := fun a b => by simp
  simp only [oe, Fin.rev_rev, Matrix.one_apply, hr]
  have hlt : ∀ a : Fin n, a < Fin.rev a ↔ 2 * a.val + 1 < n := fun a => by
    rw [Fin.lt_def, Fin.val_rev]; omega
  have hgt : ∀ a : Fin n, Fin.rev a < a ↔ n < 2 * a.val + 1 := fun a => by
    rw [Fin.lt_def, Fin.val_rev]; omega
  have heq : ∀ a : Fin n, Fin.rev a = a ↔ 2 * a.val + 1 = n := fun a => by
    rw [Fin.ext_iff, Fin.val_rev]; omega
  have hrj : ∀ a b : Fin n, a = Fin.rev b ↔ a.val + b.val + 1 = n := fun a b => by
    rw [Fin.ext_iff, Fin.val_rev]; omega
  have hrj' : ∀ a b : Fin n, Fin.rev a = b ↔ a.val + b.val + 1 = n := fun a b => by
    rw [Fin.ext_iff, Fin.val_rev]; omega
  have hjk : ∀ a b : Fin n, a = b ↔ a.val = b.val := fun a b => Fin.ext_iff
  simp only [oa, ob, hlt, hgt, heq, hrj, hrj', hjk, map_neg, map_mul, hσσ]
  split_ifs <;> first | (exfalso; omega) | (simp only [map_neg, map_mul, map_one, hσσ, mul_one, one_mul, neg_mul, mul_neg, neg_neg] <;> first | ring1 | linear_combination hβ | linear_combination (-(β + σ β)) * hγ + hβ)

theorem exists_orthonormal_aux [Finite K] {q : ℕ} (σ : K →+* K) (hσ : ∀ x, σ x = x ^ q)
    (hσσ : ∀ x, σ (σ x) = x) (hK : Nat.card K = q ^ 2) (hq : 3 ≤ q) (n : ℕ) :
    ∃ P : GL (Fin n) K,
      adjN σ (P : Matrix (Fin n) (Fin n) K) * Jn n * (P : Matrix (Fin n) (Fin n) K) = 1 := by
  obtain ⟨β, hβ⟩ := CFSG.LeanEval.Ore.SU3.trace_surj σ hσ hσσ hK hq 1 (map_one σ)
  obtain ⟨γ, hγ⟩ := CFSG.LeanEval.Ore.SU3.norm_surj σ hσ hK hq (-1) (by simp)
  set P : Matrix (Fin n) (Fin n) K := Matrix.of (oe σ β γ) with hP
  have hprod : adjN σ P * Jn n * P = 1 := by
    ext j k; exact orthoMat_adj_mul σ hσσ β γ hβ hγ j k
  have hdet : IsUnit P.det := by
    have h := congrArg Matrix.det hprod
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_one] at h
    exact IsUnit.of_mul_eq_one (b := (adjN σ P).det * (Jn n : Matrix (Fin n) (Fin n) K).det)
      (by rw [mul_comm]; exact h)
  exact ⟨Matrix.GeneralLinearGroup.mk'' P hdet, hprod⟩

end CFSG.LeanEval.Ore.SUn
