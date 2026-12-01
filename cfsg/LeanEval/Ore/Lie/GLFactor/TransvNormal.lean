module

public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Group.Fin.Basic
public import LeanEval.Ore.Lie.PSL.SmallField.Ge4.TransvComm

/-!
# Transvections of `GL_n(K)` are conjugate to `1 + c·E_{0,n-1}`
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix

variable {n : ℕ} {K : Type} [Field K]

theorem exists_perm_two {i j a b : Fin n} (hij : i ≠ j) (hab : a ≠ b) :
    ∃ σ : Equiv.Perm (Fin n), σ a = i ∧ σ b = j := by
  classical
  set σ₁ : Equiv.Perm (Fin n) := Equiv.swap a i with hσ₁
  have h1 : σ₁ a = i := Equiv.swap_apply_left a i
  have h2 : σ₁ b ≠ i := fun h => hab (σ₁.injective (h.trans h1.symm)).symm
  refine ⟨Equiv.swap (σ₁ b) j * σ₁, ?_, ?_⟩
  · simp only [Equiv.Perm.coe_mul, Function.comp_apply, h1]
    exact Equiv.swap_apply_of_ne_of_ne h2.symm hij
  · simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    exact Equiv.swap_apply_left _ _

/-- the intermediate matrix `N` -/
noncomputable def tvN (v w : Fin n → K) (i j : Fin n) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun r c => if r = i then (if c = i then 1 else 0) else if r = j then w c
    else (if c = r then 1 else 0) - (v r / v i) * (if c = i then 1 else 0)

theorem tvN_mulVec (v w : Fin n → K) (i j : Fin n) (hij : i ≠ j) (hvi : v i ≠ 0) (hwv : w ⬝ᵥ v = 0) :
    tvN v w i j *ᵥ v = v i • Pi.single i 1 := by
  ext r
  simp only [Matrix.mulVec, dotProduct, tvN, Matrix.of_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  by_cases hri : r = i
  · subst hri; simp
  · by_cases hrj : r = j
    · subst hrj
      simp only [if_neg hri, if_true, hri, mul_zero]
      simpa [dotProduct, mul_comm] using hwv
    · simp only [if_neg hri, if_neg hrj, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_ite, mul_one, mul_zero]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [div_mul_cancel₀ _ hvi, sub_self]

/-- `N` has trivial kernel. -/
theorem tvN_ker (v w : Fin n → K) (i j : Fin n) (hij : i ≠ j) (hvi : v i ≠ 0) (hwj : w j ≠ 0)
    (hwv : w ⬝ᵥ v = 0) (x : Fin n → K) (hx : tvN v w i j *ᵥ x = 0) : x = 0 := by
  have hrow : ∀ r, ∑ c, tvN v w i j r c * x c = 0 := fun r => by
    simpa [Matrix.mulVec, dotProduct] using congrFun hx r
  have hxi : x i = 0 := by
    have := hrow i
    simpa [tvN] using this
  have hxr : ∀ r, r ≠ i → r ≠ j → x r = 0 := by
    intro r hri hrj
    have := hrow r
    simp only [tvN, Matrix.of_apply, if_neg hri, if_neg hrj, sub_mul, Finset.sum_sub_distrib, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_ite, mul_one, mul_zero, hxi] at this
    simpa [hxi] using this
  have hxj : x j = 0 := by
    have h := hrow j
    simp only [tvN, Matrix.of_apply, if_neg hij.symm, if_true] at h
    rw [Finset.sum_eq_single j] at h
    · exact (mul_eq_zero.1 h).resolve_left hwj
    · intro c _ hc
      by_cases hci : c = i
      · rw [hci, hxi, mul_zero]
      · rw [hxr c hci hc, mul_zero]
    · simp
  funext r
  by_cases hri : r = i
  · rw [hri, hxi]; rfl
  · by_cases hrj : r = j
    · rw [hrj, hxj]; rfl
    · exact hxr r hri hrj

theorem transv_normal (hn : 3 ≤ n) (P : GL (Fin n) K) (hdet : (P : Matrix (Fin n) (Fin n) K).det = 1)
    (hrk : ((P : Matrix (Fin n) (Fin n) K) - 1).rank = 1) :
    ∃ (h : GL (Fin n) K) (c : K), c ≠ 0 ∧
      ((h * P * h⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
        1 + c • Matrix.single (⟨0, by omega⟩ : Fin n) (⟨n - 1, by omega⟩ : Fin n) (1 : K) := by
  classical
  obtain ⟨v, w, hv, hw, hM⟩ := exists_vecMulVec_of_rank_eq_one hrk
  have hP : (P : Matrix (Fin n) (Fin n) K) = 1 + vecMulVec v w := by rw [← hM]; simp
  have hwv : w ⬝ᵥ v = 0 := by
    have := hdet
    rw [hP, det_one_add_vecMulVec] at this
    simpa using this
  obtain ⟨i, hvi⟩ := Function.ne_iff.mp hv
  obtain ⟨j0, hwj0⟩ := Function.ne_iff.mp hw
  simp only [Pi.zero_apply] at hvi hwj0
  obtain ⟨j, hij, hwj⟩ : ∃ j, i ≠ j ∧ w j ≠ 0 := by
    by_cases hj : j0 = i
    · by_contra hcon
      push Not at hcon
      have hz : ∀ t, t ≠ i → w t = 0 := fun t ht => hcon t (Ne.symm ht)
      apply hvi
      have : w ⬝ᵥ v = w i * v i := by
        rw [dotProduct, Finset.sum_eq_single i]
        · intro t _ ht; rw [hz t ht, zero_mul]
        · simp
      rw [hwv] at this
      have hwi : w i ≠ 0 := hj ▸ hwj0
      exact (mul_eq_zero.1 this.symm).resolve_left hwi
    · exact ⟨j0, Ne.symm hj, hwj0⟩
  have h0l : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  obtain ⟨σ, hσ0, hσl⟩ := exists_perm_two hij h0l
  set N := tvN v w i j with hN
  set H : Matrix (Fin n) (Fin n) K := N.submatrix σ id with hH
  have hHker : ∀ x, H *ᵥ x = 0 → x = 0 := by
    intro x hx
    apply tvN_ker v w i j hij hvi hwj hwv x
    funext r
    obtain ⟨p, rfl⟩ := σ.surjective r
    have := congrFun hx p
    simpa [hH, Matrix.mulVec, dotProduct, Matrix.submatrix_apply] using this
  have hHdet : H.det ≠ 0 := by
    intro h
    obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    exact hx0 (hHker x hx)
  have hHv : H *ᵥ v = v i • Pi.single (⟨0, by omega⟩ : Fin n) 1 := by
    funext p
    have := congrFun (tvN_mulVec v w i j hij hvi hwv) (σ p)
    simp only [hH, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id] at this ⊢
    rw [this]
    simp [Pi.single_apply, ← hσ0, σ.injective.eq_iff]
  have hHl : ∀ c, H ⟨n - 1, by omega⟩ c = w c := by
    intro c
    simp [hH, Matrix.submatrix_apply, hσl, hN, tvN, hij.symm]
  refine ⟨(Matrix.isUnit_iff_isUnit_det H |>.2 (isUnit_iff_ne_zero.2 hHdet)).unit, v i, hvi, ?_⟩
  set T : Matrix (Fin n) (Fin n) K := 1 + v i • Matrix.single (⟨0, by omega⟩ : Fin n) (⟨n - 1, by omega⟩ : Fin n) (1 : K) with hT
  have hHP : H * (P : Matrix (Fin n) (Fin n) K) = T * H := by
    rw [hP, hT, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul, Matrix.mul_vecMulVec,
      hHv]
    congr 1
    ext p c
    simp only [Matrix.mul_apply, Matrix.single_apply, vecMulVec_apply, Pi.single_apply, Matrix.smul_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases hp : p = (⟨0, by omega⟩ : Fin n)
    · subst hp
      simp [hHl]
    · have hp' : ¬ ((⟨0, by omega⟩ : Fin n) = p) := fun h => hp h.symm
      simp [hp, hp']
  have hu : IsUnit H := Matrix.isUnit_iff_isUnit_det H |>.2 (isUnit_iff_ne_zero.2 hHdet)
  show ((hu.unit : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * (P : Matrix (Fin n) (Fin n) K) *
    (((hu.unit⁻¹ : GL (Fin n) K)) : Matrix (Fin n) (Fin n) K) = T
  have hinv : (H) * ((hu.unit⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1 := by
    exact Units.mul_inv hu.unit
  calc ((hu.unit : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * (P : Matrix (Fin n) (Fin n) K) *
        (((hu.unit⁻¹ : GL (Fin n) K)) : Matrix (Fin n) (Fin n) K)
      = (H * (P : Matrix (Fin n) (Fin n) K)) * ((hu.unit⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := rfl
    _ = T := by rw [hHP, Matrix.mul_assoc, hinv, Matrix.mul_one]

end CFSG.LeanEval.Ore