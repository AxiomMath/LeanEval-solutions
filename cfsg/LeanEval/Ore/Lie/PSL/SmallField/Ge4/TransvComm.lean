module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Group

public section

namespace CFSG.LeanEval.Ore

open Matrix

variable {n : ℕ} {K : Type} [Field K]

/-- A rank one matrix is an outer product of two nonzero vectors. -/
theorem exists_vecMulVec_of_rank_eq_one {M : Matrix (Fin n) (Fin n) K} (h : M.rank = 1) :
    ∃ v w : Fin n → K, v ≠ 0 ∧ w ≠ 0 ∧ M = vecMulVec v w := by
  have h1 : Module.finrank K (LinearMap.range M.mulVecLin) = 1 := h
  obtain ⟨v, hv0, hv⟩ := finrank_eq_one_iff'.mp h1
  have hcol : ∀ j, ∃ a : K, a • (v : Fin n → K) = M.mulVec (Pi.single j 1) := by
    intro j
    obtain ⟨a, ha⟩ := hv ⟨M.mulVec (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩
    exact ⟨a, congrArg Subtype.val ha⟩
  choose w hw using hcol
  have hM : M = vecMulVec (v : Fin n → K) w := by
    ext i j
    have := congrFun (hw j) i
    simp only [Pi.smul_apply, smul_eq_mul, mulVec_single_one] at this
    rw [vecMulVec_apply, mul_comm, this]
    simp
  have hvne : (v : Fin n → K) ≠ 0 := by
    intro h0
    have h2 : (v : LinearMap.range M.mulVecLin) = 0 := Subtype.ext h0
    exact hv0 h2
  refine ⟨v, w, hvne, ?_, hM⟩
  rintro rfl
  have : M = 0 := by rw [hM]; ext i j; simp
  rw [this, Matrix.rank_zero] at h
  exact zero_ne_one h

theorem exists_unit_sq_ne_one (h4 : 4 ≤ Nat.card K) [Finite K] : ∃ c : K, c ≠ 0 ∧ c ^ 2 ≠ 1 := by
  classical
  by_contra hcon
  push Not at hcon
  haveI := Fintype.ofFinite K
  have hsub : (Finset.univ : Finset K) ⊆ {0, 1, -1} := by
    intro c _
    by_cases h0 : c = 0
    · simp [h0]
    · have := hcon c h0
      have : (c - 1) * (c + 1) = 0 := by linear_combination this
      rcases mul_eq_zero.mp this with h | h
      · simp [sub_eq_zero.mp h]
      · simp [eq_neg_of_add_eq_zero_left h]
  have := Finset.card_le_card hsub
  have h3 : ({0, 1, -1} : Finset K).card ≤ 3 := by
    refine (Finset.card_insert_le _ _).trans ?_
    have := Finset.card_insert_le (1 : K) {-1}
    simp at this ⊢
    omega
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at this
  omega

theorem sum_mul_aux (a b : Fin n → K) (t : K) : ∑ x, a x * (t * b x) = t * (a ⬝ᵥ b) := by
  simp only [dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- The diagonalising element: `d v = c v`, `w d = c⁻¹ w`, `det d = 1`. -/
theorem exists_diag_aux (v w : Fin n → K) (hv : v ≠ 0) (hw : w ≠ 0) (hwv : w ⬝ᵥ v = 0)
    (c : K) (hc : c ≠ 0) :
    ∃ d : Matrix (Fin n) (Fin n) K, d.det = 1 ∧ d *ᵥ v = c • v ∧ w ᵥ* d = c⁻¹ • w := by
  classical
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  simp only [Pi.zero_apply] at hj hi
  set u : Fin n → K := Pi.single j (w j)⁻¹ with hu
  set ψ0 : Fin n → K := Pi.single i (v i)⁻¹ with hψ0
  have hwu : w ⬝ᵥ u = 1 := by
    rw [hu, dotProduct_single]; exact mul_inv_cancel₀ hj
  have hψ0v : ψ0 ⬝ᵥ v = 1 := by
    rw [hψ0, single_dotProduct]; exact inv_mul_cancel₀ hi
  set ψ : Fin n → K := ψ0 - (ψ0 ⬝ᵥ u) • w with hψ
  have hψv : ψ ⬝ᵥ v = 1 := by
    rw [hψ, sub_dotProduct, smul_dotProduct, hwv, hψ0v]; simp
  have hψu : ψ ⬝ᵥ u = 0 := by
    rw [hψ, sub_dotProduct, smul_dotProduct, hwu]; simp
  set d : Matrix (Fin n) (Fin n) K :=
    1 + (c - 1) • vecMulVec v ψ + (c⁻¹ - 1) • vecMulVec u w with hd
  refine ⟨d, ?_, ?_, ?_⟩
  · let U : Matrix (Fin n) (Fin 2) K := Matrix.of fun r a => if a = 0 then (c - 1) * v r else (c⁻¹ - 1) * u r
    let V : Matrix (Fin 2) (Fin n) K := Matrix.of fun a r => if a = 0 then ψ r else w r
    have hUV : d = 1 + U * V := by
      ext r s
      simp [hd, U, V, Matrix.mul_apply, Fin.sum_univ_two, vecMulVec_apply]
      ring
    have hVU : V * U = !![c - 1, 0; 0, c⁻¹ - 1] := by
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [V, U, Matrix.mul_apply]
      all_goals (simp only [sum_mul_aux]; simp [hψv, hψu, hwu, hwv])
    rw [hUV, det_one_add_mul_comm, hVU]
    have : (1 : Matrix (Fin 2) (Fin 2) K) + !![c - 1, 0; 0, c⁻¹ - 1] = !![c, 0; 0, c⁻¹] := by
      ext a b; fin_cases a <;> fin_cases b <;> simp
    rw [this, det_fin_two_of]; field_simp; simp
  · rw [hd]
    simp only [add_mulVec, smul_mulVec, one_mulVec, vecMulVec_mulVec, op_smul_eq_smul, hψv, hwv]
    module
  · rw [hd]
    simp only [vecMul_add, vecMul_smul, vecMul_one, vecMul_vecMulVec, op_smul_eq_smul, hwv, hwu]
    module

theorem det_one_add_vecMulVec (v w : Fin n → K) : (1 + vecMulVec v w).det = 1 + w ⬝ᵥ v := by
  rw [vecMulVec_eq Unit]
  exact det_one_add_replicateCol_mul_replicateRow v w

theorem transvection_comm_core (K' : Type) [Field K'] [Finite K'] (h4 : 4 ≤ Nat.card K')
    (m : ℕ) (A : Matrix.SpecialLinearGroup (Fin m) K')
    (htv : (((A : Matrix (Fin m) (Fin m) K') - 1).rank = 1)) :
    ∃ x y : Matrix.SpecialLinearGroup (Fin m) K', A = x * y * x⁻¹ * y⁻¹ := by
  obtain ⟨v, w, hv, hw, hM⟩ := exists_vecMulVec_of_rank_eq_one htv
  have hA : (A : Matrix (Fin m) (Fin m) K') = 1 + vecMulVec v w := by
    rw [← hM]; simp
  have hwv : w ⬝ᵥ v = 0 := by
    have := A.2
    rw [hA, det_one_add_vecMulVec] at this
    simpa using this
  obtain ⟨c, hc0, hc2⟩ := exists_unit_sq_ne_one h4
  obtain ⟨d, hdet, hdv, hwd⟩ := exists_diag_aux v w hv hw hwv c hc0
  set N : Matrix (Fin m) (Fin m) K' := vecMulVec v w with hN
  have hNN : N * N = 0 := by
    rw [hN, vecMulVec_mul_vecMulVec, hwv]; simp
  have hs : ((c ^ 2 - 1)⁻¹) * (c ^ 2 - 1) = 1 := inv_mul_cancel₀ (sub_ne_zero.mpr hc2)
  set s : K' := (c ^ 2 - 1)⁻¹ with hsdef
  have hNd : N * d = c⁻¹ • N := by
    rw [hN, vecMulVec_mul, hwd]; ext i j; simp
  have hdN : d * N = c • N := by
    rw [hN, mul_vecMulVec, hdv]; ext i j; simp
  have hydet : (1 + s • N).det = 1 := by
    have : s • N = vecMulVec (s • v) w := by rw [hN]; ext i j; simp [vecMulVec_apply, mul_assoc]
    rw [this, det_one_add_vecMulVec]; simp [hwv]
  let x : Matrix.SpecialLinearGroup (Fin m) K' := ⟨d, hdet⟩
  let y : Matrix.SpecialLinearGroup (Fin m) K' := ⟨1 + s • N, hydet⟩
  refine ⟨x, y, ?_⟩
  have key : A * y * x = x * y := by
    apply Subtype.ext
    simp only [Matrix.SpecialLinearGroup.coe_mul]
    show (A : Matrix (Fin m) (Fin m) K') * (1 + s • N) * d = d * (1 + s • N)
    rw [hA]
    have e : (1 + N) * (1 + s • N) * d = d + ((1 + s) * c⁻¹) • N := by
      have : (1 + N) * (1 + s • N) = 1 + (1 + s) • N := by
        simp only [add_mul, mul_add, one_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul, hNN]
        module
      rw [this, add_mul, one_mul, Matrix.smul_mul, hNd, smul_smul]
    rw [e, mul_add, mul_one, Matrix.mul_smul, hdN, smul_smul]
    congr 1
    have hc' : (1 + s) * c⁻¹ = s * c := by
      field_simp
      linear_combination (-1 : K') * hs
    rw [hc']
  calc A = (A * y * x) * x⁻¹ * y⁻¹ := by group
    _ = x * y * x⁻¹ * y⁻¹ := by rw [key]

end CFSG.LeanEval.Ore
