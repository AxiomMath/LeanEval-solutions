module

public import LeanEval.Ore.Lie.PSU.Small2.Cell.HermCore2

/-!
# Algebra for the `q = 2` cell adjustment (piece C1c)
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Small2

open Matrix CFSG.LeanEval.Ore.SUn.Cell

variable {K : Type} [Field K] {m : ℕ}

theorem char2_sub (h2 : (2 : K) = 0) {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι K) : A - B = A + B := by
  have : B + B = 0 := by rw [← two_smul K B, h2, zero_smul]
  rw [sub_eq_add_neg, neg_eq_of_add_eq_zero_right this]

theorem exists_inv_one_add (M : Matrix (Fin m) (Fin m) K) (h : (1 + M).det ≠ 0) :
    ∃ E : Matrix (Fin m) (Fin m) K, (1 + M) * E = 1 ∧ E * (1 + M) = 1 :=
  ⟨(1 + M)⁻¹, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h),
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h)⟩

theorem scalar_of_inv (h2 : (2 : K) = 0) (hm : 1 ≤ m) {P Q E : Matrix (Fin m) (Fin m) K}
    (hE : (1 + P * Q) * E = 1) {b : K} (hb : 1 + Q * E * P = b • 1) : ∃ d : K, Q * P = d • 1 := by
  have hE' : E = 1 + P * Q * E := by
    have h3 : E + P * Q * E = 1 := by rw [← hE]; noncomm_ring
    have h4 := eq_sub_of_add_eq h3
    rwa [char2_sub h2] at h4
  have e1 : Q * E * P = Q * P + Q * P * (Q * E * P) := by
    conv_lhs => rw [hE']
    noncomm_ring
  have hc : Q * E * P = (b - 1) • (1 : Matrix (Fin m) (Fin m) K) := by
    rw [sub_smul, one_smul, ← hb]; abel
  rw [hc, Matrix.mul_smul, Matrix.mul_one] at e1
  set c := b - 1
  set Z := Q * P
  have e2 : (1 + c) • Z = c • (1 : Matrix (Fin m) (Fin m) K) := by
    rw [add_smul, one_smul]
    rw [e1]
  by_cases h1c : 1 + c = 0
  · exfalso
    rw [h1c, zero_smul] at e2
    have := congrFun (congrFun e2 ⟨0, hm⟩) ⟨0, hm⟩
    simp at this
    rw [this] at h1c
    simp at h1c
  · refine ⟨(1 + c)⁻¹ * c, ?_⟩
    rw [← smul_smul, ← e2, smul_smul, inv_mul_cancel₀ h1c, one_smul]

end CFSG.LeanEval.Ore.SUn.Small2
