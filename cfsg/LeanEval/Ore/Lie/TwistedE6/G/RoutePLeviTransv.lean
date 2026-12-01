module

public import LeanEval.Ore.Lie.TwistedE6.G.RoutePLeviConj
public import LeanEval.Ore.Lie.PSL.SmallField.Ge4.TransvComm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# ²E₆ Levi factor, `SL₃`: transvections are `Good`

`good_transv`: a determinant-one matrix `A` with `rank (A - 1) = 1` is `B n B⁻¹ n⁻¹` with `B`
unipotent.  The transvection `1 + E₁₀` has an explicit integer witness; every other transvection is
`GL₃`-conjugate to it.
-/

public section

namespace CFSG.LeanEval.Ore.TwistedE6G.LeviMat

open Matrix

variable {F : Type} [Field F]

local notation "M3" => Matrix (Fin 3) (Fin 3) F

/-- the elementary transvection `1 + E₁₀` -/
@[expose] def T1 : M3 := !![1, 0, 0; 1, 1, 0; 0, 0, 1]

theorem good_T1 : Good (T1 : M3) := by
  have hB : (!![1, 0, 0; -1, 1, -1; -1, 0, 1] : M3)⁻¹ = !![1, 0, 0; 2, 1, 1; 1, 0, 1] :=
    Matrix.inv_eq_right_inv (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring)
  have hn : (!![1, 0, 0; -1, 1, 0; -1, 0, 1] : M3)⁻¹ = !![1, 0, 0; 1, 1, 0; 1, 0, 1] :=
    Matrix.inv_eq_right_inv (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring)
  refine ⟨!![1, 0, 0; -1, 1, -1; -1, 0, 1], !![1, 0, 0; -1, 1, 0; -1, 0, 1], ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three, Matrix.sub_apply, Matrix.one_apply]
  · simp [Matrix.det_fin_three]
  · simp [Matrix.det_fin_three]
  · rw [hB, hn]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [T1, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- a vector `p0` with `w · p0 = 1` -/
theorem exists_dual {w : Fin 3 → F} (hw : w ≠ 0) : ∃ p : Fin 3 → F, w ⬝ᵥ p = 1 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
  refine ⟨(w j)⁻¹ • Pi.single j 1, ?_⟩
  have hj' : w j ≠ 0 := hj
  rw [dotProduct_smul, dotProduct_single]
  simp [hj']

/-- a vector in `ker w` outside the line through `v` -/
theorem exists_kernel_out {v w : Fin 3 → F} (hv : v ≠ 0) (p0 : Fin 3 → F) (hp0 : w ⬝ᵥ p0 = 1) :
    ∃ p : Fin 3 → F, w ⬝ᵥ p = 0 ∧ ∀ c : F, p ≠ c • v := by
  classical
  by_contra hcon
  push Not at hcon
  have hspan : Submodule.span F {p0, v} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : w ⬝ᵥ (x - (w ⬝ᵥ x) • p0) = 0 := by
      rw [dotProduct_sub, dotProduct_smul, hp0]; simp
    obtain ⟨c, hc⟩ := hcon _ hx
    have : x = (w ⬝ᵥ x) • p0 + c • v := by rw [← hc]; abel
    rw [this]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have h1 := finrank_span_finset_le_card (R := F) ({p0, v} : Finset (Fin 3 → F))
  rw [Finset.coe_pair] at h1
  unfold Set.finrank at h1
  rw [hspan, finrank_top] at h1
  have h2 := Finset.card_le_two (a := p0) (b := v)
  simp at h1
  omega

theorem good_transv {A : M3} (hdet : A.det = 1) (hrk : (A - 1).rank = 1) : Good A := by
  obtain ⟨v, w, hv, hw, hA'⟩ := CFSG.LeanEval.Ore.exists_vecMulVec_of_rank_eq_one hrk
  have hA : A = 1 + vecMulVec v w := by rw [← hA']; abel
  have hwv : w ⬝ᵥ v = 0 := by
    have := CFSG.LeanEval.Ore.det_one_add_vecMulVec v w
    rw [← hA, hdet] at this
    linear_combination -this
  obtain ⟨p0, hp0⟩ := exists_dual hw
  obtain ⟨p2, hp2, hp2v⟩ := exists_kernel_out hv p0 hp0
  set P : M3 := Matrix.of fun i j => (![p0, v, p2] j) i with hP
  have hPcol : ∀ y : Fin 3 → F, P *ᵥ y = y 0 • p0 + y 1 • v + y 2 • p2 := by
    intro y; ext i
    simp [hP, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  have hPunit : IsUnit P.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨y, hy, hPy⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    rw [hPcol] at hPy
    have hw0 := congrArg (fun z => w ⬝ᵥ z) hPy
    simp only [dotProduct_add, dotProduct_smul, hp0, hwv, hp2, smul_eq_mul, mul_one, mul_zero,
      add_zero, dotProduct_zero] at hw0
    have hy0 : y 0 = 0 := hw0
    rw [hy0, zero_smul, zero_add] at hPy
    have hy2 : y 2 = 0 := by
      by_contra h2
      apply hp2v (-(y 1) / y 2)
      have : y 2 • p2 = -(y 1 • v) := eq_neg_of_add_eq_zero_right hPy
      calc p2 = (y 2)⁻¹ • (y 2 • p2) := by rw [smul_smul, inv_mul_cancel₀ h2, one_smul]
        _ = (-(y 1) / y 2) • v := by rw [this, smul_neg, ← neg_smul, smul_smul]; congr 1; field_simp
    rw [hy2, zero_smul, add_zero] at hPy
    have hy1 : y 1 = 0 := by
      rcases smul_eq_zero.1 hPy with h | h
      · exact h
      · exact absurd h hv
    apply hy
    ext i; fin_cases i <;> simp [hy0, hy1, hy2]
  have hAP : A * P = P * T1 := by
    simp only [dotProduct, Fin.sum_univ_three] at hp0 hwv hp2
    ext i j
    fin_cases j <;> fin_cases i <;>
      simp [hA, hP, T1, Matrix.mul_apply, Matrix.vecMulVec_apply, Fin.sum_univ_three,
        Matrix.add_apply, Matrix.one_apply] <;>
      first
      | linear_combination (v 0) * hp0 | linear_combination (v 1) * hp0
      | linear_combination (v 2) * hp0
      | linear_combination (v 0) * hwv | linear_combination (v 1) * hwv
      | linear_combination (v 2) * hwv
      | linear_combination (v 0) * hp2 | linear_combination (v 1) * hp2
      | linear_combination (v 2) * hp2
  have hAe : A = P * T1 * P⁻¹ := by
    rw [← hAP, mul_assoc, mul_nonsing_inv P hPunit, mul_one]
  rw [hAe]
  exact good_conj hPunit good_T1

end CFSG.LeanEval.Ore.TwistedE6G.LeviMat
