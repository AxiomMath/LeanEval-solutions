module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.GroupTheory.Commutator.Basic
public import LeanEval.Ore.Lie.PSL.SmallField.Ge4.Defs
public import LeanEval.Ore.Lie.PSL.SmallField.Ge4.Glue
public import LeanEval.Ore.Lie.PSL.SmallField.Ge4.TransvComm
public import LeanEval.Ore.Lie.PSL.SmallField.Ge4.Induct

/-!
# Thompson's theorem for `|K| ≥ 4` (skeleton)

`thompson_SL_ge4` has the same conclusion shape as `thompson_SL`.  Route (see `SmallField/GE4.md`):
* transvections (`rank (A - 1) = 1`) are explicit commutators (`transvection_comm_ge4`);
* every other non-scalar `A ∈ SL_n(K)` is `GL`-conjugate to `L * U` with `L`, `U` *regular* unit
  triangular (`regular_LU_ge4`, a strengthened Sourour induction);
* `glue_ge4` : `L * U` is then a commutator of `SL`-elements, using
  `B = L * diag(μ, μ⁻¹, 1, …, 1)`, `C = diag(μ⁻¹, μ, 1, …) * U`, `B ~ C⁻¹` (both cyclic with the same
  characteristic polynomial and a determinant-surjective centraliser).
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix

/-- strengthened Sourour: non-scalar, non-transvection elements of `SL_n(K)`, `|K| ≥ 4`, are conjugate
to a product of regular unit triangular matrices (from `decomp_ge4`, modulo `base_ge4`, `step_ge4`). -/
theorem regular_LU_ge4 (n : ℕ) (hn : 3 ≤ n) (K : Type) [Field K] [Finite K] (h4 : 4 ≤ Nat.card K)
    (A : Matrix.SpecialLinearGroup (Fin n) K)
    (hA : A ∉ Subgroup.center (Matrix.SpecialLinearGroup (Fin n) K))
    (htv : (((A : Matrix (Fin n) (Fin n) K) - 1).rank ≠ 1)) :
    ∃ (P : Matrix.GeneralLinearGroup (Fin n) K) (L U : Matrix (Fin n) (Fin n) K),
      RegUnitLower L ∧ RegUnitUpper U ∧
      (A : Matrix (Fin n) (Fin n) K) =
        (P : Matrix (Fin n) (Fin n) K) * (L * U) *
          ((P⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hns : ∀ c : K, (A : Matrix (Fin (m+2)) (Fin (m+2)) K) ≠ c • 1 := by
    intro c hc
    apply hA
    rw [Subgroup.mem_center_iff]
    intro g
    apply Subtype.ext
    show (g : Matrix (Fin (m+2)) (Fin (m+2)) K) * A = A * g
    rw [hc, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  have hrk : 2 ≤ (((A : Matrix (Fin (m+2)) (Fin (m+2)) K)) - 1).rank := by
    by_contra hlt
    push Not at hlt
    have h0 : (((A : Matrix (Fin (m+2)) (Fin (m+2)) K)) - 1).rank = 0 := by omega
    apply hns 1
    have : ((A : Matrix (Fin (m+2)) (Fin (m+2)) K)) - 1 = 0 := by
      have hr : LinearMap.range (((A : Matrix (Fin (m+2)) (Fin (m+2)) K) - 1).mulVecLin) = ⊥ :=
        Submodule.finrank_eq_zero.1 h0
      ext i j
      have hm : (((A : Matrix (Fin (m+2)) (Fin (m+2)) K) - 1) *ᵥ Pi.single j 1) ∈
          LinearMap.range (((A : Matrix (Fin (m+2)) (Fin (m+2)) K) - 1).mulVecLin) :=
        ⟨Pi.single j 1, rfl⟩
      rw [hr, Submodule.mem_bot] at hm
      have := congrFun hm i
      simpa [Matrix.mulVec_single_one] using this
    rw [one_smul]; exact sub_eq_zero.1 this
  have e0 : (Pi.single 0 1 : Fin (m+2) → K) ≠ 0 := by
    intro h
    have := congrFun h 0
    simp at this
  obtain ⟨P, L, U, hL, hU, hAeq, -, -⟩ :=
    decomp_ge4 K h4 m A ⟨hns, hrk⟩ A.2 _ _ e0 e0
  exact ⟨P, L, U, hL, hU, hAeq⟩

/-- Transvections are commutators when `|K| ≥ 4`. -/
theorem transvection_comm_ge4 (n : ℕ) (hn : 3 ≤ n) (K : Type) [Field K] [Finite K] (h4 : 4 ≤ Nat.card K)
    (A : Matrix.SpecialLinearGroup (Fin n) K)
    (htv : (((A : Matrix (Fin n) (Fin n) K) - 1).rank = 1)) :
    ∃ x y : Matrix.SpecialLinearGroup (Fin n) K, A = x * y * x⁻¹ * y⁻¹ :=
  transvection_comm_core K h4 n A htv

theorem thompson_SL_ge4 (n : ℕ) (K : Type) [Field K] [Finite K] (hn : 3 ≤ n) (h4 : 4 ≤ Nat.card K)
    (g : Matrix.SpecialLinearGroup (Fin n) K)
    (hg : g ∉ Subgroup.center (Matrix.SpecialLinearGroup (Fin n) K)) :
    ∃ x y z : Matrix.SpecialLinearGroup (Fin n) K,
      z ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin n) K) ∧ g = (x * y * x⁻¹ * y⁻¹) * z := by
  by_cases htv : (((g : Matrix (Fin n) (Fin n) K) - 1).rank = 1)
  · obtain ⟨x, y, h⟩ := transvection_comm_ge4 n hn K h4 g htv
    exact ⟨x, y, 1, Subgroup.one_mem _, by rw [h]; simp⟩
  · obtain ⟨P, L, U, hL, hU, hA⟩ := regular_LU_ge4 n hn K h4 g hg htv
    obtain ⟨x, y, h⟩ := glue_ge4' n hn K h4 g P L U hL hU hA
    exact ⟨x, y, 1, Subgroup.one_mem _, by rw [h]; simp⟩

end CFSG.LeanEval.Ore
