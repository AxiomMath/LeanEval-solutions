module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Dimension of a fixed space from a row-reduction certificate (any field)

`P P⁻¹ = 1`, `P⁻¹ P = 1`, the first `k` rows of `T = P (M - 1)` vanish and `T R = D_k` (the
diagonal idempotent on the coordinates `≥ k`)  ⟹  `dim {v | v M = v} = k`.
-/

public section

namespace CFSG.LeanEval.Ore.Cyclic.RankCert

open Matrix

variable {K : Type*} [Field K] {n : ℕ}

/-- `D_k`: ones on the diagonal at positions `≥ k`. -/
@[expose] def dK (n k : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => if i = j ∧ k ≤ i.val then 1 else 0

/-- extension by zero of the first `k` coordinates. -/
@[expose] def extZ (n k : ℕ) : (Fin k → K) →ₗ[K] (Fin n → K) where
  toFun c i := if h : i.val < k then c ⟨i.val, h⟩ else 0
  map_add' c d := by funext i; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' r c := by funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

theorem vecMul_dK (k : ℕ) (c : Fin n → K) (j : Fin n) :
    (c ᵥ* (dK n k : Matrix (Fin n) (Fin n) K)) j = if k ≤ j.val then c j else 0 := by
  rw [vecMul, dotProduct]
  simp only [dK, Matrix.of_apply]
  by_cases hj : k ≤ j.val
  · rw [if_pos hj, Finset.sum_eq_single j]
    · simp [hj]
    · intro i _ hij; simp [hij]
    · simp
  · rw [if_neg hj]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hij : i = j
    · subst hij; simp [hj]
    · simp [hij]

theorem finrank_fix_of_cert {M P Pi R : Matrix (Fin n) (Fin n) K} {k : ℕ} (hk : k ≤ n)
    (h1 : P * Pi = 1) (h2 : Pi * P = 1) (h3 : ∀ i : Fin n, i.val < k → (P * (M - 1)) i = 0)
    (h4 : P * (M - 1) * R = dK n k) :
    Module.finrank K (LinearMap.eqLocus (vecMulLinear M) LinearMap.id) = k := by
  have hfix : ∀ v : Fin n → K, v ᵥ* (M - 1) = 0 ↔ v ᵥ* M = v := by
    intro v
    rw [Matrix.vecMul_sub, Matrix.vecMul_one, sub_eq_zero]
  set f := (vecMulLinear P).comp (extZ n k : (Fin k → K) →ₗ[K] (Fin n → K)) with hf_def
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    rw [hf_def, LinearMap.comp_apply, vecMulLinear_apply] at hc
    have e : extZ n k c = 0 := by
      calc extZ n k c = extZ n k c ᵥ* (P * Pi) := by rw [h1, vecMul_one]
        _ = 0 := by rw [← vecMul_vecMul, hc, zero_vecMul]
    funext i
    have := congrFun e ⟨i.val, by have := i.isLt; omega⟩
    simp only [extZ, LinearMap.coe_mk, AddHom.coe_mk, i.isLt, ↓reduceDIte] at this
    exact this
  have hrange : LinearMap.range f = LinearMap.eqLocus (vecMulLinear M) LinearMap.id := by
    ext v
    rw [LinearMap.mem_range, LinearMap.mem_eqLocus, vecMulLinear_apply, LinearMap.id_apply]
    constructor
    · rintro ⟨c, rfl⟩
      rw [← hfix, hf_def, LinearMap.comp_apply, vecMulLinear_apply, vecMul_vecMul, vecMul_eq_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp only [extZ, LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs with hi
      · rw [h3 i hi, smul_zero]
      · rw [zero_smul]
    · intro hv
      rw [← hfix] at hv
      obtain ⟨c, hc⟩ : ∃ c, c = v ᵥ* Pi := ⟨_, rfl⟩
      have hvc : v = c ᵥ* P := by rw [hc, vecMul_vecMul, h2, vecMul_one]
      have h0 : c ᵥ* (P * (M - 1)) = 0 := by rw [← vecMul_vecMul, ← hvc, hv]
      have hD : c ᵥ* (dK n k : Matrix (Fin n) (Fin n) K) = 0 := by
        rw [← h4, ← vecMul_vecMul, h0, zero_vecMul]
      refine ⟨fun i => c ⟨i.val, by have := i.isLt; omega⟩, ?_⟩
      rw [hf_def, LinearMap.comp_apply, vecMulLinear_apply]
      conv_rhs => rw [hvc]
      refine congrArg (fun w => w ᵥ* P) ?_
      funext j
      simp only [extZ, LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs with hj
      · rfl
      · have := congrFun hD j
        rw [vecMul_dK, if_pos (by omega)] at this
        exact this.symm
  rw [← hrange, LinearMap.finrank_range_of_inj hf, Module.finrank_fin_fun]

end CFSG.LeanEval.Ore.Cyclic.RankCert
