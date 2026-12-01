module

public import LeanEval.Ore.Lie.PSU.RankGauss.SiegelFlipAlg

/-!
# `GoodFlip` for singular `S`: the transvection core `a = 1 + n νᵀ`
-/

public section

namespace CFSG.LeanEval.Ore.SUn

open Matrix

variable {K : Type} [Field K] [CharP K 2]

theorem outer_mul_outer (v ζ n ν : Fin 3 → K) :
    Matrix.vecMulVec v ζ * Matrix.vecMulVec n ν = (ζ ⬝ᵥ n) • Matrix.vecMulVec v ν := by
  ext i j
  simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Fin.sum_univ_three, dotProduct]
  ring

theorem outer_sq (n ν v ρ : Fin 3 → K) :
    (Matrix.vecMulVec n ν + Matrix.vecMulVec v ρ) * (Matrix.vecMulVec n ν + Matrix.vecMulVec v ρ) =
      (ν ⬝ᵥ n) • Matrix.vecMulVec n ν + (ν ⬝ᵥ v) • Matrix.vecMulVec n ρ +
        (ρ ⬝ᵥ n) • Matrix.vecMulVec v ν + (ρ ⬝ᵥ v) • Matrix.vecMulVec v ρ := by
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, outer_mul_outer, outer_mul_outer,
    outer_mul_outer, outer_mul_outer]
  abel

theorem trans_ok {n ν v ζ : Fin 3 → K} (hn : n ≠ 0) (hν : ν ≠ 0) (hνn : ν ⬝ᵥ n = 0)
    (hv : v ≠ 0) (hζv : ζ ⬝ᵥ v = 0)
    (hcase : ζ ⬝ᵥ n ≠ 0 ∨ (ζ ⬝ᵥ n = 0 ∧ ν ⬝ᵥ v ≠ 0 ∧ ζ ≠ 0)) :
    OKcore ((1 + Matrix.vecMulVec v ζ) * (1 + Matrix.vecMulVec n ν)) := by
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  set β := ζ ⬝ᵥ n with hβ
  set α := ν ⬝ᵥ v with hα
  set ρ := ζ + β • ν with hρ
  have hρn : ρ ⬝ᵥ n = β := by
    rw [hρ, add_dotProduct, smul_dotProduct, hνn, smul_eq_mul, mul_zero, add_zero]
  have hρv : ρ ⬝ᵥ v = β * α := by
    simp [hρ, add_dotProduct, smul_dotProduct, hζv, hα]
  have ha2 : (1 + Matrix.vecMulVec v ζ) * (1 + Matrix.vecMulVec n ν) =
      1 + (Matrix.vecMulVec n ν + Matrix.vecMulVec v ρ) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, outer_mul_outer]
    rw [hρ]
    ext i j
    simp [Matrix.vecMulVec_apply, hβ]
    ring
  have hsq := outer_sq n ν v ρ
  rw [hνn, hρn, hρv, zero_smul, zero_add] at hsq
  have hdet : ((1 + Matrix.vecMulVec v ζ) * (1 + Matrix.vecMulVec n ν)).det = 1 := by
    rw [Matrix.det_mul, det_one_add_outer hζv, det_one_add_outer hνn, one_mul]
  rw [ha2] at hdet ⊢
  refine ⟨hdet, fun ν' hν1 _ h => ?_, fun h => ?_⟩
  · have h3 : Matrix.vecMulVec n ν + Matrix.vecMulVec v ρ = (ν' - 1) • (1 : Matrix (Fin 3) (Fin 3) K) := by
      rw [sub_smul, one_smul, ← h]; abel
    have h4 := congrArg Matrix.det h3
    rw [det_two_outer] at h4
    simp at h4
    exact hν1 (sub_eq_zero.1 (pow_eq_zero_iff (n := 3) (by norm_num) |>.1 h4.symm))
  · exfalso
    have hZ : (Matrix.vecMulVec n ν + Matrix.vecMulVec v ρ) *
        (Matrix.vecMulVec n ν + Matrix.vecMulVec v ρ) = 0 := by
      simpa using h
    rw [hsq] at hZ
    rcases hcase with hb | ⟨hb, ha', hζ0⟩
    · by_cases hα0 : α = 0
      · have h1 : β • Matrix.vecMulVec v ν = 0 := by
          have hZ' := hZ
          rw [show ν ⬝ᵥ v = 0 from hα0] at hZ'
          simpa only [hα0, zero_smul, mul_zero, zero_add, add_zero] using hZ'
        rcases smul_eq_zero.1 h1 with h | h
        · exact hb h
        · rcases vecMulVec_eq_zero_iff.1 h with h | h
          · exact hv h
          · exact hν h
      · have h' := congrArg (fun M => ν ᵥ* M) hZ
        simp only [Matrix.vecMul_add, Matrix.vecMul_smul, Matrix.vecMul_vecMulVec,
          Matrix.vecMul_zero, hνn, ← hα] at h'
        have hj : ∀ j, ν j = α * ρ j := by
          intro j
          have e := congrFun h' j
          simp at e
          have e2 : (β * α) * (ν j + α * ρ j) = 0 := by linear_combination e
          rcases mul_eq_zero.1 e2 with h | h
          · exact absurd h (mul_ne_zero hb hα0)
          · exact (CharTwo.add_eq_zero.1 h)
        have hνρ : ν = α • ρ := funext hj
        rw [hνρ, smul_dotProduct, hρn, smul_eq_mul] at hνn
        exact mul_ne_zero hα0 hb hνn
    · have h1 : α • Matrix.vecMulVec n ρ = 0 := by
        have hZ' := hZ
        rw [hb] at hZ'
        simpa only [zero_smul, zero_mul, add_zero] using hZ'
      have hρζ : ρ = ζ := by rw [hρ, hb]; simp
      rcases smul_eq_zero.1 h1 with h | h
      · exact ha' h
      · rcases vecMulVec_eq_zero_iff.1 h with h | h
        · exact hn h
        · exact hζ0 (hρζ ▸ h)

end CFSG.LeanEval.Ore.SUn
