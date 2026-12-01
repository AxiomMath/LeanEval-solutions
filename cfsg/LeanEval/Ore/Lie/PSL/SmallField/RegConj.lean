module

public import LeanEval.Ore.Lie.PSL.SmallField.RegStep

public section

namespace CFSG.LeanEval.Ore.F2

open Matrix

variable {K : Type*} [Field K] {n : ℕ}

theorem conj_sub_one (T Ti B : Matrix (Fin n) (Fin n) K) (h1 : T * Ti = 1) (h2 : Ti * T = 1) :
    T * B * Ti - 1 = T * (B - 1) * Ti := by
  rw [mul_sub, sub_mul, mul_one, h1]

theorem conj_pow (T Ti N : Matrix (Fin n) (Fin n) K) (h1 : T * Ti = 1) (h2 : Ti * T = 1) (k : ℕ) :
    (T * N * Ti) ^ k = T * N ^ k * Ti := by
  induction k with
  | zero => simp [h1]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc T * N ^ k * Ti * (T * N * Ti) = T * N ^ k * (Ti * T) * N * Ti := by
          simp only [mul_assoc]
      _ = T * (N ^ k * N) * Ti := by rw [h2, mul_one]; simp only [mul_assoc]

theorem conj_eq_zero (T Ti X : Matrix (Fin n) (Fin n) K) (h1 : T * Ti = 1) (h2 : Ti * T = 1)
    (h : T * X * Ti = 0) : X = 0 := by
  have : Ti * (T * X * Ti) * T = X := by
    calc Ti * (T * X * Ti) * T = (Ti * T) * X * (Ti * T) := by simp only [mul_assoc]
      _ = X := by rw [h2]; simp
  rw [← this, h]; simp

theorem conj_mulVec (T Ti X : Matrix (Fin n) (Fin n) K) (c : Fin n → K) (h2 : Ti * T = 1) :
    (T * X * Ti) *ᵥ (T *ᵥ c) = T *ᵥ (X *ᵥ c) := by
  calc (T * X * Ti) *ᵥ (T *ᵥ c) = (T * X * Ti * T) *ᵥ c := by rw [mulVec_mulVec]
    _ = (T * X) *ᵥ c := by rw [mul_assoc (T * X), h2, mul_one]
    _ = T *ᵥ (X *ᵥ c) := by rw [mulVec_mulVec]

theorem conj_vecMul (T Ti X : Matrix (Fin n) (Fin n) K) (r : Fin n → K) (h2 : Ti * T = 1) :
    (r ᵥ* Ti) ᵥ* (T * X * Ti) = (r ᵥ* X) ᵥ* Ti := by
  calc (r ᵥ* Ti) ᵥ* (T * X * Ti) = r ᵥ* (Ti * (T * X * Ti)) := by rw [vecMul_vecMul]
    _ = r ᵥ* (X * Ti) := by rw [← mul_assoc Ti, ← mul_assoc, h2, one_mul]
    _ = (r ᵥ* X) ᵥ* Ti := by rw [vecMul_vecMul]

theorem mulVec_eq_zero_of_inv (T Ti : Matrix (Fin n) (Fin n) K) (h2 : Ti * T = 1) (v : Fin n → K)
    (h : T *ᵥ v = 0) : v = 0 := by
  have := congrArg (fun w => Ti *ᵥ w) h
  simpa [mulVec_mulVec, h2] using this

theorem vecMul_eq_zero_of_inv (T Ti : Matrix (Fin n) (Fin n) K) (h2 : Ti * T = 1) (v : Fin n → K)
    (h : v ᵥ* Ti = 0) : v = 0 := by
  have := congrArg (fun w => w ᵥ* T) h
  simpa [vecMul_vecMul, h2] using this

theorem isRegUnip_conj {B : Matrix (Fin n) (Fin n) K} (T Ti : Matrix (Fin n) (Fin n) K)
    (h1 : T * Ti = 1) (h2 : Ti * T = 1) (hB : CFSG.LeanEval.Ore.IsRegUnip B) :
    CFSG.LeanEval.Ore.IsRegUnip (T * B * Ti) := by
  obtain ⟨a, b⟩ := hB
  have e := conj_sub_one T Ti B h1 h2
  refine ⟨?_, ?_⟩
  · rw [e, conj_pow T Ti _ h1 h2]
    intro h
    exact a (conj_eq_zero T Ti _ h1 h2 h)
  · rw [e, conj_pow T Ti _ h1 h2, b]; simp

theorem rfact_conj {A : Matrix (Fin n) (Fin n) K} {c0 r0 : Fin n → K}
    (T Ti : Matrix (Fin n) (Fin n) K) (h1 : T * Ti = 1) (h2 : Ti * T = 1)
    (h : RFact A c0 r0) : RFact (T * A * Ti) (T *ᵥ c0) (r0 ᵥ* Ti) := by
  obtain ⟨B, E, hB, hE, rfl, hc, hr⟩ := h
  refine ⟨T * B * Ti, T * E * Ti, isRegUnip_conj T Ti h1 h2 hB, isRegUnip_conj T Ti h1 h2 hE,
    ?_, ?_, ?_⟩
  · calc T * (B * E) * Ti = T * B * (Ti * T) * E * Ti := by rw [h2, mul_one]; simp only [mul_assoc]
      _ = _ := by simp only [mul_assoc]
  · rw [conj_sub_one T Ti B h1 h2, conj_pow T Ti _ h1 h2, conj_mulVec T Ti _ _ h2]
    intro hz
    exact hc (mulVec_eq_zero_of_inv T Ti h2 _ hz)
  · rw [conj_sub_one T Ti E h1 h2, conj_pow T Ti _ h1 h2, conj_vecMul T Ti _ _ h2]
    intro hz
    exact hr (vecMul_eq_zero_of_inv T Ti h2 _ hz)

end CFSG.LeanEval.Ore.F2
