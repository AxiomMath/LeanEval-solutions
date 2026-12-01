module

public import LeanEval.Ore.Lie.PSL.SmallField.F3.T3Cert
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic

public section

namespace CFSG.LeanEval.Ore.F3

open Matrix Polynomial CFSG.LeanEval.Ore

instance fact_prime_three'' : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- decode a `3 × 3` matrix over `F₃` from 9 trits -/
@[expose] def dm3 (c : ℕ) : Matrix (Fin 3) (Fin 3) (ZMod 3) :=
  Matrix.of fun i j => (((c / 3 ^ (3 * (i : ℕ) + (j : ℕ))) % 3 : ℕ) : ZMod 3)

/-- decode a vector over `F₃` from 3 trits -/
@[expose] def dv3 (c : ℕ) : Fin 3 → ZMod 3 := fun i => (((c / 3 ^ (i : ℕ)) % 3 : ℕ) : ZMod 3)

/-- one certificate `(B, E, E⁻¹, vB, vE, f, φ)` for `A0 = B * E` -/
@[expose] def ValidF (A0 : Matrix (Fin 3) (Fin 3) (ZMod 3)) (t : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Prop :=
  A0 = dm3 t.1 * dm3 t.2.1 ∧ dm3 t.2.1 * dm3 t.2.2.1 = 1 ∧
  (dm3 t.1).trace = 1 ∧ c2m (dm3 t.1) = 1 ∧ (dm3 t.1).det = 1 ∧
    (krylovMat (dm3 t.1) (dv3 t.2.2.2.1)).det ≠ 0 ∧
  (dm3 t.2.2.1).trace = 1 ∧ c2m (dm3 t.2.2.1) = 1 ∧ (dm3 t.2.2.1).det = 1 ∧
    (krylovMat (dm3 t.2.2.1) (dv3 t.2.2.2.2.1)).det ≠ 0 ∧
  dv3 t.2.2.2.2.2.2 ᵥ* (dm3 t.1 - 1) = 0 ∧ dv3 t.2.2.2.2.2.1 ≠ 0 ∧
    (dm3 t.2.1 - 1) *ᵥ dv3 t.2.2.2.2.2.1 = 0

instance (A0 : Matrix (Fin 3) (Fin 3) (ZMod 3)) (t : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :
    Decidable (ValidF A0 t) := by
  unfold ValidF; infer_instance

section map

variable {K : Type*} [Field K]

theorem krylovMat_map (e : ZMod 3 ≃+* K) {m : ℕ} (M : Matrix (Fin m) (Fin m) (ZMod 3))
    (v : Fin m → ZMod 3) : krylovMat (M.map e) (e ∘ v) = (krylovMat M v).map e := by
  ext i j
  simp only [krylovMat, Matrix.of_apply, Matrix.map_apply]
  have hpow : (M.map e) ^ (j : ℕ) = (M ^ (j : ℕ)).map e :=
    (map_pow (RingHom.mapMatrix e.toRingHom) M (j : ℕ)).symm
  rw [hpow]
  have := RingHom.map_mulVec e.toRingHom (M ^ (j : ℕ)) v i
  simpa using this.symm

theorem c2m_map (e : ZMod 3 ≃+* K) (M : Matrix (Fin 3) (Fin 3) (ZMod 3)) :
    c2m (M.map e) = e (c2m M) := by
  simp [c2m, map_add, map_mul, map_sub]

theorem valid_to_rfact (e : ZMod 3 ≃+* K) (A0 : Matrix (Fin 3) (Fin 3) (ZMod 3))
    (t : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (hv : ValidF A0 t) (c0 r0 : Fin 3 → K)
    (hφ : (e ∘ dv3 t.2.2.2.2.2.2) ⬝ᵥ c0 ≠ 0) (hf : r0 ⬝ᵥ (e ∘ dv3 t.2.2.2.2.2.1) ≠ 0) :
    RFactZ (A0.map e) c0 r0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hv
  have hdet : ∀ M : Matrix (Fin 3) (Fin 3) (ZMod 3), (M.map e).det = e M.det := fun M =>
    (RingHom.map_det e.toRingHom M).symm
  have htr : ∀ M : Matrix (Fin 3) (Fin 3) (ZMod 3), (M.map e).trace = e M.trace := fun M => by
    simp [Matrix.trace]
  have hunit : ∀ (M : Matrix (Fin 3) (Fin 3) (ZMod 3)) (v : Fin 3 → ZMod 3),
      (krylovMat M v).det ≠ 0 → IsUnit (krylovMat (M.map e) (e ∘ v)) := by
    intro M v hd
    rw [krylovMat_map, Matrix.isUnit_iff_isUnit_det, hdet, isUnit_iff_ne_zero]
    exact fun h => hd (e.injective (by simpa using h))
  refine rfactZ_of_cert (A0.map e) ((dm3 t.1).map e) ((dm3 t.2.1).map e) ((dm3 t.2.2.1).map e)
    (e ∘ dv3 t.2.2.2.1) (e ∘ dv3 t.2.2.2.2.1) (e ∘ dv3 t.2.2.2.2.2.1) (e ∘ dv3 t.2.2.2.2.2.2) c0 r0
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hφ ?_ ?_ hf
  · rw [h1, Matrix.map_mul]
  · rw [← Matrix.map_mul, h2, Matrix.map_one _ (map_zero e) (map_one e)]
  · rw [htr, h3, map_one]
  · rw [c2m_map, h4, map_one]
  · rw [hdet, h5, map_one]
  · exact hunit _ _ h6
  · rw [htr, h7, map_one]
  · rw [c2m_map, h8, map_one]
  · rw [hdet, h9, map_one]
  · exact hunit _ _ h10
  · have : (e ∘ dv3 t.2.2.2.2.2.2) ᵥ* ((dm3 t.1).map e - 1) = 0 := by
      have hs : (dm3 t.1).map e - 1 = ((dm3 t.1) - 1).map e := by
        ext i j; by_cases hij : i = j <;> simp [Matrix.sub_apply, Matrix.one_apply, hij]
      rw [hs]
      ext j
      have := congrFun h11 j
      have h' := congrArg e this
      simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Function.comp_apply, Pi.zero_apply,
        map_sum, map_mul, map_zero] at h' ⊢
      exact h'
    exact this
  · intro h; apply h12; ext i; exact e.injective (by simpa using congrFun h i)
  · have hs : (dm3 t.2.1).map e - 1 = ((dm3 t.2.1) - 1).map e := by
      ext i j; by_cases hij : i = j <;> simp [Matrix.sub_apply, Matrix.one_apply, hij]
    rw [hs]
    have := RingHom.map_mulVec e.toRingHom ((dm3 t.2.1) - 1) (dv3 t.2.2.2.2.2.1)
    ext i
    have h' := this i
    rw [h13] at h'
    simpa using h'.symm

end map

end CFSG.LeanEval.Ore.F3
