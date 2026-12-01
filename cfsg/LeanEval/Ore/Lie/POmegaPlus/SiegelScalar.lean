module

public import LeanEval.Ore.Lie.POmegaPlus.SiegelBigCell
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Escaping a scalar Levi part

If the big-cell Levi part of `g ∈ Ω` is a scalar `c ≠ 1` (so `A = a • 1`, `a = c⁻¹`, `aⁿ = 1`) and `C ≠ 0`, then
`up(S₀)`-conjugation by `S₀ = u vᵀ − v uᵀ` (`⟨u,v⟩` totally isotropic for `C`) turns `A` into `a • 1 + S₀ C`
= `a • (1 + nilpotent ≠ 0)`: determinant `1`, not scalar.
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix

variable {n : ℕ} {K : Type} [Field K]

theorem det_one_add_sq_zero (u v a b : Fin n → K) (h1 : a ⬝ᵥ u = 0) (h2 : a ⬝ᵥ v = 0)
    (h3 : b ⬝ᵥ u = 0) (h4 : b ⬝ᵥ v = 0) :
    (1 + (vecMulVec u a - vecMulVec v b) : Matrix (Fin n) (Fin n) K).det = 1 := by
  let U : Matrix (Fin n) (Fin 2) K := Matrix.of fun i j => if j = 0 then u i else v i
  let W : Matrix (Fin 2) (Fin n) K := Matrix.of fun j i => if j = 0 then a i else - b i
  have e : (vecMulVec u a - vecMulVec v b : Matrix (Fin n) (Fin n) K) = U * W := by
    ext i j
    simp [U, W, Matrix.mul_apply, Fin.sum_univ_two, vecMulVec_apply]
    ring
  rw [e, Matrix.det_one_add_mul_comm]
  have : W * U = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, W, Matrix.mul_apply, dotProduct, Finset.sum_neg_distrib] at h1 h2 h3 h4 ⊢ <;>
      first | exact h1 | exact h2 | exact h3 | exact h4 | simp [h1, h2, h3, h4]
  rw [this]; simp



theorem exists_ker_not_mem_span' {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {ι : Type*} [Fintype ι] (f : V →ₗ[K] (ι → K)) (hd : Fintype.card ι + 2 ≤ Module.finrank K V)
    (x : V) : ∃ u, f u = 0 ∧ u ∉ Submodule.span K {x} := by
  by_contra hno
  push Not at hno
  have hle : LinearMap.ker f ≤ Submodule.span K {x} := fun u hu => hno u hu
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  have h2 : Module.finrank K (LinearMap.range f) ≤ Fintype.card ι :=
    (Submodule.finrank_le _).trans (by simp)
  have h3 : Module.finrank K (LinearMap.ker f) ≤ 1 :=
    (Submodule.finrank_mono hle).trans ((finrank_span_le_card ({x} : Set V)).trans (by simp))
  omega

theorem escape_scalar (hn : 3 ≤ n) (a : K) (ha : a ≠ 0) (hadet : a ^ n = 1)
    (C : Matrix (Fin n) (Fin n) K) (hC : C ≠ 0)
    (hAC : Alt ((a • (1 : Matrix (Fin n) (Fin n) K))ᵀ * C)) :
    ∃ S₀ : Matrix (Fin n) (Fin n) K, Alt S₀ ∧ (a • (1 : Matrix (Fin n) (Fin n) K) + S₀ * C).det = 1 ∧
      ∀ d : K, a • (1 : Matrix (Fin n) (Fin n) K) + S₀ * C ≠ d • 1 := by
  classical
  have hCalt : Alt C := by
    intro y
    have := hAC y
    simp only [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at this
    exact (mul_eq_zero.mp this).resolve_left ha
  obtain ⟨i, j, hij⟩ : ∃ i j, C i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hC (by ext i j; exact h i j)
  let u : Fin n → K := Pi.single i 1
  let w : Fin n → K := C *ᵥ u
  let f : (Fin n → K) →ₗ[K] (Fin 1 → K) := Matrix.mulVecLin (Matrix.of fun (_ : Fin 1) k => w k)
  obtain ⟨v, hfv, hv⟩ := exists_ker_not_mem_span' f (by simp; omega) u
  have hvw : v ⬝ᵥ w = 0 := by
    have h0 := congrFun hfv 0
    have e : f v 0 = ∑ k, w k * v k := by
      simp [f, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    rw [e] at h0
    simpa [dotProduct, mul_comm] using h0
  have huu : u ⬝ᵥ (C *ᵥ u) = 0 := hCalt u
  have hvv : v ⬝ᵥ (C *ᵥ v) = 0 := hCalt v
  have hvu : v ⬝ᵥ (C *ᵥ u) = 0 := hvw
  have huv : u ⬝ᵥ (C *ᵥ v) = 0 := by
    have h := hCalt (u + v)
    simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct] at h
    rw [huu, hvv, hvu] at h
    simpa using h
  -- row vectors
  let r1 : Fin n → K := v ᵥ* C
  let r2 : Fin n → K := u ᵥ* C
  have hr1u : r1 ⬝ᵥ u = 0 := by show (v ᵥ* C) ⬝ᵥ u = 0; rw [← Matrix.dotProduct_mulVec]; exact hvu
  have hr1v : r1 ⬝ᵥ v = 0 := by show (v ᵥ* C) ⬝ᵥ v = 0; rw [← Matrix.dotProduct_mulVec]; exact hvv
  have hr2u : r2 ⬝ᵥ u = 0 := by show (u ᵥ* C) ⬝ᵥ u = 0; rw [← Matrix.dotProduct_mulVec]; exact huu
  have hr2v : r2 ⬝ᵥ v = 0 := by show (u ᵥ* C) ⬝ᵥ v = 0; rw [← Matrix.dotProduct_mulVec]; exact huv
  let S₀ : Matrix (Fin n) (Fin n) K := vecMulVec u v - vecMulVec v u
  have hS₀alt : Alt S₀ := by
    intro y
    have e1 : y ⬝ᵥ (vecMulVec u v *ᵥ y) = (y ⬝ᵥ u) * (v ⬝ᵥ y) := by
      simp only [dotProduct, mulVec, vecMulVec_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    have e2 : y ⬝ᵥ (vecMulVec v u *ᵥ y) = (y ⬝ᵥ v) * (u ⬝ᵥ y) := by
      simp only [dotProduct, mulVec, vecMulVec_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    simp only [S₀, Matrix.sub_mulVec, dotProduct_sub, e1, e2]
    rw [dotProduct_comm v y, dotProduct_comm u y]; ring
  have hN : S₀ * C = vecMulVec u r1 - vecMulVec v r2 := by
    ext x z
    simp only [S₀, Matrix.sub_apply, Matrix.mul_apply, vecMulVec_apply, r1, r2, Matrix.vecMul, dotProduct,
      sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  have hr2j : r2 j = C i j := by
    simp [r2, u, Matrix.vecMul, dotProduct, Pi.single_apply]
  have hNne : S₀ * C ≠ 0 := by
    intro h0
    rw [hN] at h0
    apply hv
    rw [Submodule.mem_span_singleton]
    refine ⟨r1 j / r2 j, ?_⟩
    funext x
    have := congrFun (congrFun h0 x) j
    simp only [Matrix.sub_apply, vecMulVec_apply, Matrix.zero_apply] at this
    have hne : r2 j ≠ 0 := by rw [hr2j]; exact hij
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination this
  have hNsq : (S₀ * C) * (S₀ * C) = 0 := by
    rw [hN]
    ext x z
    simp [Matrix.mul_apply, vecMulVec_apply, Matrix.sub_apply, dotProduct, sub_mul, mul_sub,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have key : ∀ (α β : K) (p q : Fin n → K), ∑ k, α * p k * (q k * β) = α * β * (p ⬝ᵥ q) := by
      intro α β p q
      simp only [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp only [key, hr1u, hr1v, hr2u, hr2v]
    ring
  refine ⟨S₀, hS₀alt, ?_, ?_⟩
  · have hM : a • (1 : Matrix (Fin n) (Fin n) K) + S₀ * C =
        a • (1 + (vecMulVec u (a⁻¹ • r1) - vecMulVec v (a⁻¹ • r2))) := by
      rw [hN]
      ext x z
      by_cases hxz : x = z <;> simp [vecMulVec_apply, Matrix.one_apply, hxz] <;> field_simp
    rw [hM, Matrix.det_smul, det_one_add_sq_zero]
    · simp [hadet]
    · simp [dotProduct_smul, hr1u]
    · simp [dotProduct_smul, hr1v]
    · simp [dotProduct_smul, hr2u]
    · simp [dotProduct_smul, hr2v]
  · intro d hd
    have h1 : S₀ * C = (d - a) • (1 : Matrix (Fin n) (Fin n) K) := by
      have := congrArg (fun M => M - a • (1 : Matrix (Fin n) (Fin n) K)) hd
      simpa [sub_smul] using this
    have h2 : ((d - a) * (d - a)) • (1 : Matrix (Fin n) (Fin n) K) = 0 := by
      rw [← hNsq, h1, smul_mul_smul_comm]; simp
    have hda : d - a = 0 := by
      have h3 := congrFun (congrFun h2 ⟨0, by omega⟩) ⟨0, by omega⟩
      simpa using h3
    rw [hda, zero_smul] at h1
    exact hNne h1

end CFSG.LeanEval.Ore
