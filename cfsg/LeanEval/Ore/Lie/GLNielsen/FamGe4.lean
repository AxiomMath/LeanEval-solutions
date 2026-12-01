module

public import LeanEval.Ore.Lie.PSU.Small2.Defs
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# P3c helpers: reciprocal polynomials of products of linear factors, and `UReg` for the pattern
`(X - x)(X - y)(X - z)^k`
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Polynomial CFSG.LeanEval.Ore.SUn.Small2

variable {K : Type*} [Field K]

theorem reverse_X_sub_C'' (b : K) : (X - C b : K[X]).reverse = 1 - C b * X := by
  have h : (X - C b : K[X]).natDegree = 1 := natDegree_X_sub_C b
  ext i
  rw [coeff_reverse, h]
  rcases i with _ | _ | i
  · rw [revAt_le (by omega)]
    simp [coeff_one, coeff_X]
  · rw [revAt_le (by omega)]
    simp [coeff_one, coeff_X]
  · rw [revAt_eq_self_of_lt (by omega)]
    simp [coeff_one, coeff_X]

theorem frev_X_sub_C_fg4 {a : K} (ha : a ≠ 0) : frev (X - C a) = X - C a⁻¹ := by
  have h0 : (X - C a : K[X]).coeff 0 = -a := by simp
  unfold frev
  rw [h0, reverse_X_sub_C'']
  have h1 : (C (-a)⁻¹ : K[X]) = -C a⁻¹ := by rw [inv_neg, C_neg]
  have h2 : (C a⁻¹ : K[X]) * C a = 1 := by rw [← C_mul, inv_mul_cancel₀ ha, C_1]
  rw [h1]
  linear_combination X * h2

theorem frev_mul' {p q : K[X]} : frev (p * q) = frev p * frev q := by
  unfold frev
  rw [Polynomial.mul_coeff_zero, Polynomial.reverse_mul_of_domain, mul_inv, C_mul]
  ring

theorem frev_one : frev (1 : K[X]) = 1 := by
  simp only [frev, coeff_one_zero, inv_one, C_1, one_mul]
  simpa using reverse_C (1 : K)

theorem frev_pow' (p : K[X]) (k : ℕ) : frev (p ^ k) = frev p ^ k := by
  induction k with
  | zero => simp [frev_one]
  | succ k ih => rw [pow_succ, frev_mul', ih, pow_succ]

theorem cop_lin {a b : K} (h : a ≠ b) : IsCoprime (X - C a) (X - C b) := by
  have hab : a - b ≠ 0 := sub_ne_zero.2 h
  refine ⟨-C (a - b)⁻¹, C (a - b)⁻¹, ?_⟩
  have h1 : (C (a - b)⁻¹ : K[X]) * C (a - b) = 1 := by rw [← C_mul, inv_mul_cancel₀ hab, C_1]
  have h2 : (C (a - b) : K[X]) = C a - C b := C_sub
  rw [h2] at h1
  linear_combination h1

theorem cop_inv {a b : K} (hb : b ≠ 0) (h : a * b ≠ 1) : IsCoprime (X - C a) (X - C b⁻¹) := by
  apply cop_lin
  intro h0
  apply h
  rw [h0, inv_mul_cancel₀ hb]

/-- `UReg` for the three-root pattern -/
theorem ureg_pat3 {σ : K →+* K} {x y z : K} (k : ℕ) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hσz : σ z = z) (h : ∀ s ∈ ({x, y, z} : Set K), ∀ t ∈ ({x, y, z} : Set K), s * σ t ≠ 1) :
    UReg σ ((X - C x) * (X - C y) * (X - C z) ^ k) := by
  have hσx : σ x ≠ 0 := by simpa using hx
  have hσy : σ y ≠ 0 := by simpa using hy
  have hmap : ((X - C x) * (X - C y) * (X - C z) ^ k).map σ =
      (X - C (σ x)) * (X - C (σ y)) * (X - C z) ^ k := by
    simp [Polynomial.map_mul, Polynomial.map_pow, hσz]
  unfold UReg
  rw [hmap, frev_mul', frev_mul', frev_pow', frev_X_sub_C_fg4 hσx, frev_X_sub_C_fg4 hσy,
    frev_X_sub_C_fg4 hz]
  have c1 : ∀ s ∈ ({x, y, z} : Set K), ∀ t ∈ ({σ x, σ y, z} : Set K) , t ≠ 0 → s * t ≠ 1 →
      IsCoprime (X - C s) (X - C t⁻¹) := fun s _ t _ ht hst => cop_inv ht hst
  have hx' : x ∈ ({x, y, z} : Set K) := by simp
  have hy' : y ∈ ({x, y, z} : Set K) := by simp
  have hz' : z ∈ ({x, y, z} : Set K) := by simp
  have hx2 : x ∈ ({x, y, z} : Set K) := hx'
  refine IsCoprime.mul_left (IsCoprime.mul_left ?_ ?_) (IsCoprime.pow_left ?_) <;>
    refine IsCoprime.mul_right (IsCoprime.mul_right ?_ ?_) (IsCoprime.pow_right ?_) <;>
    apply cop_inv (by simp [*]) <;> simp_all

/-- the three-root pattern -/
@[expose] noncomputable def pat3Poly (x y z : K) (k : ℕ) : K[X] := (X - C x) * (X - C y) * (X - C z) ^ k

theorem pat3Poly_monic (x y z : K) (k : ℕ) : (pat3Poly x y z k).Monic :=
  ((monic_X_sub_C x).mul (monic_X_sub_C y)).mul ((monic_X_sub_C z).pow k)

theorem natDegree_two' (a b : K) : ((X - C a) * (X - C b)).natDegree = 2 := by
  rw [(monic_X_sub_C a).natDegree_mul (monic_X_sub_C b), natDegree_X_sub_C, natDegree_X_sub_C]

theorem pat3Poly_natDegree (x y z : K) (k : ℕ) : (pat3Poly x y z k).natDegree = k + 2 := by
  unfold pat3Poly
  rw [((monic_X_sub_C x).mul (monic_X_sub_C y)).natDegree_mul ((monic_X_sub_C z).pow k),
    (monic_X_sub_C x).natDegree_mul (monic_X_sub_C y), natDegree_pow, natDegree_X_sub_C,
    natDegree_X_sub_C, natDegree_X_sub_C]
  ring

theorem pat3Poly_coeff_zero (x y z : K) (k : ℕ) : (pat3Poly x y z k).coeff 0 = x * y * (-z) ^ k := by
  unfold pat3Poly
  rw [coeff_zero_eq_eval_zero]
  simp

theorem frev_pat3 {x y z : K} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (k : ℕ) :
    frev (pat3Poly x y z k) = pat3Poly x⁻¹ y⁻¹ z⁻¹ k := by
  unfold pat3Poly
  rw [frev_mul', frev_mul', frev_pow', frev_X_sub_C_fg4 hx, frev_X_sub_C_fg4 hy, frev_X_sub_C_fg4 hz]

theorem ureg_pat3' {σ : K →+* K} {x y z : K} (k : ℕ) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hσz : σ z = z) (h : ∀ s ∈ ({x, y, z} : Set K), ∀ t ∈ ({x, y, z} : Set K), s * σ t ≠ 1) :
    UReg σ (pat3Poly x y z k) := ureg_pat3 k hx hy hz hσz h

theorem cop_pat3 {x y z : K} (k : ℕ) (hxz : x ≠ z) (hyz : y ≠ z) :
    IsCoprime ((X - C x) * (X - C y)) ((X - C z) ^ k) :=
  IsCoprime.pow_right (IsCoprime.mul_left (cop_lin hxz) (cop_lin hyz))

end CFSG.LeanEval.Ore.GLNielsen
