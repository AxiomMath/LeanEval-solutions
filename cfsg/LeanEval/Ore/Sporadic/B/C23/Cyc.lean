module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.Group

/-!
# B, 23: centralisers of a cyclic matrix over `F₂`

`c` a `22 × 22` matrix over `F₂` with a cyclic vector (Krylov rows `v c^i` form an invertible matrix).
Then every `s` commuting with `c` is a polynomial in `c`; if moreover `c ^ 2048 = c` then `s ^ 2048 = s`, so an
invertible `s` commuting with `c` has odd order dividing `2047`, and a `2`-element is trivial.
-/

public section

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1000000

namespace CFSG.LeanEval.Ore.B23

open Matrix

local notation "Mt" => Matrix (Fin 22) (Fin 22) (ZMod 2)

/-- the Krylov rows `v c^i` -/
@[expose] def kry (c : Mt) (v : Fin 22 → ZMod 2) : Mt := Matrix.of fun i => v ᵥ* c ^ (i : ℕ)

theorem comb_eq (c : Mt) (v b : Fin 22 → ZMod 2) :
    b ᵥ* kry c v = v ᵥ* ∑ i : Fin 22, b i • c ^ (i : ℕ) := by
  rw [Matrix.vecMul_eq_sum, Matrix.vecMul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.vecMul_smul]
  rfl

theorem ext_vecMul (M N : Mt) (h : ∀ u : Fin 22 → ZMod 2, u ᵥ* M = u ᵥ* N) : M = N := by
  ext i j
  have := congrFun (h (Pi.single i 1)) j
  simpa [Matrix.vecMul, dotProduct, Pi.single_apply] using this

theorem pow_comm' {c s : Mt} (hs : s * c = c * s) : ∀ n : ℕ, s * c ^ n = c ^ n * s
  | 0 => by rw [pow_zero, mul_one, one_mul]
  | n + 1 => by rw [pow_succ, ← mul_assoc, pow_comm' hs n, mul_assoc, hs, ← mul_assoc]

theorem commute_poly {c s : Mt} (hs : s * c = c * s) (a : Fin 22 → ZMod 2) :
    s * ∑ i : Fin 22, a i • c ^ (i : ℕ) = (∑ i : Fin 22, a i • c ^ (i : ℕ)) * s := by
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, pow_comm' hs]

theorem poly_comm_c {c : Mt} (a : Fin 22 → ZMod 2) :
    (∑ i : Fin 22, a i • c ^ (i : ℕ)) * c = c * ∑ i : Fin 22, a i • c ^ (i : ℕ) :=
  (commute_poly (rfl : c * c = c * c) a).symm

theorem commute_poly_poly {c : Mt} (a b : Fin 22 → ZMod 2) :
    (∑ i : Fin 22, a i • c ^ (i : ℕ)) * (∑ i : Fin 22, b i • c ^ (i : ℕ)) =
      (∑ i : Fin 22, b i • c ^ (i : ℕ)) * (∑ i : Fin 22, a i • c ^ (i : ℕ)) :=
  commute_poly (poly_comm_c a) b

/-- an invertible Krylov matrix: the commutant of `c` consists of polynomials in `c` -/
theorem commutant_of_cyclic (c : Mt) (v : Fin 22 → ZMod 2) (hK : IsUnit (kry c v).det)
    (s : Mt) (hs : s * c = c * s) : ∃ a : Fin 22 → ZMod 2, s = ∑ i : Fin 22, a i • c ^ (i : ℕ) := by
  obtain ⟨K, hKdef⟩ : ∃ K : Mt, K = kry c v := ⟨_, rfl⟩
  rw [← hKdef] at hK
  have h1 : K * K⁻¹ = 1 := Matrix.mul_nonsing_inv _ hK
  have h2 : K⁻¹ * K = 1 := Matrix.nonsing_inv_mul _ hK
  have hrep : ∀ u : Fin 22 → ZMod 2, u = (u ᵥ* K⁻¹) ᵥ* K := fun u => by
    rw [Matrix.vecMul_vecMul, h2, Matrix.vecMul_one]
  have hcomb : ∀ b : Fin 22 → ZMod 2, b ᵥ* K = v ᵥ* ∑ i : Fin 22, b i • c ^ (i : ℕ) := fun b => by
    rw [hKdef]; exact comb_eq c v b
  refine ⟨(v ᵥ* s) ᵥ* K⁻¹, ext_vecMul _ _ fun u => ?_⟩
  obtain ⟨a, ha⟩ : ∃ a, a = (v ᵥ* s) ᵥ* K⁻¹ := ⟨_, rfl⟩
  rw [← ha]
  obtain ⟨q, hq⟩ : ∃ q : Mt, q = ∑ i : Fin 22, a i • c ^ (i : ℕ) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = u ᵥ* K⁻¹ := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : Mt, p = ∑ i : Fin 22, b i • c ^ (i : ℕ) := ⟨_, rfl⟩
  have hvs : v ᵥ* s = v ᵥ* q := by
    rw [hq, ← hcomb, ha, ← hrep]
  have hu : u = v ᵥ* p := by
    rw [hp, ← hcomb, hb, ← hrep]
  have hsp : s * p = p * s := by rw [hp]; exact commute_poly hs b
  have hpq : p * q = q * p := by rw [hp, hq]; exact commute_poly_poly b a
  rw [← hq]
  calc u ᵥ* s = (v ᵥ* p) ᵥ* s := by rw [← hu]
    _ = v ᵥ* (p * s) := by rw [Matrix.vecMul_vecMul]
    _ = v ᵥ* (s * p) := by rw [hsp]
    _ = (v ᵥ* s) ᵥ* p := by rw [Matrix.vecMul_vecMul]
    _ = (v ᵥ* q) ᵥ* p := by rw [hvs]
    _ = v ᵥ* (q * p) := by rw [Matrix.vecMul_vecMul]
    _ = v ᵥ* (p * q) := by rw [hpq]
    _ = (v ᵥ* p) ᵥ* q := by rw [Matrix.vecMul_vecMul]
    _ = u ᵥ* q := by rw [← hu]

theorem add_self_eq_zero' (M : Mt) : M + M = 0 := by
  ext i j
  simp [CharTwo.add_self_eq_zero]

theorem frob2 {x y : Mt} (h : Commute x y) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  have hyx : y * x = x * y := h.symm.eq
  calc (x + y) ^ 2 = x * x + x * y + (y * x + y * y) := by rw [sq, add_mul, mul_add, mul_add]
    _ = x ^ 2 + y ^ 2 + (x * y + x * y) := by rw [hyx, sq, sq]; abel
    _ = x ^ 2 + y ^ 2 := by rw [add_self_eq_zero', add_zero]

theorem sq_sum (c : Mt) (e : Fin 22 → ℕ) (S : Finset (Fin 22)) :
    (∑ i ∈ S, c ^ e i) ^ 2 = ∑ i ∈ S, c ^ (2 * e i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, frob2, ih, ← pow_mul, pow_mul']
    · simp [pow_mul]
    · exact Commute.sum_right _ _ _ fun i _ => (Commute.pow_pow_self c _ _)

theorem pow2_sum (c : Mt) (S : Finset (Fin 22)) (k : ℕ) :
    (∑ i ∈ S, c ^ (i : ℕ)) ^ (2 ^ k) = ∑ i ∈ S, c ^ (2 ^ k * (i : ℕ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ih, sq_sum c (fun i => 2 ^ k * (i : ℕ)) S]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1; ring

/-- the commutant of a cyclic `c` with `c ^ (2^k) = c` is fixed by the `2^k`-power map -/
theorem commutant_frob (c : Mt) (v : Fin 22 → ZMod 2) (hK : IsUnit (kry c v).det) (k : ℕ)
    (hc : c ^ (2 ^ k) = c) (s : Mt) (hs : s * c = c * s) : s ^ (2 ^ k) = s := by
  classical
  obtain ⟨a, rfl⟩ := commutant_of_cyclic c v hK s hs
  have ha : ∀ i, a i • c ^ (i : ℕ) = if a i = 1 then c ^ (i : ℕ) else 0 := by
    intro i
    have : a i = 0 ∨ a i = 1 := by
      generalize a i = x
      revert x
      decide
    rcases this with h | h <;> simp [h]
  simp only [ha, ← Finset.sum_filter]
  rw [pow2_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_mul, hc]

end CFSG.LeanEval.Ore.B23
