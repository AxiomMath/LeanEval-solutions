module

public import LeanEval.Ore.Sporadic.MLoc.C5B.Heis1
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.NormNum.Prime

/-!
# Independence of the `Pp q v` modulo the central element `z`

Hypotheses: `z` is central of order 5 and `[q i, q j] = z ^ ω i j`.  Then
`q i * Pp q v = z ^ (∑ j, ω i j * v j) * (Pp q v * q i)`, and if `Pp q v ∈ z^ℤ * Pp q w` then the symplectic
coordinates `ω v` and `ω w` agree modulo 5.
-/

public section

namespace CFSG.LeanEval.Ore.M.C5B

variable {G : Type*} [Group G]

/-- the extraspecial-type data -/
structure HeisData (G : Type*) [Group G] where
  z : G
  q : Fin 6 → G
  ω : Fin 6 → Fin 6 → ℕ
  s : Fin 6 → ℕ
  hzc : ∀ g : G, g * z = z * g
  hz5 : z ^ 5 = 1
  hz1 : z ≠ 1
  hcom : ∀ i j, q i * q j = z ^ ω i j * (q j * q i)
  hq5 : ∀ i, q i ^ 5 = z ^ s i

namespace HeisData

variable (D : HeisData G)

/-- Powers of the central element `z` commute with everything. -/
theorem zpow_comm (n : ℕ) (g : G) : g * D.z ^ n = D.z ^ n * g :=
  ((Commute.pow_right (show Commute g D.z from D.hzc g) n)).eq

/-- Commutation of `q i` past `q j ^ n` produces the central factor `z ^ (n · ω i j)`. -/
theorem sw_pow (i j : Fin 6) (n : ℕ) :
    D.q i * D.q j ^ n = D.z ^ (n * D.ω i j) * (D.q j ^ n * D.q i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc D.q i * D.q j ^ (n + 1) = (D.q i * D.q j ^ n) * D.q j := by rw [pow_succ, mul_assoc]
      _ = D.z ^ (n * D.ω i j) * (D.q j ^ n * D.q i) * D.q j := by rw [ih]
      _ = D.z ^ (n * D.ω i j) * (D.q j ^ n * (D.q i * D.q j)) := by simp only [mul_assoc]
      _ = D.z ^ (n * D.ω i j) * (D.q j ^ n * (D.z ^ D.ω i j * (D.q j * D.q i))) := by
          rw [D.hcom]
      _ = D.z ^ (n * D.ω i j) * (D.z ^ D.ω i j * (D.q j ^ n * (D.q j * D.q i))) := by
          rw [← mul_assoc (D.q j ^ n), D.zpow_comm, ← mul_assoc]
          simp only [mul_assoc]
      _ = D.z ^ ((n + 1) * D.ω i j) * (D.q j ^ (n + 1) * D.q i) := by
          rw [← mul_assoc, ← pow_add, pow_succ, mul_assoc, add_mul, one_mul]

/-- Commutation of `q i` past a product, accumulating central factors. -/
theorem sw_mul (i : Fin 6) {X Y : G} {a b : ℕ} (hX : D.q i * X = D.z ^ a * (X * D.q i))
    (hY : D.q i * Y = D.z ^ b * (Y * D.q i)) :
    D.q i * (X * Y) = D.z ^ (a + b) * ((X * Y) * D.q i) := by
  calc D.q i * (X * Y) = (D.q i * X) * Y := by rw [mul_assoc]
    _ = D.z ^ a * (X * D.q i) * Y := by rw [hX]
    _ = D.z ^ a * (X * (D.q i * Y)) := by simp only [mul_assoc]
    _ = D.z ^ a * (X * (D.z ^ b * (Y * D.q i))) := by rw [hY]
    _ = D.z ^ a * (D.z ^ b * (X * (Y * D.q i))) := by rw [← mul_assoc X, D.zpow_comm b X, mul_assoc]
    _ = D.z ^ (a + b) * ((X * Y) * D.q i) := by rw [← mul_assoc, ← pow_add]; simp only [mul_assoc]

/-- symplectic coordinate -/
@[expose] def phi (v : Fin 6 → ℕ) (i : Fin 6) : ℕ := ∑ j : Fin 6, v j * D.ω i j

/-- Commutation of `q i` past a monomial `Pp` produces the central factor `z ^ (ω · v)`. -/
theorem sw_Pp (i : Fin 6) (v : Fin 6 → ℕ) :
    D.q i * Pp D.q v = D.z ^ (D.phi v i) * (Pp D.q v * D.q i) := by
  have h := fun j : Fin 6 => D.sw_pow i j (v j)
  unfold Pp phi
  rw [Fin.sum_univ_six]
  have := D.sw_mul i (D.sw_mul i (D.sw_mul i (D.sw_mul i (D.sw_mul i (h 0) (h 1)) (h 2)) (h 3)) (h 4)) (h 5)
  convert this using 2

/-- The central element `z` of the Heisenberg datum has order 5. -/
theorem orderOf_z : orderOf D.z = 5 := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact orderOf_eq_prime D.hz5 D.hz1

/-- Every integer power of `z` is a natural power of `z`. -/
theorem zpow_exists_nat (m : ℤ) : ∃ n : ℕ, D.z ^ m = D.z ^ n := by
  refine ⟨(m % 5).toNat, ?_⟩
  have h0 : 0 ≤ m % 5 := Int.emod_nonneg _ (by norm_num)
  rw [← zpow_natCast, Int.toNat_of_nonneg h0]
  have := zpow_mod_orderOf D.z m
  rw [D.orderOf_z] at this
  exact this.symm

/-- Independence: if `Pp v = z ^ m · Pp w` then `phi v` and `phi w` agree mod 5 (this is where nondegeneracy enters). -/
theorem indep (v w : Fin 6 → ℕ) (m : ℤ) (h : Pp D.q v = D.z ^ m * Pp D.q w) (i : Fin 6) :
    D.phi v i % 5 = D.phi w i % 5 := by
  obtain ⟨n, hn⟩ := D.zpow_exists_nat m
  rw [hn] at h
  have h1 := D.sw_Pp i v
  have h2 := D.sw_Pp i w
  set X := Pp D.q w * D.q i with hX
  have e : D.z ^ (D.phi v i) * (D.z ^ n * X) = D.z ^ n * (D.z ^ (D.phi w i) * X) := by
    calc D.z ^ (D.phi v i) * (D.z ^ n * X)
        = D.z ^ (D.phi v i) * (Pp D.q v * D.q i) := by rw [h, hX]; simp only [mul_assoc]
      _ = D.q i * Pp D.q v := h1.symm
      _ = D.q i * (D.z ^ n * Pp D.q w) := by rw [h]
      _ = D.z ^ n * (D.q i * Pp D.q w) := by rw [← mul_assoc, D.zpow_comm n, mul_assoc]
      _ = D.z ^ n * (D.z ^ (D.phi w i) * X) := by rw [h2]
  have e2 : D.z ^ (D.phi v i + n) * X = D.z ^ (n + D.phi w i) * X := by
    rw [pow_add, pow_add, mul_assoc, mul_assoc]
    exact e
  have e3 : D.z ^ (D.phi v i + n) = D.z ^ (n + D.phi w i) := mul_right_cancel e2
  have e4 := pow_eq_pow_iff_modEq.1 e3
  rw [D.orderOf_z] at e4
  unfold Nat.ModEq at e4
  omega

end HeisData


end CFSG.LeanEval.Ore.M.C5B
