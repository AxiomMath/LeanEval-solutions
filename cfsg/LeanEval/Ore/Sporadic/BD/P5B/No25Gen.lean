module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.PGroup

/-!
# Generic group theory for `No25B`

* two involutions differing by an element of odd order are conjugate (by a power of that element);
* a group of exponent dividing `5` extended centrally: `(xy)⁵ = x⁵ y⁵` when `[x, y]` is central of order dividing `5`.
-/

public section

namespace CFSG.LeanEval.Ore.BD.P5B

/-- Two involutions `a, w` with `a w⁻¹` of odd order are conjugate by a power of `a w⁻¹`. -/
theorem exists_conj_of_sq_eq_one {G : Type*} [Group G] {a w : G} (ha : a ^ 2 = 1) (hw : w ^ 2 = 1)
    (hodd : Odd (orderOf (a * w⁻¹))) : ∃ s ∈ Subgroup.zpowers (a * w⁻¹), a = s * w * s⁻¹ := by
  have hww : w * w = 1 := by rw [← pow_two]; exact hw
  have hw' : w⁻¹ = w := inv_eq_of_mul_eq_one_right hww
  set r := a * w⁻¹ with hr
  obtain ⟨k, hk⟩ := hodd
  have har : a = r * w := by rw [hr, hw', mul_assoc, hww, mul_one]
  have hinv : w * r * w = r⁻¹ := by
    have h1 : r * (w * r * w) = 1 := by
      have : r * (w * r * w) = a * a := by rw [har]; simp only [mul_assoc]
      rw [this, ← pow_two]; exact ha
    exact (eq_inv_of_mul_eq_one_right h1)
  have hconj : ∀ n : ℕ, w * r ^ n * w = (r ^ n)⁻¹ := by
    intro n
    have : (w * r * w⁻¹) ^ n = w * r ^ n * w⁻¹ := conj_pow
    rw [hw', hinv, inv_pow] at this
    exact this.symm
  refine ⟨r ^ (k + 1), Subgroup.pow_mem _ (Subgroup.mem_zpowers r) _, ?_⟩
  have hs2 : r ^ (k + 1) * r ^ (k + 1) = r := by
    rw [← pow_add, show k + 1 + (k + 1) = (2 * k + 1) + 1 by ring, pow_succ, ← hk,
      pow_orderOf_eq_one, one_mul]
  have h3 : w * (r ^ (k + 1))⁻¹ * w = r ^ (k + 1) := by
    have := hconj (k + 1)
    have h4 : w * (r ^ (k + 1))⁻¹ * w = (w * r ^ (k + 1) * w)⁻¹ := by
      rw [mul_inv_rev, mul_inv_rev, hw']; simp [mul_assoc]
    rw [h4, this, inv_inv]
  calc a = r * w := har
    _ = r ^ (k + 1) * r ^ (k + 1) * w := by rw [hs2]
    _ = r ^ (k + 1) * (w * (r ^ (k + 1))⁻¹ * w) * w := by rw [h3]
    _ = r ^ (k + 1) * w * (r ^ (k + 1))⁻¹ := by
        simp only [mul_assoc, hww, mul_one]

end CFSG.LeanEval.Ore.BD.P5B

namespace CFSG.LeanEval.Ore.BD.P5B

/-- `(xy)ⁿ = d^C(n,2) xⁿ yⁿ` when `y x = d x y` with `d` central. -/
theorem mul_pow_of_central_comm {G : Type*} [Group G] {x y d : G} (hd : ∀ g : G, g * d = d * g)
    (h : y * x = d * (x * y)) (n : ℕ) :
    (x * y) ^ n = d ^ (n.choose 2) * (x ^ n * y ^ n) := by
  have hdc : ∀ (g : G) (m : ℕ), g * d ^ m = d ^ m * g := fun g m =>
    (Commute.pow_right (show Commute g d from hd g) m).eq
  have key : ∀ n : ℕ, y ^ n * x = d ^ n * (x * y ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc y ^ (n + 1) * x = y * (y ^ n * x) := by rw [pow_succ']; group
        _ = y * (d ^ n * (x * y ^ n)) := by rw [ih]
        _ = d ^ n * (y * x) * y ^ n := by
            rw [← mul_assoc, hdc y n]; simp only [mul_assoc]
        _ = d ^ n * (d * (x * y)) * y ^ n := by rw [h]
        _ = d ^ (n + 1) * (x * y ^ (n + 1)) := by
            rw [pow_succ d, pow_succ' y]; simp only [mul_assoc]
  induction n with
  | zero => simp
  | succ n ih =>
    have hc : (n + 1).choose 2 = n + n.choose 2 := by
      rw [Nat.choose_succ_succ', Nat.choose_one_right]
    calc (x * y) ^ (n + 1) = (x * y) ^ n * (x * y) := pow_succ _ _
      _ = d ^ n.choose 2 * (x ^ n * (y ^ n * x) * y) := by rw [ih]; simp only [mul_assoc]
      _ = d ^ n.choose 2 * (x ^ n * (d ^ n * (x * y ^ n)) * y) := by rw [key]
      _ = d ^ n.choose 2 * (d ^ n * (x ^ (n + 1) * y ^ (n + 1))) := by
          rw [← mul_assoc (x ^ n), hdc (x ^ n) n, pow_succ x n, pow_succ y n]
          simp only [mul_assoc]
      _ = d ^ (n + 1).choose 2 * (x ^ (n + 1) * y ^ (n + 1)) := by
          rw [hc, add_comm n (n.choose 2), pow_add d (n.choose 2) n, mul_assoc]

/-- If `u ≡ w` modulo a normal subgroup and `w² = 1` then `u² ∈ N`. -/
theorem sq_mem_of_mul_inv_mem {G : Type*} [Group G] (N : Subgroup G) [N.Normal] {u w : G}
    (h : u * w⁻¹ ∈ N) (hw : w ^ 2 = 1) : u ^ 2 ∈ N := by
  have e : u ^ 2 = (u * w⁻¹) * (w * (u * w⁻¹) * w⁻¹) * w ^ 2 := by
    simp only [pow_two, mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left, mul_inv_cancel, inv_mul_cancel, mul_one]
  rw [e, hw, mul_one]
  exact N.mul_mem h (Subgroup.Normal.conj_mem inferInstance _ h w)

end CFSG.LeanEval.Ore.BD.P5B
