module

public import LeanEval.Ore.Sporadic.LyR3.Kit
public import LeanEval.Ore.Sporadic.LyR3.StrongReal
import CFSG.Certificates.Kernel.Common.Harness

/-!
# Ly: `g21 = aStar 3` of order 21, inverted by an involution `v21` of `K = G2(5)`
-/

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.LyR3.Kit

open CFSG.Sporadic.Ly CFSG.Sporadic.LySchreier

/-- an involution of `K` inverting `aStar 3` (33 letters over the `K`-alphabet) -/
@[expose] def v21 : List Int :=
  [7, -5, 6, -7, -5, 3, 7, -6, 7, -4, -3, -3, 5, -4, 3, -6, -5, 7, 4, -3, -4, 7, -5, -6, -7, -3,
    -7, -7, -6, -7, 4, -6, -5]

theorem pow21 : Nat.beq (pk (List.replicate 21 4)) (pk []) = true := by quickRfl
theorem ne21_3 : Bool.not (Nat.beq (pk (List.replicate 3 4)) (pk [])) = true := by quickRfl
theorem ne21_7 : Bool.not (Nat.beq (pk (List.replicate 7 4)) (pk [])) = true := by quickRfl
theorem inv21 : Nat.beq (pk (v21 ++ [4] ++ invW v21)) (pk (List.replicate 20 4)) = true := by
  quickRfl

theorem order_g21 : orderOf (wd [4]) = 21 := by
  have h21 : (wd [4]) ^ 21 = 1 := by
    rw [← wd_replicate, wd_eq_of_pk pow21, wd_nil]
  have h3 : (wd [4]) ^ 3 ≠ 1 := by
    rw [← wd_replicate]; intro h; exact wd_ne_of_pk ne21_3 (by rw [h, wd_nil])
  have h7 : (wd [4]) ^ 7 ≠ 1 := by
    rw [← wd_replicate]; intro h; exact wd_ne_of_pk ne21_7 (by rw [h, wd_nil])
  refine orderOf_eq_of_pow_and_pow_div_prime (by norm_num) h21 fun p hp hd => ?_
  have : p = 3 ∨ p = 7 := by
    have h : p ∣ 3 * 7 := hd
    rcases (Nat.Prime.dvd_mul hp).1 h with h | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 h)
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h)
  rcases this with rfl | rfl
  · simpa using h7
  · simpa using h3

theorem v21_inv : wd v21 * wd [4] * (wd v21)⁻¹ = (wd [4])⁻¹ := by
  have hx : ∀ l ∈ v21, l ≠ 0 := by decide
  have := wd_eq_of_pk inv21
  rw [wd_append, wd_append, wd_invW _ hx, wd_replicate] at this
  rw [this]
  have h21 : (wd [4]) ^ 21 = 1 := by
    rw [← wd_replicate, wd_eq_of_pk pow21, wd_nil]
  rw [eq_inv_iff_mul_eq_one, ← pow_succ]
  exact h21

/-- every element of `⟨aStar 3⟩` is a commutator in `J` -/
theorem zpowers_g21_comm : ∀ x ∈ Subgroup.zpowers (wd [4]), x ∈ commutatorSet J :=
  zpowers_subset_commutatorSet (wd v21) (wd [4]) v21_inv (by rw [order_g21]; decide)

end CFSG.LeanEval.Ore.LyR3.Kit
