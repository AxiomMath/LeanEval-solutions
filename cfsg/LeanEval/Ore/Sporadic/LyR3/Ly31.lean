module

public import LeanEval.Ore.Sporadic.LyR3.Kit
import CFSG.Certificates.Kernel.Common.Harness

/-!
# Ly: the element `t31 = aStar 2` of order 31 and its normaliser witness (`x31 t31 x31⁻¹ = t31^26`)
-/

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.LyR3.Kit

open CFSG.Sporadic.Ly CFSG.Sporadic.LySchreier

/-- normaliser element of `⟨aStar 2⟩` in `K = G2(5)` (23 letters over the `K`-alphabet) -/
@[expose] def x31 : List Int :=
  [-7, 5, -6, 5, 7, 6, 5, -7, -4, 5, 4, 3, 4, -6, 7, -6, -7, -6, -7, 3, 7, 6, -4]

theorem pow31 : Nat.beq (pk (List.replicate 31 3)) (pk []) = true := by quickRfl
theorem ne31 : Bool.not (Nat.beq (pk [3]) (pk [])) = true := by quickRfl
theorem conj31 : Nat.beq (pk (x31 ++ [3] ++ invW x31)) (pk (List.replicate 26 3)) = true := by
  quickRfl

theorem order_t31' : orderOf (wd [3]) = 31 := orderOf_wd_of_prime (by norm_num) pow31 ne31

theorem x31_conj : wd x31 * wd [3] * (wd x31)⁻¹ = (wd [3]) ^ 26 := by
  have hx : ∀ l ∈ x31, l ≠ 0 := by decide
  have := wd_eq_of_pk conj31
  rw [wd_append, wd_append, wd_invW _ hx, wd_replicate] at this
  exact this

end CFSG.LeanEval.Ore.LyR3.Kit
