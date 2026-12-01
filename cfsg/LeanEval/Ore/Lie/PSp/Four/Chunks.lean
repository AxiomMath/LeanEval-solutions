module

public import LeanEval.Ore.Sporadic.MatCert

/-!
# Splitting a `ChunksValid` certificate list into groups
-/

public section

namespace CFSG.LeanEval.Ore.Sporadic

/-- The bound after the last chunk of a list. -/
@[expose] def lastLo : List (ℕ × ℕ × ℕ) → ℕ → ℕ
  | [], lo => lo
  | (_, _, lo') :: cs, _ => lastLo cs lo'

theorem chunksValid_append {f : ℕ → ℕ → ℕ → ℕ} :
    ∀ {l1 l2 : List (ℕ × ℕ × ℕ)} {lo : ℕ}, ChunksValid f l1 lo →
      ChunksValid f l2 (lastLo l1 lo) → ChunksValid f (l1 ++ l2) lo
  | [], _, _, _, h2 => h2
  | (_, _, _) :: _, _, _, ⟨h1, h1', h1''⟩, h2 => ⟨h1, h1', chunksValid_append h1'' h2⟩

theorem horner_lt {a x B n : ℕ} (ha : a < B) (hx : x < B ^ n) : a + B * x < B ^ (n + 1) := by
  rw [pow_succ']
  have : B * x + B ≤ B * B ^ n := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hx
  omega

/-- `((512^16)^16)^s = B^n` without evaluating either side. -/
theorem table_pow_eq {B b s n : ℕ} (hB : B = 2 ^ b) (h : 9 * 16 * 16 * s = b * n) :
    ((512 ^ 16) ^ 16) ^ s = B ^ n := by
  subst hB
  rw [show (512 : ℕ) = 2 ^ 9 by norm_num, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← h, Nat.mul_assoc, Nat.mul_assoc]

end CFSG.LeanEval.Ore.Sporadic
