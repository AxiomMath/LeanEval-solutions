module

public import LeanEval.Ore.Sporadic.J4Two.Sweep2

/-!
# J4-2: F₂-linearity of the sweep map `fmap` and surjectivity from the 11 basis solutions
-/

public section

namespace CFSG.LeanEval.Ore.J4Two

open CFSG.Sporadic.J4.QT

theorem rowsXor_succ' (r : Nat → Nat) (m c : Nat) :
    rowsXor r (m + 1) c = if c.testBit m then rowsXor r m c ^^^ r m else rowsXor r m c := by
  unfold rowsXor
  rw [List.range_succ, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]

theorem rowsXor_xor (r : Nat → Nat) (m c d : Nat) :
    rowsXor r m (c ^^^ d) = rowsXor r m c ^^^ rowsXor r m d := by
  induction m with
  | zero => simp [rowsXor]
  | succ m ih =>
    rw [rowsXor_succ', rowsXor_succ', rowsXor_succ', ih, Nat.testBit_xor]
    cases hc : c.testBit m <;> cases hd : d.testBit m <;> simp [Nat.xor_assoc, Nat.xor_comm,
      Nat.xor_left_comm]

theorem rowsXor_zero (r : Nat → Nat) (m : Nat) : rowsXor r m 0 = 0 := by
  induction m with
  | zero => simp [rowsXor]
  | succ m ih => rw [rowsXor_succ', ih]; simp

theorem foldr_act_xor (w : List ℤ) (c d : Nat) :
    w.foldr act (c ^^^ d) = w.foldr act c ^^^ w.foldr act d := by
  induction w with
  | nil => simp
  | cons ℓ w ih => simp only [List.foldr_cons, ih]; exact rowsXor_xor _ _ _ _

theorem foldr_act_zero (w : List ℤ) : w.foldr act 0 = 0 := by
  induction w with
  | nil => simp
  | cons ℓ w ih => simp only [List.foldr_cons, ih]; exact rowsXor_zero _ _

theorem fmap_xor (a b : List ℤ) (c1 c2 d1 d2 : Nat) :
    fmap a b (c1 ^^^ d1) (c2 ^^^ d2) = fmap a b c1 c2 ^^^ fmap a b d1 d2 := by
  unfold fmap
  simp only [foldr_act_xor]
  ac_rfl

theorem fmap_zero (a b : List ℤ) : fmap a b 0 0 = 0 := by
  unfold fmap
  simp [foldr_act_zero]

theorem xor_two_pow_of_lt {t n : Nat} (h : t < 2 ^ n) : t ^^^ 2 ^ n = 2 ^ n + t := by
  have h1 := Nat.two_pow_add_eq_or_of_lt h 1
  rw [mul_one] at h1
  rw [h1]
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_xor, Nat.testBit_or]
  by_cases hi : i = n
  · subst hi
    rw [Nat.testBit_lt_two_pow h]; simp [Nat.testBit_two_pow]
  · have : (2 ^ n).testBit i = false := by rw [Nat.testBit_two_pow]; simp [Ne.symm hi]
    rw [this]; simp

theorem fmap_surj (a b : List ℤ) (h : ∀ j < 11, ∃ c1 c2, fmap a b c1 c2 = 2 ^ j) :
    ∀ n ≤ 11, ∀ t < 2 ^ n, ∃ c1 c2, fmap a b c1 c2 = t := by
  intro n
  induction n with
  | zero => intro _ t ht; refine ⟨0, 0, ?_⟩; rw [fmap_zero]; simp at ht; omega
  | succ n ih =>
    intro hn t ht
    by_cases hlt : t < 2 ^ n
    · exact ih (by omega) t hlt
    · obtain ⟨u, v, huv⟩ := h n (by omega)
      obtain ⟨c1, c2, hc⟩ := ih (by omega) (t - 2 ^ n) (by rw [pow_succ] at ht; omega)
      refine ⟨c1 ^^^ u, c2 ^^^ v, ?_⟩
      rw [fmap_xor, hc, huv]
      have h1 : t - 2 ^ n < 2 ^ n := by rw [pow_succ] at ht; omega
      rw [xor_two_pow_of_lt h1]
      omega

end CFSG.LeanEval.Ore.J4Two
