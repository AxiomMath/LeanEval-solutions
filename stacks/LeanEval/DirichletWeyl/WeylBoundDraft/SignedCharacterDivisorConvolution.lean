module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharacterDivisorConvolution
public import LeanEval.DirichletWeyl.WeylBoundDraft.SignedDivisorPair

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SignedCharacterDivisorConvolution
open Complex BinaryThetaDivisorCoefficients CharacterDivisorConvolution

/-- Literal two-character convolution over all signed integer divisors. -/
def value {a b : ℕ} (A : DirichletCharacter ℂ a) (B : DirichletCharacter ℂ b)
    (s : ℂ) (n : ℤ) (hn : n ≠ 0) : ℂ :=
  ∑ d ∈ divisors n hn, (↑|d| : ℂ)^(1-2*s) * A (n/d : ZMod a) * B (d : ZMod b)

/-- Negation of any character argument is multiplication by its actual parity value. -/
theorem character_neg {q : ℕ} (A : DirichletCharacter ℂ q) (x : ZMod q) :
    A (-x) = A (-1) * A x := by
  rw [← neg_one_mul x, map_mul]

/-- The two signed divisor summands have the exact parity factor, including nonunit values. -/
theorem pair_term {a b : ℕ} (A : DirichletCharacter ℂ a) (B : DirichletCharacter ℂ b)
    (s : ℂ) (n d : ℤ) :
    (↑|d| : ℂ)^(1-2*s) * A (n/d : ZMod a) * B (d : ZMod b) +
    (↑|-d| : ℂ)^(1-2*s) * A (n/(-d) : ZMod a) * B (-d : ZMod b) =
    (1+A (-1)*B (-1)) * ((↑|d| : ℂ)^(1-2*s) * A (n/d : ZMod a) * B (d : ZMod b)) := by
  rw [abs_neg, Int.ediv_neg]
  simp only [Int.cast_neg]
  rw [character_neg A, character_neg B]
  ring

/-- Positive modes pair all signed divisors, with no evenness assumption on either character. -/
theorem value_nat {a b : ℕ} (A : DirichletCharacter ℂ a) (B : DirichletCharacter ℂ b)
    (s : ℂ) (n : ℕ) (hn : n ≠ 0) :
    value A B s (n : ℤ) (by exact_mod_cast hn) =
      (1+A (-1)*B (-1)) * positive A B s n := by
  rw [value, SignedDivisorPair.sum, Int.natAbs_natCast, positive_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  simp only [Int.cast_neg]
  rw [pair_term]
  simp only [← Int.natCast_ediv, Int.cast_natCast, Int.abs_natCast]

/-- Negative-mode transport keeps the quotient character's actual sign. -/
theorem value_neg {a b : ℕ} (A : DirichletCharacter ℂ a) (B : DirichletCharacter ℂ b)
    (s : ℂ) (n : ℤ) (hn : n ≠ 0) :
    value A B s (-n) (neg_ne_zero.mpr hn) = A (-1) * value A B s n hn := by
  have he : divisors (-n) (neg_ne_zero.mpr hn) = divisors n hn := by
    ext d
    simp only [mem_divisors, dvd_neg]
  rw [value, value, he, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Int.neg_ediv_of_dvd ((mem_divisors _ _ _).mp hd)]
  simp only [Int.cast_neg]
  rw [character_neg A]
  ring

/-- The explicit negative-natural formula, also retaining both divisor signs. -/
theorem value_neg_nat {a b : ℕ} (A : DirichletCharacter ℂ a) (B : DirichletCharacter ℂ b)
    (s : ℂ) (n : ℕ) (hn : n ≠ 0) :
    value A B s (-(n : ℤ)) (by exact neg_ne_zero.mpr (by exact_mod_cast hn)) =
      A (-1) * (1+A (-1)*B (-1)) * positive A B s n := by
  rw [value_neg A B s (n : ℤ) (by exact_mod_cast hn), value_nat A B s n hn, mul_assoc]
end DirichletWeylBound.SignedCharacterDivisorConvolution
