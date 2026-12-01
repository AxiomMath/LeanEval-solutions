module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SignedCharacterDivisorConvolution
public import Mathlib.NumberTheory.LSeries.Linearity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SignedCharacterDivisorSeries
open Complex CharacterDivisorConvolution SignedCharacterDivisorConvolution

/-- Genuine signed-divisor coefficients on positive modes, with the zero Dirichlet coefficient set to zero. -/
def sequence {a b : ℕ} (A : DirichletCharacter ℂ a) (B : DirichletCharacter ℂ b)
    (s : ℂ) (n : ℕ) : ℂ :=
  if hn : n=0 then 0 else value A B s (n : ℤ) (by exact_mod_cast hn)

/-- Exact pointwise parity factor for the actual signed-divisor sequence. -/
theorem sequence_eq {a b : ℕ} (A : DirichletCharacter ℂ a) (B : DirichletCharacter ℂ b)
    (s : ℂ) : sequence A B s = (1+A (-1)*B (-1)) • positive A B s := by
  funext n
  simp only [sequence, Pi.smul_apply, smul_eq_mul]
  by_cases hn : n=0
  · simp only [hn, dite_true, positive_zero, mul_zero]
  · rw [dite_eq_right hn, value_nat A B s n hn]

/-- The genuine signed-divisor Dirichlet series converges absolutely to the parity-scaled L-product. -/
theorem hasSum {a b : ℕ} [NeZero a] [NeZero b] (A : DirichletCharacter ℂ a)
    (B : DirichletCharacter ℂ b) (s z : ℂ) (hz : 1 < z.re)
    (hsz : 1 < (z+2*s-1).re) :
    LSeriesHasSum (sequence A B s) z
      ((1+A (-1)*B (-1)) * (A.LFunction z * B.LFunction (z+2*s-1))) := by
  rw [sequence_eq]
  exact LSeriesHasSum.smul (1+A (-1)*B (-1)) (CharacterDivisorConvolution.hasSum A B s z hz hsz)

/-- Actual factorization, with the zero parity factor permitted rather than divided out. -/
theorem lseries {a b : ℕ} [NeZero a] [NeZero b] (A : DirichletCharacter ℂ a)
    (B : DirichletCharacter ℂ b) (s z : ℂ) (hz : 1 < z.re)
    (hsz : 1 < (z+2*s-1).re) :
    LSeries (sequence A B s) z =
      (1+A (-1)*B (-1)) * (A.LFunction z * B.LFunction (z+2*s-1)) :=
  (hasSum A B s z hz hsz).LSeries_eq
end DirichletWeylBound.SignedCharacterDivisorSeries
