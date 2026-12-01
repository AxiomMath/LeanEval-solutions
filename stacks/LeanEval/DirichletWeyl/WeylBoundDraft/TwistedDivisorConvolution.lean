module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharacterDivisorConvolution

set_option maxSynthPendingDepth 3

@[expose] public section
namespace DirichletWeylBound.TwistedDivisorConvolution
open Complex CharacterDivisorConvolution

/-- Multiplication by a level-q character kills precisely the extra nonunit zeros of level raising. -/
theorem mul_changeLevel {a q : ℕ} (ha : a ∣ q) (X : DirichletCharacter ℂ q)
    (A : DirichletCharacter ℂ a) (n : ℕ) :
    X (n : ZMod q) * A (n : ZMod a) = (X * A.changeLevel ha) (n : ZMod q) := by
  rw [MulChar.mul_apply]
  by_cases hn : IsUnit (n : ZMod q)
  · obtain ⟨u,hu⟩ := hn
    rw [←hu,DirichletCharacter.changeLevel_eq_cast_of_dvd]
    rw [hu,ZMod.cast_natCast ha]
  · rw [X.map_nonunit hn,zero_mul,zero_mul]

/-- A genuine character twist distributes over the divisor convolution, including nonunit modes. -/
theorem positive {a b q : ℕ} (ha : a ∣ q) (hb : b ∣ q)
    (X : DirichletCharacter ℂ q) (A : DirichletCharacter ℂ a)
    (B : DirichletCharacter ℂ b) (s : ℂ) (n : ℕ) :
    X (n : ZMod q) * CharacterDivisorConvolution.positive A B s n =
      CharacterDivisorConvolution.positive (X*A.changeLevel ha) (X*B.changeLevel hb) s n := by
  rw [positive_eq_sum,positive_eq_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hdvd := (Nat.mem_divisors.mp hd).1
  have hn : X (n : ZMod q) = X (n/d : ZMod q) * X (d : ZMod q) := by
    rw [←map_mul,←Nat.cast_mul,Nat.div_mul_cancel hdvd]
  rw [hn,←mul_changeLevel ha X A,←mul_changeLevel hb X B]
  ring

end DirichletWeylBound.TwistedDivisorConvolution
