module
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.HeckeCharacterTwist
variable {q : ℕ}

@[expose] def twist (χ : DirichletCharacter ℂ q) (f : ℕ → ℂ) (n : ℕ) : ℂ := χ (n:ZMod q)*f n

lemma character_ne_zero (χ : DirichletCharacter ℂ q) {n : ℕ} (hn : n.Coprime q) :
    χ (n:ZMod q)≠0 := MulChar.apply_ne_zero_iff.mpr ((ZMod.isUnit_iff_coprime n q).mpr hn)

lemma character_zero (χ : DirichletCharacter ℂ q) {n : ℕ} (hn : ¬ n.Coprime q) :
    χ (n:ZMod q)=0 := by
  apply MulChar.map_nonunit
  simpa only [ZMod.isUnit_iff_coprime] using hn

lemma twist_bad (χ : DirichletCharacter ℂ q) (f : ℕ → ℂ) {n : ℕ} (hn : ¬ n.Coprime q) :
    twist χ f n=0 := by rw [twist,character_zero χ hn,zero_mul]

/-- The actual inverse-square nebentypus weight disappears after the character twist. -/
theorem recurrence (χ : DirichletCharacter ℂ q) (p : ℕ) (hp : p.Coprime q)
    (a : ℂ) (f : ℕ → ℂ) (n : ℕ)
    (hf : a*f n=f (p*n)+(χ⁻¹ (p:ZMod q))^2*(if p ∣ n then f (n/p) else 0)) :
    (χ (p:ZMod q)*a)*twist χ f n=twist χ f (p*n)+(if p ∣ n then twist χ f (n/p) else 0) := by
  have hp0 := character_ne_zero χ hp
  rw [MulChar.inv_apply_eq_inv'] at hf
  unfold twist
  rw [Nat.cast_mul,map_mul]
  by_cases hd : p ∣ n
  · have he : χ (n:ZMod q)=χ (p:ZMod q)*χ ((n/p:ℕ):ZMod q) := by
      conv_lhs => rw [← Nat.mul_div_cancel' hd]
      rw [Nat.cast_mul,map_mul]
    rw [ite_eq_left hd] at hf ⊢
    rw [he]
    field_simp [hp0] at hf
    linear_combination χ ((n/p:ℕ):ZMod q)*hf
  · rw [ite_eq_right hd,mul_zero,add_zero] at hf
    rw [ite_eq_right hd,add_zero]
    linear_combination χ (p:ZMod q)*χ (n:ZMod q)*hf

end DirichletWeylBound.HeckeCharacterTwist
