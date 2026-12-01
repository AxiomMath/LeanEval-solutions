module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FourInducingLift
public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinHecke
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryFourCRTTwisted

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.FourHeckeCoefficient
open Complex CharacterCRT BoundaryCharacterCRTProduct
variable {m : ℕ}

/-- Inversion of the true four-odd CRT twist leaves its four-factor unchanged. -/
theorem inverse (h : (4:ℕ).Coprime m) (κ : DirichletCharacter ℂ 4)
    (θ : DirichletCharacter ℂ m) :
    (character (ZMod.chineseRemainder h) κ θ)⁻¹=
      character (ZMod.chineseRemainder h) κ θ⁻¹ := by
  rw [FourInducingLift.product_eq,FourInducingLift.product_eq]
  simp only [mul_inv_rev,←map_inv,FourCharacterData.inverse,FourInducingLift.lift]
  ac_rfl

/-- The actual q-level Hecke coefficient is the odd coefficient multiplied by the
quadratic four-character at n. This includes all nonunit and even modes. -/
theorem value (h : (4:ℕ).Coprime m) (κ : DirichletCharacter ℂ 4)
    (θ : DirichletCharacter ℂ m) (t : ℝ) (n : ℕ) :
    EisensteinHecke.coefficient (4*m) (character (ZMod.chineseRemainder h) κ θ) t n =
      κ (n:ZMod 4)*EisensteinHecke.coefficient m θ t n := by
  rw [EisensteinHecke.coefficient_def,inverse,EisensteinHecke.coefficient_def,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  simp only [character_apply,map_natCast,Prod.fst_natCast,Prod.snd_natCast]
  have hn := (Nat.mem_divisorsAntidiagonal.mp hp).1
  have H : κ (p.1:ZMod 4)*κ (p.2:ZMod 4)=κ (n:ZMod 4) := by
    rw [←map_mul,←Nat.cast_mul,hn]
  calc
    _=(κ (p.1:ZMod 4)*κ (p.2:ZMod 4))*
      (θ (p.1:ZMod m)*θ⁻¹ (p.2:ZMod m)*(p.1:ℂ)^(-I*(t:ℂ))*(p.2:ℂ)^(I*(t:ℂ))) := by ring
    _=_ := by rw [H]

/-- Every even mode vanishes in the actual lifted Hecke coefficient. -/
theorem even (h : (4:ℕ).Coprime m) (κ : DirichletCharacter ℂ 4)
    (θ : DirichletCharacter ℂ m) (t : ℝ) (n : ℕ) (hn : 2∣n) :
    EisensteinHecke.coefficient (4*m) (character (ZMod.chineseRemainder h) κ θ) t n=0 := by
  rw [value,κ.map_nonunit,zero_mul]
  intro hu
  have hO := (BoundaryTwoAdic.unit_iff (n:ℤ)).mp (by exact_mod_cast hu)
  exact hO (by exact_mod_cast hn)

/-- In particular the coefficient of the original lifted inducing twist has this exact value. -/
theorem twist (h : (4:ℕ).Coprime m) (χ : DirichletCharacter ℂ (4*m))
    (μ : DirichletCharacter ℂ m) (t : ℝ) (n : ℕ) :
    EisensteinHecke.coefficient (4*m) (χ*(FourInducingLift.lift μ)⁻¹) t n=
      (leftFactor (ZMod.chineseRemainder h) χ) (n:ZMod 4)*
        EisensteinHecke.coefficient m (rightFactor (ZMod.chineseRemainder h) χ*μ⁻¹) t n := by
  rw [FourInducingLift.twist,value]

end DirichletWeylBound.FourHeckeCoefficient
