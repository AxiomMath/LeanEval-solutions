module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimeSquareInverseSquarePrimitive
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryCRTSlice
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryCRTRight
public import LeanEval.DirichletWeyl.WeylBoundDraft.Arithmetic
public import Mathlib.Data.Nat.Factorization.Induction

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.OddSquareConductor
open CharacterCRT

lemma conductor_mul {q : ℕ} [NeZero q] (χ ψ : DirichletCharacter ℂ q)
    (h : χ.conductor.Coprime ψ.conductor) :
    (χ*ψ).conductor=χ.conductor*ψ.conductor := by
  apply Nat.dvd_antisymm
  · exact (DirichletCharacter.conductor_mul_dvd_lcm_conductor χ ψ).trans (Nat.lcm_dvd_mul _ _)
  · apply h.mul_dvd_of_dvd_of_dvd
    · apply h.dvd_of_dvd_mul_right
      have H := (DirichletCharacter.conductor_mul_dvd_lcm_conductor (χ*ψ) ψ⁻¹).trans
        (Nat.lcm_dvd_mul _ _)
      simpa only [mul_assoc,mul_inv_cancel,mul_one,DirichletCharacter.conductor_inv] using H
    · apply h.symm.dvd_of_dvd_mul_right
      have H := (DirichletCharacter.conductor_mul_dvd_lcm_conductor (χ*ψ) χ⁻¹).trans
        (Nat.lcm_dvd_mul _ _)
      have he : (χ*ψ)*χ⁻¹=ψ := by
        rw [mul_right_comm,mul_inv_cancel,one_mul]
      simpa only [he,DirichletCharacter.conductor_inv] using H

lemma conductor_crt {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b)
    (χ : DirichletCharacter ℂ (a*b)) :
    χ.conductor=(leftFactor (ZMod.chineseRemainder h) χ).conductor*
      (rightFactor (ZMod.chineseRemainder h) χ).conductor := by
  have H := conductor_mul
    ((leftFactor (ZMod.chineseRemainder h) χ).changeLevel (a.dvd_mul_right b))
    ((rightFactor (ZMod.chineseRemainder h) χ).changeLevel (b.dvd_mul_left a))
  rw [←eq_changeLevel_mul h χ] at H
  simp only [DirichletCharacter.conductor_changeLevel] at H
  exact H (h.of_dvd_left (DirichletCharacter.conductor_dvd_level _)
    |>.of_dvd_right (DirichletCharacter.conductor_dvd_level _))

lemma inverse_square_crt {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b)
    (χ : DirichletCharacter ℂ (a*b)) :
    ((χ⁻¹)^2).conductor=(((leftFactor (ZMod.chineseRemainder h) χ)⁻¹)^2).conductor*
      (((rightFactor (ZMod.chineseRemainder h) χ)⁻¹)^2).conductor := by
  rw [conductor_crt h,BoundaryCRTSlice.inverse_square,BoundaryCRTRight.inverse_square]

lemma coprime_product_quotient {a b c d : ℕ} (ha : c∣a) (hb : d∣b)
    (hab : a.Coprime b) (hc : c.Coprime (a/c)) (hd : d.Coprime (b/d)) :
    (c*d).Coprime (a*b/(c*d)) := by
  have he : a*b/(c*d)=(a/c)*(b/d) := by
    rw [Nat.div_mul_div_comm ha hb]
  rw [he]
  exact (hc.mul_right (hab.of_dvd_left ha |>.of_dvd_right (Nat.div_dvd_of_dvd hb))).mul_left
    ((hab.symm.of_dvd_left hb |>.of_dvd_right (Nat.div_dvd_of_dvd ha)).mul_right hd)

/-- At an odd cube-free primitive level, inverse-squaring drops only whole prime factors. -/
theorem inverse_square_unitary : ∀ q : ℕ,q.IsCubeFree' → Odd q → ∀ [NeZero q]
    (χ : DirichletCharacter ℂ q),χ.IsPrimitive →
      ((χ⁻¹)^2).conductor.Coprime (q/((χ⁻¹)^2).conductor) := by
  apply Nat.recOnPosPrimePosCoprime
  · intro p k hp hk hq hodd
    have : Fact p.Prime := ⟨hp⟩
    have hk3 : k<3 := by
      apply Nat.lt_of_not_ge
      intro H
      exact hq.prime_cube_not_dvd hp (pow_dvd_pow p H)
    have hk12 : k=1 ∨ k=2 := by omega
    rcases hk12 with rfl | rfl
    · rw [pow_one]
      intro _ χ _
      rcases (Nat.dvd_prime hp).mp ((χ⁻¹)^2).conductor_dvd_level with h | h
      · rw [h];simp
      · rw [h,Nat.div_self hp.pos];exact Nat.coprime_one_right p
    · intro _ χ hχ
      have hp2 : p≠2 := by
        intro he
        subst p
        obtain ⟨r,hr⟩ := hodd
        omega
      rw [show ((χ⁻¹)^2).conductor=p^2 from PrimeSquareInverseSquarePrimitive.isPrimitive hp2 χ hχ,
        Nat.div_self (pow_pos hp.pos _)]
      exact Nat.coprime_one_right _
  · intro hq
    exact (hq.ne_zero rfl).elim
  · intro _ _ _ χ _
    have hχ : χ=1 := Subsingleton.elim _ _
    simp only [hχ,inv_one,one_pow,DirichletCharacter.conductor_one,Nat.div_one]
    exact Nat.coprime_one_left _
  · intro a b ha hb hab hinda hindb hq hodd _ χ hχ
    have : NeZero a := ⟨by omega⟩
    have : NeZero b := ⟨by omega⟩
    obtain ⟨hχa,hχb⟩ := factors_isPrimitive hab χ hχ
    rw [inverse_square_crt hab]
    apply coprime_product_quotient (DirichletCharacter.conductor_dvd_level _)
      (DirichletCharacter.conductor_dvd_level _) hab
    · exact hinda (hq.of_dvd (a.dvd_mul_right b)) ((Nat.odd_mul.mp hodd).1) _ hχa
    · exact hindb (hq.of_dvd (b.dvd_mul_left a)) ((Nat.odd_mul.mp hodd).2) _ hχb

lemma square_unitary {q : ℕ} [NeZero q] (hq : q.IsCubeFree') (hodd : Odd q)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
    (χ^2).conductor.Coprime (q/(χ^2).conductor) := by
  simpa only [inv_pow,DirichletCharacter.conductor_inv] using inverse_square_unitary q hq hodd χ hχ

end DirichletWeylBound.OddSquareConductor
