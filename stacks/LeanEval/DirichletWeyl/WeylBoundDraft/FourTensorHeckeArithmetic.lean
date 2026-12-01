module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FourHeckeCoefficient

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.FourTensorHeckeArithmetic
open Complex CharacterCRT BoundaryCharacterCRTProduct BoundaryFourTensorRows
open scoped ComplexConjugate
variable {m : ℕ} [NeZero m]

omit [NeZero m] in
/-- The original q-level character multiplier retains the real quadratic four-factor. -/
theorem multiplier (h : (4:ℕ).Coprime m) (χ : DirichletCharacter ℂ (4*m)) (n : ℤ) :
    conj (χ (n:ZMod (4*m)))=
      (leftFactor (ZMod.chineseRemainder h) χ) (n:ZMod 4)*
        conj ((rightFactor (ZMod.chineseRemainder h) χ) (n:ZMod m)) := by
  rw [CharacterCRT.factorization (ZMod.chineseRemainder h) χ]
  simp only [map_intCast,Prod.fst_intCast,Prod.snd_intCast,map_mul,FourCharacterData.conjugate]

/-- One actual odd Hecke identity lifts simultaneously to the zero, unit and middle tensors.
The middle factor is evaluated at the conjugate critical parameter and is not inverted. -/
theorem critical (h : (4:ℕ).Coprime m) (χ : DirichletCharacter ℂ (4*m))
    (ψ θ : DirichletCharacter ℂ m) (K : ZMod m×ZMod m→ℂ)
    (hK : BoundaryScalarProjection.HasCharacter ψ K) (t : ℝ) (n : ℕ) (hn : n≠0)
    (S : ℂ)
    (hC : (n:ℂ)^(-I*(t:ℂ))*(conj ((rightFactor (ZMod.chineseRemainder h) χ) (n:ZMod m))*
      BoundaryDivisorCoefficient.value m (fun c d=>K (c,d)) (1/2-I*(t:ℂ))
        (-(n:ℤ)) (neg_ne_zero.mpr (by exact_mod_cast hn)))=
      S*EisensteinHecke.coefficient m θ t n) :
    let s : ℂ := 1/2-I*(t:ℂ)
    let F := fun R : ZMod 4→ZMod 4→ℂ => (n:ℂ)^(-I*(t:ℂ))*
      (conj (χ (n:ZMod (4*m)))*BoundaryDivisorCoefficient.value (4*m)
        (fun c d=>BoundaryAtomTensor.value h (fun cd=>R cd.1 cd.2) K (c,d)) s
          (-(n:ℤ)) (neg_ne_zero.mpr (by exact_mod_cast hn)))
    let E := EisensteinHecke.coefficient (4*m)
      (character (ZMod.chineseRemainder h) (leftFactor (ZMod.chineseRemainder h) χ) θ) t n
    F zeroRow=0 ∧ F unitRow=S*E ∧ F middleRow=(-(2:ℂ)^(-2*s))*ψ (2:ZMod m)*S*E := by
  dsimp only
  have hf := BoundaryFourCRTTwisted.reflected h χ ψ K hK (1/2-I*(t:ℂ)) (n:ℤ) (by exact_mod_cast hn)
  simp only [Int.cast_natCast] at hf
  have H : (n:ℂ)^(-I*(t:ℂ))*(conj (χ (n:ZMod (4*m)))*
      BoundaryDivisorCoefficient.value m (fun c d=>K (c,d)) (1/2-I*(t:ℂ))
        (-(n:ℤ)) (neg_ne_zero.mpr (by exact_mod_cast hn)))=
      S*EisensteinHecke.coefficient (4*m)
        (character (ZMod.chineseRemainder h) (leftFactor (ZMod.chineseRemainder h) χ) θ) t n := by
    have hm := multiplier h χ (n:ℤ)
    simp only [Int.cast_natCast] at hm
    rw [hm,FourHeckeCoefficient.value]
    calc
      _=(leftFactor (ZMod.chineseRemainder h) χ) (n:ZMod 4)*
        ((n:ℂ)^(-I*(t:ℂ))*(conj ((rightFactor (ZMod.chineseRemainder h) χ) (n:ZMod m))*
          BoundaryDivisorCoefficient.value m (fun c d=>K (c,d)) (1/2-I*(t:ℂ))
            (-(n:ℤ)) (neg_ne_zero.mpr (by exact_mod_cast hn)))) := by ring
      _=_ := by rw [hC];ring
  refine ⟨?_,?_,?_⟩
  · rw [hf.1,mul_zero]
  · rw [hf.2.1,H]
  · rw [hf.2.2]
    calc
      _=(-(2:ℂ)^(-2*(1/2-I*(t:ℂ))))*ψ (2:ZMod m)*
        ((n:ℂ)^(-I*(t:ℂ))*(conj (χ (n:ZMod (4*m)))*
          BoundaryDivisorCoefficient.value m (fun c d=>K (c,d)) (1/2-I*(t:ℂ))
            (-(n:ℤ)) (neg_ne_zero.mpr (by exact_mod_cast hn)))) := by ring
      _=_ := by rw [H];ring

end DirichletWeylBound.FourTensorHeckeArithmetic
