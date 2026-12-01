module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FourGroupedChannelWeight

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FourTensorDensitySum
open Complex CubicAFEIndex CharacterCRT FourTensorChannelFactor
open scoped ComplexConjugate
variable {m : ℕ} [NeZero m]

/-- The exact sum of the three original frame weights, with the genuine odd mass. -/
theorem weights (h : (4:ℕ).Coprime m) (ψq : DirichletCharacter ℂ (4*m))
    (ψm : DirichletCharacter ℂ m) (S : ℂ) (t M : ℝ) :
    (∑ r : Fin 3,((Nat.totient (4*m):ℂ)/((FourBoundaryBasisCore.mass r*M:ℝ):ℂ))/
      (2*Real.pi:ℂ)*((‖scalar ψq ψm S t r‖^2:ℝ):ℂ))=
      (((Nat.totient (4*m):ℝ)/(4*M))/(2*Real.pi)*
        ‖S/ψq.LFunction (2*(1/2-I*(t:ℂ)))‖^2:ℝ) := by
  have H := FourGroupedChannelWeight.sum h ψq ψm S t
  have he (r : Fin 3) :
      ((Nat.totient (4*m):ℝ)/(FourBoundaryBasisCore.mass r*M))/(2*Real.pi)*
        ‖scalar ψq ψm S t r‖^2=
      ((Nat.totient (4*m):ℝ)/M)/(2*Real.pi)*
        (‖scalar ψq ψm S t r‖^2/FourBoundaryBasisCore.mass r) := by
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have hh : (∑ r : Fin 3,((Nat.totient (4*m):ℝ)/(FourBoundaryBasisCore.mass r*M))/
      (2*Real.pi)*‖scalar ψq ψm S t r‖^2)=
      ((Nat.totient (4*m):ℝ)/(4*M))/(2*Real.pi)*
        ‖S/ψq.LFunction (2*(1/2-I*(t:ℂ)))‖^2 := by
    simp only [he,←Finset.mul_sum]
    rw [H]
    ring
  have hc := congrArg (fun x : ℝ=>(x:ℂ)) hh
  simpa only [ofReal_sum,ofReal_mul,ofReal_div,ofReal_natCast,ofReal_ofNat] using hc

/-- Grouped evaluation of the three original four-tensor cubic series from genuine odd
signed arithmetic and an even inducing pair, without changing the original denominator. -/
theorem sum (h : (4:ℕ).Coprime m) (χ ψq : DirichletCharacter ℂ (4*m))
    (hχ : χ.IsPrimitive) (ψm μ ν : DirichletCharacter ℂ m)
    (hp : μ*ν=(rightFactor (ZMod.chineseRemainder h) χ)^2)
    (hl : μ.conductor*ν.conductor∣m) (hμ : μ.Even)
    (K : ZMod m×ZMod m→ℂ) (hK : BoundaryScalarProjection.HasCharacter ψm K)
    (S H : ℂ) (P : ℕ→ℝ→ℝ→ℂ) (t M : ℝ)
    (hC : ∀ (n : ℕ) (hn : 0<n),
      (n:ℂ)^(-I*(t:ℂ))*(conj ((rightFactor (ZMod.chineseRemainder h) χ) (n:ZMod m))*
        BoundaryDivisorCoefficient.value m (fun c d=>K (c,d)) (1/2-I*(t:ℂ))
          (-(n:ℤ)) (neg_ne_zero.mpr (by exact_mod_cast hn.ne')))=
        S*EisensteinHecke.coefficient m ((rightFactor (ZMod.chineseRemainder h) χ)*μ⁻¹) t n)
    (hS : ∀ (n : ℕ) (hn : 0<n),
      conj ((rightFactor (ZMod.chineseRemainder h) χ) (n:ZMod m))*
        BoundaryDivisorCoefficient.value m (fun c d=>K (c,d)) (1/2-I*(t:ℂ))
          (n:ℤ) (by exact_mod_cast hn.ne')=
      conj ((rightFactor (ZMod.chineseRemainder h) χ) (n:ZMod m))*
        BoundaryDivisorCoefficient.value m (fun c d=>K (c,d)) (1/2-I*(t:ℂ))
          (-(n:ℤ)) (neg_ne_zero.mpr (by exact_mod_cast hn.ne')))
    (hP : ∀ p : EisensteinAFE.CubicIndex (4*m),
      P 1 (firstArgument p) t*conj (P 2 (secondArgument p) t)=
        H*GL2AFEWeight.weight χ 1 t (firstArgument p)*
          GL2AFEWeight.weight χ 2 t (secondArgument p)/(Real.cosh (Real.pi*t):ℂ)) :
    (∑ r : Fin 3,∑' p,AllCuspAFEAtomDensity.term χ ψq
      (BoundaryAtomTensor.value h (FourBoundaryBasisCore.row r) K) (FourBoundaryBasisCore.mass r*M)
      (P 2 (secondArgument p)) (P 1 (firstArgument p)) p t)=if 0<t then
      ((((Nat.totient (4*m):ℝ)/(4*M))/(2*Real.pi)*
        ‖S/ψq.LFunction (2*(1/2-I*(t:ℂ)))‖^2:ℝ):ℂ)*H*
          ((‖(χ*(FourInducingLift.lift μ)⁻¹).LFunction (CompletedKernel.centralPoint t)‖^6:ℝ):ℂ)
      else 0 := by
  have hq : 4*m≠1 := by have := NeZero.pos m;omega
  have hf (r : Fin 3) (n : ℕ) (hn : 0<n) :
      AllCuspEvenAtomGram.factor χ ψq (BoundaryAtomTensor.value h (FourBoundaryBasisCore.row r) K)
        t n hn=scalar ψq ψm S t r*
          EisensteinHecke.coefficient (4*m) (χ*(FourInducingLift.lift μ)⁻¹) t n := by
    rw [FourInducingLift.twist h χ μ]
    exact FourTensorChannelFactor.factor h χ ψq ψm _ K hK t n hn S (hC n hn) (hS n hn) r
  have hs (r : Fin 3) := BoundaryChannelDensityNormalization.sum_of_factor χ ψq
    (FourInducingLift.lift μ) (FourInducingLift.lift ν) hχ (FourInducingLift.pair h χ μ ν hp)
    (FourInducingLift.level μ ν hl) hq (InducingPairCRT.changeLevel_even _ μ hμ)
    (BoundaryAtomTensor.value h (FourBoundaryBasisCore.row r) K) (FourBoundaryBasisCore.mass r*M)
    (scalar ψq ψm S t r) H P t (hf r) hP
  simp_rw [hs]
  by_cases ht : 0<t
  · simp only [ite_eq_left ht,←Finset.sum_mul]
    rw [weights h ψq ψm S t M]
  · simp only [ite_eq_right ht,Finset.sum_const_zero]

end DirichletWeylBound.FourTensorDensitySum
