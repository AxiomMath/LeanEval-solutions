module

public import LeanEval.DirichletWeyl.WeylBoundDraft.InducingCubicPacketDensity
public import LeanEval.DirichletWeyl.WeylBoundDraft.MixedDivisorSigns
public import LeanEval.DirichletWeyl.WeylBoundDraft.PureAxisDivisorHecke
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspAFEAtomDensity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BoundaryChannelDensityNormalization
open Complex CubicAFEIndex AllCuspEvenAtomGram AllCuspArithmeticAtomGram
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q]

lemma conj_mode (t : ℝ) (n : ℕ) :
    conj (AllCuspArithmeticGram.mode t (n:ℤ))=(n:ℂ)^(-I*(t:ℂ)) := by
  simp only [AllCuspArithmeticGram.mode,Int.abs_natCast,Int.cast_natCast]
  have H := Complex.conj_cpow (n:ℂ) (-I*(t:ℂ)) (by simp [Real.pi_ne_zero.symm])
  simpa using H.symm

/-- Actual signed-divisor identities determine the original even-channel factor. -/
lemma factor_of_signed (χ ψ ρ : DirichletCharacter ℂ q) (K : ZMod q×ZMod q→ℂ)
    (Z : ℂ) (t : ℝ) (n : ℕ) (hn : 0<n)
    (hsgn : conj (χ (n:ZMod q))*BoundaryDivisorCoefficient.value q (fun c d=>K (c,d))
      (1/2-I*(t:ℂ)) (n:ℤ) (by exact_mod_cast hn.ne')=
      conj (χ (n:ZMod q))*BoundaryDivisorCoefficient.value q (fun c d=>K (c,d))
      (1/2-I*(t:ℂ)) (-(n:ℤ)) (neg_ne_zero.mpr (by exact_mod_cast hn.ne')))
    (hcrit : (n:ℂ)^(-I*(t:ℂ))*(χ⁻¹ (n:ZMod q)*
      BoundaryDivisorCoefficient.value q (fun c d=>K (c,d)) (1/2-I*(t:ℂ))
      (-(n:ℤ)) (neg_ne_zero.mpr (by exact_mod_cast hn.ne')))=
      Z*EisensteinHecke.coefficient q ρ t n) :
    factor χ ψ K t n hn=Z/ψ.LFunction (2*(1/2-I*(t:ℂ)))*
      EisensteinHecke.coefficient q ρ t n := by
  have hc : conj (χ (n:ZMod q))=χ⁻¹ (n:ZMod q) := MulChar.star_apply' χ _
  have hs : conj ((1/2:ℂ)+I*t)=1/2-I*(t:ℂ) := by simp [map_ofNat,sub_eq_add_neg]
  rw [hc] at hsgn
  simp only [factor,evenChannel,channel,BoundaryDivisorCoefficient.linearMap_apply,hs,
    conj_mode,hc]
  calc
    _ = ((n:ℂ)^(-I*(t:ℂ))*(χ⁻¹ (n:ZMod q)*
      BoundaryDivisorCoefficient.value q (fun c d=>K (c,d)) (1/2-I*(t:ℂ))
      (-(n:ℤ)) (neg_ne_zero.mpr (by exact_mod_cast hn.ne'))))/
        ψ.LFunction (2*(1/2-I*(t:ℂ))) := by
          linear_combination ((n:ℂ)^(-I*(t:ℂ))/(2*ψ.LFunction (2*(1/2-I*(t:ℂ))))) * hsgn
    _ = _ := by rw [hcrit];ring

/-- The entire original mixed scalar, including the negative critical sign and L denominator. -/
def mixedScalar {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b)
    (χ : DirichletCharacter ℂ (a*b)) (t : ℝ) : ℂ :=
  2*BoundaryMixedLSeries.normalization (MixedInducingPair.axisCharacter h χ)
    (MixedInducingPair.transverseCharacter h χ) (1/2-I*(t:ℂ))/
      (MixedInducingPair.psi h χ).LFunction (2*(1/2-I*(t:ℂ)))

lemma mixed_factor {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b) (hb : 1<b)
    (χ : DirichletCharacter ℂ (a*b)) (t : ℝ) (n : ℕ) (hn : 0<n) :
    factor χ (MixedInducingPair.psi h χ) (fun cd=>MixedDivisorHecke.row h χ cd.1 cd.2)
      t n hn=mixedScalar h χ t*
        EisensteinHecke.coefficient (a*b) (χ*(MixedInducingPair.mu h χ)⁻¹) t n := by
  apply factor_of_signed
  · simpa only [Int.cast_natCast] using MixedDivisorSigns.equal h hb χ
      (1/2-I*(t:ℂ)) (n:ℤ) (by exact_mod_cast hn.ne')
  · exact MixedDivisorHecke.critical_coefficient h hb χ t n hn.ne'

/-- Pure-axis scalar keeps the possibly imprimitive Gauss sum unchanged. -/
def axisScalar (χ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  2*BoundaryAxisUnramified.normalization (AxisTwistCharacters.character χ) (1/2-I*(t:ℂ))/
    (AxisTwistCharacters.character χ).LFunction (2*(1/2-I*(t:ℂ)))

lemma axis_factor (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) (hn : 0<n) :
    factor χ (AxisTwistCharacters.character χ)
      (fun cd=>BoundaryPartialFourierDecomposition.axis (AxisTwistCharacters.character χ) cd.1 cd.2)
      t n hn=axisScalar χ t*EisensteinHecke.coefficient q χ t n := by
  apply factor_of_signed
  · simpa only [Int.cast_natCast] using PureAxisDivisorHecke.signs χ
      (1/2-I*(t:ℂ)) (n:ℤ) (by exact_mod_cast hn.ne')
  · exact PureAxisDivisorHecke.critical χ t n hn.ne'

lemma term_of_factor (χ ψ ρ : DirichletCharacter ℂ q) (K : ZMod q×ZMod q→ℂ)
    (ν : ℝ) (C : ℂ) (P : ℕ→ℝ→ℝ→ℂ) (t : ℝ)
    (hfactor : ∀ n hn,factor χ ψ K t n hn=C*EisensteinHecke.coefficient q ρ t n)
    (p : EisensteinAFE.CubicIndex q) :
    AllCuspAFEAtomDensity.term χ ψ K ν (P 2 (secondArgument p))
      (P 1 (firstArgument p)) p t=if 0<t then
        ((Real.cosh (Real.pi*t):ℂ)/(2*Real.pi:ℂ)*((Nat.totient q:ℂ)/(ν:ℂ)))*
          InducingCubicPacketDensity.packetTerm ρ C P t p else 0 := by
  by_cases ht : 0<t
  · simp only [AllCuspAFEAtomDensity.term,hfactor,ht,ite_true,
      InducingCubicPacketDensity.packetTerm];ring
  · simp only [AllCuspAFEAtomDensity.term,ht,ite_false,mul_zero]

lemma summable_of_factor (χ ψ μ : DirichletCharacter ℂ q) (hμ : μ.Even)
    (K : ZMod q×ZMod q→ℂ) (mass : ℝ) (C H : ℂ) (P : ℕ→ℝ→ℝ→ℂ) (t : ℝ)
    (hfactor : ∀ n hn,factor χ ψ K t n hn=C*EisensteinHecke.coefficient q (χ*μ⁻¹) t n)
    (hP : ∀ p : EisensteinAFE.CubicIndex q,
      P 1 (firstArgument p) t*conj (P 2 (secondArgument p) t)=
      H*GL2AFEWeight.weight χ 1 t (firstArgument p)*
        GL2AFEWeight.weight χ 2 t (secondArgument p)/(Real.cosh (Real.pi*t):ℂ)) :
    Summable (fun p=>AllCuspAFEAtomDensity.term χ ψ K mass (P 2 (secondArgument p))
      (P 1 (firstArgument p)) p t) := by
  by_cases ht : 0<t
  · exact ((InducingCubicPacketDensity.summable_packetTerm χ μ hμ C H P t hP).mul_left
      ((Real.cosh (Real.pi*t):ℂ)/(2*Real.pi:ℂ)*((Nat.totient q:ℂ)/(mass:ℂ)))).congr
      (fun p=>by rw [term_of_factor χ ψ (χ*μ⁻¹) K mass C P t hfactor,ite_eq_left ht])
  · exact (summable_zero : Summable (fun _ : EisensteinAFE.CubicIndex q=>(0:ℂ))).congr
      (fun p=>by rw [term_of_factor χ ψ (χ*μ⁻¹) K mass C P t hfactor,ite_eq_right ht])

lemma sum_of_factor (χ ψ μ ν : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hpair : μ*ν=χ^2) (hlevel : μ.conductor*ν.conductor∣q) (hq : q≠1) (hμ : μ.Even)
    (K : ZMod q×ZMod q→ℂ) (mass : ℝ) (C H : ℂ) (P : ℕ→ℝ→ℝ→ℂ) (t : ℝ)
    (hfactor : ∀ n hn,factor χ ψ K t n hn=C*EisensteinHecke.coefficient q (χ*μ⁻¹) t n)
    (hP : ∀ p : EisensteinAFE.CubicIndex q,
      P 1 (firstArgument p) t*conj (P 2 (secondArgument p) t)=
      H*GL2AFEWeight.weight χ 1 t (firstArgument p)*
        GL2AFEWeight.weight χ 2 t (secondArgument p)/(Real.cosh (Real.pi*t):ℂ)) :
    (∑' p,AllCuspAFEAtomDensity.term χ ψ K mass (P 2 (secondArgument p))
      (P 1 (firstArgument p)) p t)=if 0<t then
        ((Nat.totient q:ℂ)/(mass:ℂ))/(2*Real.pi:ℂ)*((‖C‖^2:ℝ):ℂ)*H*
          ((‖(χ*μ⁻¹).LFunction (CompletedKernel.centralPoint t)‖^6:ℝ):ℂ) else 0 := by
  by_cases ht : 0<t
  · simp_rw [term_of_factor χ ψ (χ*μ⁻¹) K mass C P t hfactor,ite_eq_left ht]
    rw [tsum_mul_left,InducingCubicPacketDensity.packet_sum χ μ ν hχ hpair hlevel hq hμ C H P t hP]
    have hc : (Real.cosh (Real.pi*t):ℂ)≠0 := by exact_mod_cast (Real.cosh_pos (Real.pi*t)).ne'
    field_simp
  · simp only [term_of_factor χ ψ (χ*μ⁻¹) K mass C P t hfactor,ite_eq_right ht,tsum_zero]

end DirichletWeylBound.BoundaryChannelDensityNormalization
