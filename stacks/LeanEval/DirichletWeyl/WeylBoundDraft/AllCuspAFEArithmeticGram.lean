module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspResidueGram
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspInfiniteAFEResidual

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspAFEArithmeticGram
open Classical Complex AllCuspLogPackets
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma inverse_sqrt_square :
    conj ((Real.sqrt (2*Real.pi):ℂ)⁻¹)*(Real.sqrt (2*Real.pi):ℂ)⁻¹=(2*Real.pi:ℂ)⁻¹ := by
  simp only [map_inv₀,conj_ofReal,←pow_two,inv_pow,←Complex.ofReal_pow]
  rw [Real.sq_sqrt (mul_nonneg (by norm_num) Real.pi_pos.le)]
  push_cast
  rfl

/-- Gram of the literal physical factors: the arithmetic indices are reversed. -/
lemma factor_gram (t : ℝ) (n m : ℤ) (hn : n≠0) (hm : m≠0) :
    (∑ j : SingularCusp χ,
      conj (AllCuspCompactBesselData.factor χ j n hn t)*
        AllCuspCompactBesselData.factor χ j m hm t)=
      (2*Real.pi:ℂ)⁻¹*AllCuspArithmeticGram.value χ ((1/2:ℂ)+I*t) m n hm hn := by
  simp only [AllCuspCompactBesselData.factor,map_mul,conj_conj,
    AllCuspArithmeticGram.value,Finset.mul_sum,EisensteinCriticalDomain.criticalPoint]
  apply Finset.sum_congr rfl
  intro j _
  calc
    _=(conj ((Real.sqrt (2*Real.pi):ℂ)⁻¹)*(Real.sqrt (2*Real.pi):ℂ)⁻¹)*
      (conj (AllCuspColumnBesselCoefficient.amplitude χ j ((1/2:ℂ)+I*t) m hm)*
        AllCuspColumnBesselCoefficient.amplitude χ j ((1/2:ℂ)+I*t) n hn) := by ring
    _=_ := by rw [inverse_sqrt_square]

/-- Sum of all four reflected arithmetic Grams, without a parity or character collapse. -/
def reflected (t : ℝ) (n m : ℕ) (hn : 0<n) (hm : 0<m) : ℂ :=
  AllCuspArithmeticGram.value χ ((1/2:ℂ)+I*t) (m:ℤ) (n:ℤ)
    (by exact_mod_cast hm.ne') (by exact_mod_cast hn.ne')+
  AllCuspArithmeticGram.value χ ((1/2:ℂ)+I*t) (-(m:ℤ)) (n:ℤ)
    (neg_ne_zero.mpr (by exact_mod_cast hm.ne')) (by exact_mod_cast hn.ne')+
  AllCuspArithmeticGram.value χ ((1/2:ℂ)+I*t) (m:ℤ) (-(n:ℤ))
    (by exact_mod_cast hm.ne') (neg_ne_zero.mpr (by exact_mod_cast hn.ne'))+
  AllCuspArithmeticGram.value χ ((1/2:ℂ)+I*t) (-(m:ℤ)) (-(n:ℤ))
    (neg_ne_zero.mpr (by exact_mod_cast hm.ne')) (neg_ne_zero.mpr (by exact_mod_cast hn.ne'))

lemma even_factor_gram (t : ℝ) (n m : ℕ) (hn : 0<n) (hm : 0<m) :
    (∑ j : SingularCusp χ,
      conj (AllCuspCompactBesselData.evenFactor χ j n hn t)*
        AllCuspCompactBesselData.evenFactor χ j m hm t)=
      (1/4:ℂ)*(2*Real.pi:ℂ)⁻¹*reflected χ t n m hn hm := by
  simp only [AllCuspCompactBesselData.evenFactor,map_mul,map_add,map_div₀,map_one,map_ofNat]
  calc
    _=(1/4:ℂ)*(
      (∑ j : SingularCusp χ,conj (AllCuspCompactBesselData.factor χ j (n:ℤ) (by exact_mod_cast hn.ne') t)*
        AllCuspCompactBesselData.factor χ j (m:ℤ) (by exact_mod_cast hm.ne') t)+
      (∑ j : SingularCusp χ,conj (AllCuspCompactBesselData.factor χ j (n:ℤ) (by exact_mod_cast hn.ne') t)*
        AllCuspCompactBesselData.factor χ j (-(m:ℤ)) (neg_ne_zero.mpr (by exact_mod_cast hm.ne')) t)+
      (∑ j : SingularCusp χ,conj (AllCuspCompactBesselData.factor χ j (-(n:ℤ)) (neg_ne_zero.mpr (by exact_mod_cast hn.ne')) t)*
        AllCuspCompactBesselData.factor χ j (m:ℤ) (by exact_mod_cast hm.ne') t)+
      (∑ j : SingularCusp χ,conj (AllCuspCompactBesselData.factor χ j (-(n:ℤ)) (neg_ne_zero.mpr (by exact_mod_cast hn.ne')) t)*
        AllCuspCompactBesselData.factor χ j (-(m:ℤ)) (neg_ne_zero.mpr (by exact_mod_cast hm.ne')) t)) := by
          simp only [←Finset.sum_add_distrib,Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
    _=_ := by simp only [factor_gram,reflected];ring

/-- The actual even profile density has the literal chi twist and original profiles. -/
lemma even_profile_gram (t : ℝ) (n m : ℕ) (hn : 0<n) (hm : 0<m) (P Q : ℝ→ℂ) :
    (∑ j : SingularCusp χ,
      conj (AllCuspProfileBesselCoefficients.evenValue χ j n hn P t)*
        AllCuspProfileBesselCoefficients.evenValue χ j m hm Q t)=
      if 0<t then χ (n:ZMod q)*conj (χ (m:ZMod q))*conj (P t)*Q t*
        ((1/4:ℂ)*(2*Real.pi:ℂ)⁻¹*reflected χ t n m hn hm) else 0 := by
  by_cases ht : 0<t
  · simp only [AllCuspProfileBesselCoefficients.evenValue,ht,ite_true,map_mul,conj_conj]
    rw [←even_factor_gram,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · simp only [AllCuspProfileBesselCoefficients.evenValue,ht,ite_false,map_zero,mul_zero,Finset.sum_const_zero]

/-- Original LOW density; this is an equality, with no sign inferred. -/
lemma low_even (T : ℝ) (p : EisensteinAFE.CubicIndex q) (t : ℝ) :
    AllCuspExplicitAFEGram.lowEvenDensity χ T p t=
      if 0<t then χ (CubicAFEIndex.left p:ZMod q)*conj (χ (CubicAFEIndex.right p:ZMod q))*
        conj (AFEWeightedLowPacket.packet T χ 2 (CubicAFEIndex.secondArgument p) t)*
        AFEWeightedLowPacket.packet T χ 1 (CubicAFEIndex.firstArgument p) t*
        ((1/4:ℂ)*(2*Real.pi:ℂ)⁻¹*reflected χ t _ _ (CubicAFEIndex.left_pos p) (CubicAFEIndex.right_pos p))
      else 0 :=
  even_profile_gram χ t _ _ _ _ _ _

/-- Original SHORT density, with independent center and width parameters. -/
lemma short_even (T Δ : ℝ) (p : EisensteinAFE.CubicIndex q) (t : ℝ) :
    AllCuspExplicitAFEGram.shortEvenDensity χ T Δ p t=
      if 0<t then χ (CubicAFEIndex.left p:ZMod q)*conj (χ (CubicAFEIndex.right p:ZMod q))*
        conj (AFEWeightedShortPacket.packet T Δ χ 2 (CubicAFEIndex.secondArgument p) t)*
        AFEWeightedShortPacket.packet T Δ χ 1 (CubicAFEIndex.firstArgument p) t*
        ((1/4:ℂ)*(2*Real.pi:ℂ)⁻¹*reflected χ t _ _ (CubicAFEIndex.left_pos p) (CubicAFEIndex.right_pos p))
      else 0 :=
  even_profile_gram χ t _ _ _ _ _ _

/-- All four actual signed divisor Grams, before inducing diagonalization. -/
def arithmeticReflected (t : ℝ) (n m : ℕ) (hn : 0<n) (hm : 0<m) : ℂ :=
  AllCuspArithmeticGram.arithmetic χ ((1/2:ℂ)+I*t) (m:ℤ) (n:ℤ)
    (by exact_mod_cast hm.ne') (by exact_mod_cast hn.ne')+
  AllCuspArithmeticGram.arithmetic χ ((1/2:ℂ)+I*t) (-(m:ℤ)) (n:ℤ)
    (neg_ne_zero.mpr (by exact_mod_cast hm.ne')) (by exact_mod_cast hn.ne')+
  AllCuspArithmeticGram.arithmetic χ ((1/2:ℂ)+I*t) (m:ℤ) (-(n:ℤ))
    (by exact_mod_cast hm.ne') (neg_ne_zero.mpr (by exact_mod_cast hn.ne'))+
  AllCuspArithmeticGram.arithmetic χ ((1/2:ℂ)+I*t) (-(m:ℤ)) (-(n:ℤ))
    (neg_ne_zero.mpr (by exact_mod_cast hm.ne')) (neg_ne_zero.mpr (by exact_mod_cast hn.ne'))

lemma reflected_arithmetic (t : ℝ) (n m : ℕ) (hn : 0<n) (hm : 0<m) :
    reflected χ t n m hn hm=
      ((Real.cosh (Real.pi*t):ℂ)/(q:ℂ)^2)*
        conj (AllCuspArithmeticGram.mode t (m:ℤ))*AllCuspArithmeticGram.mode t (n:ℤ)*
          arithmeticReflected χ t n m hn hm := by
  simp only [reflected,arithmeticReflected,AllCuspArithmeticGram.critical,
    AllCuspArithmeticGram.mode,abs_neg]
  ring

/-- The original denominator and reflected finite arithmetic, in the original cubic index order. -/
def lowTerm (T : ℝ) (p : EisensteinAFE.CubicIndex q) (t : ℝ) : ℂ :=
  (4/(CubicAFEIndex.denominator p:ℂ)) *
    (if 0<t then χ (CubicAFEIndex.left p:ZMod q)*conj (χ (CubicAFEIndex.right p:ZMod q))*
      conj (AFEWeightedLowPacket.packet T χ 2 (CubicAFEIndex.secondArgument p) t)*
      AFEWeightedLowPacket.packet T χ 1 (CubicAFEIndex.firstArgument p) t*
      ((1/4:ℂ)*(2*Real.pi:ℂ)⁻¹*
        (((Real.cosh (Real.pi*t):ℂ)/(q:ℂ)^2)*
          conj (AllCuspArithmeticGram.mode t (CubicAFEIndex.right p:ℤ))*
          AllCuspArithmeticGram.mode t (CubicAFEIndex.left p:ℤ)*
          arithmeticReflected χ t _ _ (CubicAFEIndex.left_pos p) (CubicAFEIndex.right_pos p)))
    else 0)

lemma low_term_eq (T : ℝ) (p : EisensteinAFE.CubicIndex q) (t : ℝ) :
    AllCuspInfiniteAFEDensity.lowTerm χ T p t=lowTerm χ T p t := by
  simp only [AllCuspInfiniteAFEDensity.lowTerm,InfiniteWeightedAFEConvergence.coefficient,
    low_even,reflected_arithmetic,lowTerm]

/-- The exact original full-minus-selected residual; no series order or sign is changed. -/
lemma low_residual (T t : ℝ) :
    AllCuspInfiniteAFEResidual.lowDensity χ T t=
      (∑'p : EisensteinAFE.CubicIndex q, lowTerm χ T p t)-
        (2*Real.pi:ℂ)⁻¹*InfiniteWeightedAFESpectral.sixth T χ t := by
  simp only [AllCuspInfiniteAFEResidual.lowDensity,AllCuspInfiniteAFEDensity.low,low_term_eq]

/-- The original denominator and reflected finite arithmetic, in the original cubic index order. -/
def shortTerm (T Δ : ℝ) (p : EisensteinAFE.CubicIndex q) (t : ℝ) : ℂ :=
  (4/(CubicAFEIndex.denominator p:ℂ)) *
    (if 0<t then χ (CubicAFEIndex.left p:ZMod q)*conj (χ (CubicAFEIndex.right p:ZMod q))*
      conj (AFEWeightedShortPacket.packet T Δ χ 2 (CubicAFEIndex.secondArgument p) t)*
      AFEWeightedShortPacket.packet T Δ χ 1 (CubicAFEIndex.firstArgument p) t*
      ((1/4:ℂ)*(2*Real.pi:ℂ)⁻¹*
        (((Real.cosh (Real.pi*t):ℂ)/(q:ℂ)^2)*
          conj (AllCuspArithmeticGram.mode t (CubicAFEIndex.right p:ℤ))*
          AllCuspArithmeticGram.mode t (CubicAFEIndex.left p:ℤ)*
          arithmeticReflected χ t _ _ (CubicAFEIndex.left_pos p) (CubicAFEIndex.right_pos p)))
    else 0)

lemma short_term_eq (T Δ : ℝ) (p : EisensteinAFE.CubicIndex q) (t : ℝ) :
    AllCuspInfiniteAFEDensity.shortTerm χ T Δ p t=shortTerm χ T Δ p t := by
  simp only [AllCuspInfiniteAFEDensity.shortTerm,InfiniteWeightedShortAFEConvergence.coefficient,
    short_even,reflected_arithmetic,shortTerm]

lemma short_residual (T Δ t : ℝ) :
    AllCuspInfiniteAFEResidual.shortDensity χ T Δ t=
      (∑'p : EisensteinAFE.CubicIndex q, shortTerm χ T Δ p t)-
        (2*Real.pi:ℂ)⁻¹*InfiniteWeightedShortAFESpectral.sixth T Δ χ t := by
  simp only [AllCuspInfiniteAFEResidual.shortDensity,AllCuspInfiniteAFEDensity.short,short_term_eq]

end DirichletWeylBound.AllCuspAFEArithmeticGram
