module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FourMixedChannelDensity
public import LeanEval.DirichletWeyl.WeylBoundDraft.FourAxisChannelDensity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FourSelectedChannelNormalization
open Complex CharacterCRT MixedInducingPair DistinguishedBoundaryChannelDensity
open scoped ComplexConjugate

/-- Principal lifting of the odd square is exactly the original level-4m square. -/
theorem square {m : ℕ} (h : (4:ℕ).Coprime m) (χ : DirichletCharacter ℂ (4*m)) :
    FourInducingLift.lift ((rightFactor (ZMod.chineseRemainder h) χ)^2)=χ^2 := by
  simpa only [FourInducingLift.lift,map_one,one_mul] using
    FourInducingLift.pair h χ 1 ((rightFactor (ZMod.chineseRemainder h) χ)^2) (one_mul _)

/-- Its inverse-square lift is also literal, including all nonunits. -/
theorem inverse_square {m : ℕ} (h : (4:ℕ).Coprime m) (χ : DirichletCharacter ℂ (4*m)) :
    FourInducingLift.lift (((rightFactor (ZMod.chineseRemainder h) χ)⁻¹)^2)=(χ⁻¹)^2 := by
  rw [inv_pow,show FourInducingLift.lift (((rightFactor (ZMod.chineseRemainder h) χ)^2)⁻¹)=
    (FourInducingLift.lift ((rightFactor (ZMod.chineseRemainder h) χ)^2))⁻¹ by
      simp only [FourInducingLift.lift,map_inv],square,inv_pow]

/-- The conductor-selected quotient is the literal original character after lifting. -/
theorem conductor_twist {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b)
    (h4 : (4:ℕ).Coprime (a*b)) (χ : DirichletCharacter ℂ (4*(a*b)))
    (ha : ((rightFactor (ZMod.chineseRemainder h4) χ)^2).conductor=a) :
    χ*(FourInducingLift.lift (mu h (rightFactor (ZMod.chineseRemainder h4) χ)))⁻¹=χ := by
  rw [ConductorSelectedChannel.mu_eq_one h _ ha]
  simp only [FourInducingLift.lift,map_one,inv_one,mul_one]

/-- The transverse-selected quotient is the literal inverse original character. -/
theorem transverse_twist {b : ℕ} (h : Nat.Coprime 1 b)
    (h4 : (4:ℕ).Coprime (1*b)) (χ : DirichletCharacter ℂ (4*(1*b))) :
    χ*(FourInducingLift.lift (mu h (rightFactor (ZMod.chineseRemainder h4) χ)))⁻¹=χ⁻¹ := by
  rw [DistinguishedBoundaryChannelDensity.transverse_mu,square]
  group

/-- Exact grouped mixed weight with the original-q denominator, before selection. -/
theorem mixed_formula {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b)
    (h4 : (4:ℕ).Coprime (a*b)) (χ ψq : DirichletCharacter ℂ (4*(a*b))) (t : ℝ) :
    FourMixedChannelDensity.weight h h4 χ ψq t=
      (4*‖gaussSum (axisCharacter h (rightFactor (ZMod.chineseRemainder h4) χ)) ZMod.stdAddChar‖^2)/
        ((4*Real.pi*b)*(a:ℝ)^2*‖ψq.LFunction (2*(1/2-I*(t:ℂ)))‖^2) := by
  rw [FourMixedChannelDensity.weight,norm_div,norm_mul,div_pow,mul_pow,
    mixed_normalization_norm h,Complex.norm_ofNat]
  ring

/-- The conductor-selected odd channel, after summing all three four-rows, has
TWICE the original reflected Fricke density. -/
theorem conductor_weight {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b)
    (h4 : (4:ℕ).Coprime (a*b)) (χ : DirichletCharacter ℂ (4*(a*b)))
    (ha : ((rightFactor (ZMod.chineseRemainder h4) χ)^2).conductor=a) (t : ℝ) :
    FourMixedChannelDensity.weight h h4 χ
      (FourInducingLift.lift (psi h (rightFactor (ZMod.chineseRemainder h4) χ))) t=
        2*(2*Real.pi)⁻¹*ActualFrickeDensity.actualDensity χ (-t) := by
  rw [mixed_formula,ConductorSelectedChannel.gauss_norm_sq h _ ha,
    ConductorSelectedChannel.scalar_character h _ ha,inverse_square,
    ActualFrickeDensity.actualDensity,FrickePrefactorDensity.normalized_norm_sq]
  have he : 2*(1/2-I*(t:ℂ))=1+2*I*((-t:ℝ):ℂ) := by push_cast;ring
  rw [he,Nat.cast_mul,Nat.cast_mul]
  have ha0 : (a:ℝ)≠0 := by exact_mod_cast NeZero.ne a
  field_simp
  ring

/-- The pure-axis conductor-selected endpoint, including m=1, retains the same factor two. -/
theorem axis_weight {m : ℕ} [NeZero m] (h : (4:ℕ).Coprime m)
    (χ : DirichletCharacter ℂ (4*m))
    (hsq : (((rightFactor (ZMod.chineseRemainder h) χ)⁻¹)^2).IsPrimitive) (t : ℝ) :
    FourAxisChannelDensity.weight h χ
      (FourInducingLift.lift (AxisTwistCharacters.character (rightFactor (ZMod.chineseRemainder h) χ))) t=
        2*(2*Real.pi)⁻¹*ActualFrickeDensity.actualDensity χ (-t) := by
  rw [FourAxisChannelDensity.weight,norm_div,norm_mul,div_pow,mul_pow,
    axis_normalization_norm,AxisTwistCharacters.character,norm_gaussSum_sq _ hsq,
    Complex.norm_ofNat,inverse_square,ActualFrickeDensity.actualDensity,
    FrickePrefactorDensity.normalized_norm_sq]
  have he : 2*(1/2-I*(t:ℂ))=1+2*I*((-t:ℝ):ℂ) := by push_cast;ring
  rw [he,Nat.cast_mul]
  have hm0 : (m:ℝ)≠0 := by exact_mod_cast NeZero.ne m
  field_simp
  ring

/-- The original transverse selected channel also has grouped relative factor two. -/
theorem transverse_weight {b : ℕ} [NeZero b] (h : Nat.Coprime 1 b)
    (h4 : (4:ℕ).Coprime (1*b)) (χ : DirichletCharacter ℂ (4*(1*b))) {t : ℝ} (ht : 0<t) :
    FourMixedChannelDensity.weight h h4 χ
      (FourInducingLift.lift (psi h (rightFactor (ZMod.chineseRemainder h4) χ))) t=
        2*(2*Real.pi)⁻¹*ActualFrickeDensity.actualDensity χ t := by
  let χm := rightFactor (ZMod.chineseRemainder h4) χ
  have hk : (axisCharacter h χm).IsPrimitive := Nat.dvd_one.mp (axisCharacter h χm).conductor_dvd_level
  rw [mixed_formula,DistinguishedBoundaryChannelDensity.transverse_psi,square,norm_gaussSum_sq _ hk,
    ActualFrickeDensity.actualDensity,FrickePrefactorDensity.normalized_norm_sq]
  have hs : (1+2*I*(t:ℂ):ℂ)≠1 := by
    intro H
    have HH := congrArg Complex.im H
    norm_num at HH
    linarith
  have H := LFunction_inv_eq_conj (χ^2) hs
  have he : conj (1+2*I*(t:ℂ))=2*(1/2-I*(t:ℂ)) := by simp [map_ofNat];ring
  have hn : ‖((χ⁻¹)^2).LFunction (1+2*I*(t:ℂ))‖=
      ‖(χ^2).LFunction (2*(1/2-I*(t:ℂ)))‖ := by
    simpa only [inv_pow,he,norm_conj] using congrArg norm H
  rw [hn]
  push_cast
  ring

end DirichletWeylBound.FourSelectedChannelNormalization
