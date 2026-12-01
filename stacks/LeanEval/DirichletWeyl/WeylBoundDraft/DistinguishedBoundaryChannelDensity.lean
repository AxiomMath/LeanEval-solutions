module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualInducingChannelDensity
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualPureAxisChannelDensity
public import LeanEval.DirichletWeyl.WeylBoundDraft.ConductorSelectedChannel
public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickePrefactorDensity
public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickeOrientedMoment

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.DistinguishedBoundaryChannelDensity
open Complex MixedInducingPair BoundaryChannelDensityNormalization ActualInducingChannelDensity
open scoped ComplexConjugate

lemma mixed_normalization_norm {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b)
    (κ : DirichletCharacter ℂ a) (η : DirichletCharacter ℂ b) (t : ℝ) :
    ‖BoundaryMixedLSeries.normalization κ η (1/2-I*(t:ℂ))‖^2=
      ‖gaussSum κ ZMod.stdAddChar‖^2/(a:ℝ)^2 := by
  have hp : ‖(a:ℂ)^(1-2*(1/2-I*(t:ℂ)))‖=1 := by
    rw [Complex.norm_natCast_cpow_of_pos (NeZero.pos a)]
    norm_num
  have hη : ‖η⁻¹ (a:ZMod b)‖=1 := by
    obtain ⟨u,hu⟩ := (ZMod.isUnit_iff_coprime a b).mpr h
    rw [←hu]
    exact DirichletCharacter.unit_norm_eq_one _ u
  rw [BoundaryMixedLSeries.normalization,norm_mul,norm_mul,hp,hη,one_mul,mul_one,
    norm_div,Complex.norm_natCast,div_pow]

lemma mixed_weight_formula {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b)
    (χ : DirichletCharacter ℂ (a*b)) (t : ℝ) :
    mixedWeight h χ t=
      (4*‖gaussSum (axisCharacter h χ) ZMod.stdAddChar‖^2)/
        ((2*Real.pi*b)*(a:ℝ)^2*‖(psi h χ).LFunction (2*(1/2-I*(t:ℂ)))‖^2) := by
  rw [mixedWeight,mixedScalar,norm_div,norm_mul,div_pow,mul_pow,
    mixed_normalization_norm h,Complex.norm_ofNat]
  ring

/-- The conductor-selected channel has exactly unit relative normalization against the reflected Fricke term. -/
lemma conductor_selected_weight {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b)
    (χ : DirichletCharacter ℂ (a*b)) (ha : (χ^2).conductor=a) (t : ℝ) :
    mixedWeight h χ t=(2*Real.pi)⁻¹*ActualFrickeDensity.actualDensity χ (-t) := by
  rw [mixed_weight_formula h χ t,ConductorSelectedChannel.gauss_norm_sq h χ ha,
    ConductorSelectedChannel.scalar_character h χ ha,ActualFrickeDensity.actualDensity,
    FrickePrefactorDensity.normalized_norm_sq]
  have he : 2*(1/2-I*(t:ℂ))=1+2*I*((-t:ℝ):ℂ) := by push_cast;ring
  rw [he,Nat.cast_mul]
  have ha0 : (a:ℝ)≠0 := by exact_mod_cast NeZero.ne a
  field_simp

lemma axis_normalization_norm {q : ℕ} [NeZero q] (κ : DirichletCharacter ℂ q) (t : ℝ) :
    ‖BoundaryAxisUnramified.normalization κ (1/2-I*(t:ℂ))‖^2=
      ‖gaussSum κ ZMod.stdAddChar‖^2/(q:ℝ)^2 := by
  have hp : ‖(q:ℂ)^(1-2*(1/2-I*(t:ℂ)))‖=1 := by
    rw [Complex.norm_natCast_cpow_of_pos (NeZero.pos q)]
    norm_num
  rw [BoundaryAxisUnramified.normalization,norm_mul,hp,one_mul,
    norm_div,Complex.norm_natCast,div_pow]

lemma pure_axis_selected_weight {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : ((χ⁻¹)^2).IsPrimitive) (t : ℝ) :
    ActualPureAxisChannelDensity.weight χ t=
      (2*Real.pi)⁻¹*ActualFrickeDensity.actualDensity χ (-t) := by
  rw [ActualPureAxisChannelDensity.weight,axisScalar,norm_div,norm_mul,div_pow,mul_pow,
    axis_normalization_norm,AxisTwistCharacters.character,norm_gaussSum_sq _ hχ,
    Complex.norm_ofNat,ActualFrickeDensity.actualDensity,
    FrickePrefactorDensity.normalized_norm_sq]
  have he : 2*(1/2-I*(t:ℂ))=1+2*I*((-t:ℝ):ℂ) := by push_cast;ring
  rw [he]
  have hq0 : (q:ℝ)≠0 := by exact_mod_cast NeZero.ne q
  field_simp
  norm_num

lemma transverse_nu {b : ℕ} (h : Nat.Coprime 1 b) (χ : DirichletCharacter ℂ (1*b)) :
    nu h χ=1 := by
  rw [←axis_inverse,show axisCharacter h χ=1 from Subsingleton.elim _ _,inv_one,map_one]

lemma transverse_mu {b : ℕ} (h : Nat.Coprime 1 b) (χ : DirichletCharacter ℂ (1*b)) :
    mu h χ=χ^2 := by
  have H := pair h χ
  simpa only [transverse_nu,mul_one] using H

lemma transverse_psi {b : ℕ} (h : Nat.Coprime 1 b) (χ : DirichletCharacter ℂ (1*b)) :
    psi h χ=χ^2 := by rw [psi,transverse_mu,transverse_nu,inv_one,mul_one]

lemma transverse_twist {b : ℕ} (h : Nat.Coprime 1 b) (χ : DirichletCharacter ℂ (1*b)) :
    χ*(mu h χ)⁻¹=χ⁻¹ := by
  simp only [transverse_mu,pow_two,mul_inv_rev,←mul_assoc,mul_inv_cancel,one_mul]

lemma transverse_weight {b : ℕ} [NeZero b] (h : Nat.Coprime 1 b)
    (χ : DirichletCharacter ℂ (1*b)) {t : ℝ} (ht : 0<t) :
    mixedWeight h χ t=(2*Real.pi)⁻¹*ActualFrickeDensity.actualDensity χ t := by
  have hk : (axisCharacter h χ).IsPrimitive :=
    Nat.dvd_one.mp (axisCharacter h χ).conductor_dvd_level
  rw [mixed_weight_formula,transverse_psi,norm_gaussSum_sq _ hk,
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

lemma transverse_low_selected {b : ℕ} [NeZero b] (h : Nat.Coprime 1 b) (hb : 1<b)
    (χ : DirichletCharacter ℂ (1*b)) (hχ : χ.IsPrimitive) (T t : ℝ) :
    (∑' p,AllCuspAFEAtomDensity.lowTerm χ (psi h χ)
      (fun cd=>MixedDivisorHecke.row h χ cd.1 cd.2) ((b:ℝ)*Nat.totient (1*b)) T p t)=
        if 0<t then (2*Real.pi:ℂ)⁻¹*InfiniteWeightedAFESpectral.sixth T χ t else 0 := by
  rw [mixed_low_sum h hb χ hχ (by omega)]
  by_cases ht : 0<t
  · rw [ite_eq_left ht,ite_eq_left ht,transverse_weight h χ ht,transverse_twist]
    simp only [InfiniteWeightedAFESpectral.sixth,FrickeOrientedMoment.naturalSixth]
    push_cast
    ring
  · rw [ite_eq_right ht,ite_eq_right ht]

lemma transverse_short_selected {b : ℕ} [NeZero b] (h : Nat.Coprime 1 b) (hb : 1<b)
    (χ : DirichletCharacter ℂ (1*b)) (hχ : χ.IsPrimitive) (T Δ t : ℝ) :
    (∑' p,AllCuspAFEAtomDensity.shortTerm χ (psi h χ)
      (fun cd=>MixedDivisorHecke.row h χ cd.1 cd.2) ((b:ℝ)*Nat.totient (1*b)) T Δ p t)=
        if 0<t then (2*Real.pi:ℂ)⁻¹*InfiniteWeightedShortAFESpectral.sixth T Δ χ t else 0 := by
  rw [mixed_short_sum h hb χ hχ (by omega)]
  by_cases ht : 0<t
  · rw [ite_eq_left ht,ite_eq_left ht,transverse_weight h χ ht,transverse_twist]
    simp only [InfiniteWeightedShortAFESpectral.sixth,FrickeOrientedMoment.naturalSixth]
    push_cast
    ring
  · rw [ite_eq_right ht,ite_eq_right ht]

lemma conductor_low_selected {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b) (hb : 1<b)
    (χ : DirichletCharacter ℂ (a*b)) (hχ : χ.IsPrimitive) (hq : a*b≠1)
    (ha : (χ^2).conductor=a) (T t : ℝ) :
    (∑' p,AllCuspAFEAtomDensity.lowTerm χ (psi h χ)
      (fun cd=>MixedDivisorHecke.row h χ cd.1 cd.2) ((b:ℝ)*Nat.totient (a*b)) T p t)=
        if 0<t then (2*Real.pi:ℂ)⁻¹*InfiniteWeightedAFESpectral.sixth T χ (-t) else 0 := by
  rw [mixed_low_sum h hb χ hχ hq]
  by_cases ht : 0<t
  · rw [ite_eq_left ht,ite_eq_left ht,conductor_selected_weight h χ ha,
      ConductorSelectedChannel.twist h χ ha]
    simp only [InfiniteWeightedAFESpectral.sixth,FrickeOrientedMoment.naturalSixth,
      FrickeOrientedMoment.norm_inverse_central,neg_neg,ofReal_neg,SpectralTest.lowTest_even]
    push_cast
    ring
  · rw [ite_eq_right ht,ite_eq_right ht]

lemma conductor_short_selected {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b) (hb : 1<b)
    (χ : DirichletCharacter ℂ (a*b)) (hχ : χ.IsPrimitive) (hq : a*b≠1)
    (ha : (χ^2).conductor=a) (T Δ t : ℝ) :
    (∑' p,AllCuspAFEAtomDensity.shortTerm χ (psi h χ)
      (fun cd=>MixedDivisorHecke.row h χ cd.1 cd.2) ((b:ℝ)*Nat.totient (a*b)) T Δ p t)=
        if 0<t then (2*Real.pi:ℂ)⁻¹*InfiniteWeightedShortAFESpectral.sixth T Δ χ (-t) else 0 := by
  rw [mixed_short_sum h hb χ hχ hq]
  by_cases ht : 0<t
  · rw [ite_eq_left ht,ite_eq_left ht,conductor_selected_weight h χ ha,
      ConductorSelectedChannel.twist h χ ha]
    simp only [InfiniteWeightedShortAFESpectral.sixth,FrickeOrientedMoment.naturalSixth,
      FrickeOrientedMoment.norm_inverse_central,neg_neg,ofReal_neg,AdmissibleShortTest.even]
    push_cast
    ring
  · rw [ite_eq_right ht,ite_eq_right ht]

lemma pure_axis_low_selected {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q≠1) (hsq : ((χ⁻¹)^2).IsPrimitive) (T t : ℝ) :
    (∑' p,AllCuspAFEAtomDensity.lowTerm χ (AxisTwistCharacters.character χ)
      (ActualPureAxisChannelDensity.row χ) (Nat.totient q) T p t)=
        if 0<t then (2*Real.pi:ℂ)⁻¹*InfiniteWeightedAFESpectral.sixth T χ (-t) else 0 := by
  rw [ActualPureAxisChannelDensity.low_sum χ hχ hq]
  by_cases ht : 0<t
  · rw [ite_eq_left ht,ite_eq_left ht,pure_axis_selected_weight χ hsq]
    simp only [InfiniteWeightedAFESpectral.sixth,FrickeOrientedMoment.naturalSixth,
      FrickeOrientedMoment.norm_inverse_central,neg_neg,ofReal_neg,SpectralTest.lowTest_even]
    push_cast
    ring
  · rw [ite_eq_right ht,ite_eq_right ht]

lemma pure_axis_short_selected {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q≠1) (hsq : ((χ⁻¹)^2).IsPrimitive) (T Δ t : ℝ) :
    (∑' p,AllCuspAFEAtomDensity.shortTerm χ (AxisTwistCharacters.character χ)
      (ActualPureAxisChannelDensity.row χ) (Nat.totient q) T Δ p t)=
        if 0<t then (2*Real.pi:ℂ)⁻¹*InfiniteWeightedShortAFESpectral.sixth T Δ χ (-t) else 0 := by
  rw [ActualPureAxisChannelDensity.short_sum χ hχ hq]
  by_cases ht : 0<t
  · rw [ite_eq_left ht,ite_eq_left ht,pure_axis_selected_weight χ hsq]
    simp only [InfiniteWeightedShortAFESpectral.sixth,FrickeOrientedMoment.naturalSixth,
      FrickeOrientedMoment.norm_inverse_central,neg_neg,ofReal_neg,AdmissibleShortTest.even]
    push_cast
    ring
  · rw [ite_eq_right ht,ite_eq_right ht]

end DirichletWeylBound.DistinguishedBoundaryChannelDensity
