module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineProjectedJetDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.HalfPlaneRapidDecay

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaAffineProjectedDecay
open UpperHalfPlane Complex MeasureTheory
open TernaryThetaRectangularDiscriminant TernaryThetaAffineCoordinates TernaryThetaAffineSourceSpace
open TernaryThetaPrincipalDomain TernaryThetaDomainPairing TernaryThetaAffineProjectedRegularity
open HalfPlaneRapidDecay

variable (N : ℕ) [NeZero N] (F : ℍ → ℂ) (hF : Continuous F) (hd : AllCuspDecay F)
  (hFi : IntegrableOn (fun z => star (F z)) (domain N))
  (hmean : (∫ z in domain N, star (F z)) = 0)
  (r : Residues (width N) (period N))

include hF hd hFi hmean in
lemma raw_rapid (odd : Bool) (j k : ℕ) : Rapid (fun τ => liftJet odd N F r j k (τ.re,τ.im)) := by
  intro n
  obtain ⟨C,hC,hb⟩ := TernaryThetaAffineProjectedJetDecay.bound odd N F hF hd hFi hmean r
    (by norm_num : (0:ℝ) < 1/2) j k n
  exact ⟨C,hC,fun τ hτ => hb (τ.re,τ.im) hτ⟩

include hF hd hFi hmean in
lemma even_rapid : Rapid (TernaryThetaAffineProjectedLifts.even N F r) := by
  have h := (raw_rapid N F hF hd hFi hmean r false 0 0).sqrt_mul
  simpa only [Rapid,even_lift_eq N F hF hd,TernaryThetaCosetTauDifferential.normalizedJet] using h

include hF hd hFi hmean in
lemma odd_rapid : Rapid (TernaryThetaAffineProjectedLifts.odd N F r) := by
  have h := (raw_rapid N F hF hd hFi hmean r true 0 0).oddFactor_mul
  simpa only [Rapid,odd_lift_eq N F hF hd,TernaryThetaRamifiedOddTauDifferential.normalizedJet,
    OddSqrtProductDifferential.value] using h

include hF hd hFi hmean in
lemma even_x_rapid : Rapid (fun τ => deriv (fun x =>
    TernaryThetaCosetTauDifferential.normalizedJet (liftJet false N F r) x τ.im) τ.re) := by
  simpa only [Rapid,TernaryThetaCosetTauDifferential.normalized_x _
    (liftJet_derivatives false N F hF hd r) _ _ (UpperHalfPlane.im_pos _)] using
      (raw_rapid N F hF hd hFi hmean r false 1 0).sqrt_mul

include hF hd hFi hmean in
lemma odd_x_rapid : Rapid (fun τ => deriv (fun x =>
    TernaryThetaRamifiedOddTauDifferential.normalizedJet (liftJet true N F r) x τ.im) τ.re) := by
  simpa only [Rapid,TernaryThetaRamifiedOddTauDifferential.normalized_x _
    (liftJet_derivatives true N F hF hd r) _ _ (UpperHalfPlane.im_pos _),OddSqrtProductDifferential.value] using
      (raw_rapid N F hF hd hFi hmean r true 1 0).oddFactor_mul

include hF hd hFi hmean in
lemma even_y_rapid : Rapid (fun τ => deriv (fun y =>
    TernaryThetaCosetTauDifferential.normalizedJet (liftJet false N F r) τ.re y) τ.im) := by
  have h0 := raw_rapid N F hF hd hFi hmean r false 0 0
  have h1 := (raw_rapid N F hF hd hFi hmean r false 0 1).sqrt_mul
  have hg : ∀ τ : ℍ, 1/2 ≤ τ.im → ‖SqrtProductDifferential.first τ.im‖ ≤ (1:ℝ)*τ.im^0 := by
    intro τ hτ
    rw [SqrtProductDifferential.first,norm_div,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _),norm_ofNat,Complex.norm_real,
      Real.norm_of_nonneg τ.im_pos.le,pow_zero,mul_one]
    exact (div_le_one (by positivity : 0 < 2*τ.im)).mpr (sqrt_le_twice hτ)
  have h := (h0.polynomial_mul (fun τ => SqrtProductDifferential.first τ.im) 0 zero_le_one hg).add h1
  simpa only [Rapid,TernaryThetaCosetTauDifferential.normalized_y _
    (liftJet_derivatives false N F hF hd r) _ _ (UpperHalfPlane.im_pos _)] using h

include hF hd hFi hmean in
lemma odd_y_rapid : Rapid (fun τ => deriv (fun y =>
    TernaryThetaRamifiedOddTauDifferential.normalizedJet (liftJet true N F r) τ.re y) τ.im) := by
  have h0 := raw_rapid N F hF hd hFi hmean r true 0 0
  have h1 := (raw_rapid N F hF hd hFi hmean r true 0 1).oddFactor_mul
  have hg : ∀ τ : ℍ, 1/2 ≤ τ.im → ‖OddSqrtProductDifferential.first τ.im‖ ≤ (3:ℝ)*τ.im^1 := by
    intro τ hτ
    rw [OddSqrtProductDifferential.first,norm_div,norm_mul,norm_ofNat,norm_ofNat,
      Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),pow_one]
    have h := sqrt_le_twice hτ
    linarith
  have h := (h0.polynomial_mul (fun τ => OddSqrtProductDifferential.first τ.im) 1 (by norm_num) hg).add h1
  simpa only [Rapid,TernaryThetaRamifiedOddTauDifferential.normalized_y _
    (liftJet_derivatives true N F hF hd r) _ _ (UpperHalfPlane.im_pos _),OddSqrtProductDifferential.value] using h

end DirichletWeylBound.TernaryThetaAffineProjectedDecay
