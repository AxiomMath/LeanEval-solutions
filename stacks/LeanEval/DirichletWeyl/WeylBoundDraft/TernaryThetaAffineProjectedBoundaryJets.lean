module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineProjectedDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.RapidPeterssonPairing
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaHalfTauDifferential

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaAffineProjectedBoundaryJets
open UpperHalfPlane Complex MeasureTheory
open TernaryThetaRectangularDiscriminant TernaryThetaAffineCoordinates
open TernaryThetaPrincipalDomain TernaryThetaDomainPairing TernaryThetaAffineProjectedRegularity
open TernaryThetaHalfTauDifferential HalfPlaneRapidDecay

variable (odd : Bool) (N : ℕ) [NeZero N] (F : ℍ → ℂ) (hF : Continuous F) (hd : AllCuspDecay F)
  (r : Residues (width N) (period N))

def x (τ : ℍ) : ℂ := deriv (fun t => normalizedJet odd (liftJet odd N F r) t τ.im) τ.re
def y (τ : ℍ) : ℂ := deriv (fun t => normalizedJet odd (liftJet odd N F r) τ.re t) τ.im

def firstFactor (odd : Bool) (v : ℝ) : ℂ :=
  if odd then OddSqrtProductDifferential.first v else SqrtProductDifferential.first v

include hF hd in
lemma x_formula (τ : ℍ) : x odd N F r τ = normalFactor odd τ.im*liftJet odd N F r 1 0 (τ.re,τ.im) := by
  cases odd
  · exact TernaryThetaCosetTauDifferential.normalized_x _ (liftJet_derivatives false N F hF hd r) _ _ τ.im_pos
  · exact TernaryThetaRamifiedOddTauDifferential.normalized_x _ (liftJet_derivatives true N F hF hd r) _ _ τ.im_pos

include hF hd in
lemma y_formula (τ : ℍ) : y odd N F r τ = firstFactor odd τ.im*liftJet odd N F r 0 0 (τ.re,τ.im) +
    normalFactor odd τ.im*liftJet odd N F r 0 1 (τ.re,τ.im) := by
  cases odd
  · exact TernaryThetaCosetTauDifferential.normalized_y _ (liftJet_derivatives false N F hF hd r) _ _ τ.im_pos
  · exact TernaryThetaRamifiedOddTauDifferential.normalized_y _ (liftJet_derivatives true N F hF hd r) _ _ τ.im_pos

include hF hd in
lemma continuous_raw (j k : ℕ) : Continuous (fun τ : ℍ => liftJet odd N F r j k (τ.re,τ.im)) := by
  rw [continuous_iff_continuousAt]
  intro τ
  have hp : Continuous (fun τ : ℍ => (τ.re,τ.im)) := UpperHalfPlane.continuous_re.prodMk UpperHalfPlane.continuous_im
  exact (liftJet_derivatives odd N F hF hd r j k (τ.re,τ.im) τ.im_pos).continuousAt.comp (f := fun τ : ℍ => (τ.re,τ.im)) hp.continuousAt

lemma continuous_normalFactor (odd : Bool) : Continuous (fun τ : ℍ => normalFactor odd τ.im) := by
  cases odd
  · exact Complex.continuous_ofReal.comp UpperHalfPlane.continuous_im.sqrt
  · exact (Complex.continuous_ofReal.comp UpperHalfPlane.continuous_im).mul (Complex.continuous_ofReal.comp UpperHalfPlane.continuous_im.sqrt)

lemma continuous_firstFactor (odd : Bool) : Continuous (fun τ : ℍ => firstFactor odd τ.im) := by
  cases odd
  · exact (Complex.continuous_ofReal.comp UpperHalfPlane.continuous_im.sqrt).div
      (continuous_const.mul (Complex.continuous_ofReal.comp UpperHalfPlane.continuous_im)) (fun τ => by
        apply mul_ne_zero (by norm_num : (2:ℂ) ≠ 0)
        exact_mod_cast τ.im_pos.ne')
  · exact (continuous_const.mul (Complex.continuous_ofReal.comp UpperHalfPlane.continuous_im.sqrt)).div_const 2

include hF hd in
lemma continuous_x : Continuous (x odd N F r) := by
  simp_rw [show x odd N F r = fun τ => normalFactor odd τ.im*liftJet odd N F r 1 0 (τ.re,τ.im)
    from funext (x_formula odd N F hF hd r)]
  exact (continuous_normalFactor odd).mul (continuous_raw odd N F hF hd r 1 0)

include hF hd in
lemma continuous_y : Continuous (y odd N F r) := by
  simp_rw [show y odd N F r = fun τ => firstFactor odd τ.im*liftJet odd N F r 0 0 (τ.re,τ.im) +
      normalFactor odd τ.im*liftJet odd N F r 0 1 (τ.re,τ.im) from funext (y_formula odd N F hF hd r)]
  exact ((continuous_firstFactor odd).mul (continuous_raw odd N F hF hd r 0 0)).add
    ((continuous_normalFactor odd).mul (continuous_raw odd N F hF hd r 0 1))

variable (hFi : IntegrableOn (fun z => star (F z)) (domain N))
  (hmean : (∫ z in domain N, star (F z)) = 0)

include hF hd hFi hmean in
lemma rapid_x : Rapid (x odd N F r) := by
  cases odd
  · exact TernaryThetaAffineProjectedDecay.even_x_rapid N F hF hd hFi hmean r
  · exact TernaryThetaAffineProjectedDecay.odd_x_rapid N F hF hd hFi hmean r

include hF hd hFi hmean in
lemma rapid_y : Rapid (y odd N F r) := by
  cases odd
  · exact TernaryThetaAffineProjectedDecay.even_y_rapid N F hF hd hFi hmean r
  · exact TernaryThetaAffineProjectedDecay.odd_y_rapid N F hF hd hFi hmean r

include hF hd hFi hmean in
lemma derivative_pair_integrable (G : ℍ → ℂ) (hG : Continuous G) (hdG : Rapid G) :
    IntegrableOn (RapidPeterssonPairing.density odd G (x odd N F r)) ModularGroup.fdo ∧
    IntegrableOn (RapidPeterssonPairing.density odd G (y odd N F r)) ModularGroup.fdo :=
  ⟨RapidPeterssonPairing.integrable_density odd hG (continuous_x odd N F hF hd r) hdG
    (rapid_x odd N F hF hd r hFi hmean),
   RapidPeterssonPairing.integrable_density odd hG (continuous_y odd N F hF hd r) hdG
    (rapid_y odd N F hF hd r hFi hmean)⟩

end DirichletWeylBound.TernaryThetaAffineProjectedBoundaryJets
