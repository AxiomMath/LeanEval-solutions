module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCosetTauRegularity
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaSummandDifferential
public import LeanEval.DirichletWeyl.WeylBoundDraft.SqrtProductDifferential
import Mathlib

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaCosetTauDifferential
open Complex Set Filter UpperHalfPlane
open EisensteinSpatialKernel TernaryThetaCosetTauRegularity TernaryThetaCosetKernel
open TernaryThetaDiscriminant TernaryThetaSummandDifferential
open scoped ContDiff

variable (F : ℕ → ℕ → Plane → ℂ)
  (hF : ∀ j k p, 0 < p.2 → HasFDerivAt (F j k) (gradient (F (j+1) k p) (F j (k+1) p)) p)

include hF in
lemma has_x (j k : ℕ) (u v : ℝ) (hv : 0 < v) :
    HasDerivAt (fun t => F j k (t,v)) (F (j+1) k (u,v)) u := by
  have h := (hF j k (u,v) hv).comp_hasDerivAt u
    ((hasDerivAt_id u).prodMk (hasDerivAt_const u v))
  simpa only [Function.comp_def,id_eq,gradient_apply,ofReal_one,ofReal_zero,
    one_mul,zero_mul,add_zero] using h

include hF in
lemma has_y (j k : ℕ) (u v : ℝ) (hv : 0 < v) :
    HasDerivAt (fun t => F j k (u,t)) (F j (k+1) (u,v)) v := by
  have h := (hF j k (u,v) hv).comp_hasDerivAt v
    ((hasDerivAt_const v u).prodMk (hasDerivAt_id v))
  simpa only [Function.comp_def,id_eq,gradient_apply,ofReal_one,ofReal_zero,
    one_mul,zero_mul,zero_add] using h

def normalizedJet (u v : ℝ) : ℂ := (Real.sqrt v : ℂ) * F 0 0 (u,v)

include hF in
lemma normalized_x (u v : ℝ) (hv : 0 < v) :
    deriv (fun t => normalizedJet F t v) u = (Real.sqrt v : ℂ) * F 1 0 (u,v) :=
  ((has_x F hF 0 0 u v hv).const_mul (Real.sqrt v : ℂ)).deriv

include hF in
lemma normalized_xx (u v : ℝ) (hv : 0 < v) :
    deriv (deriv (fun t => normalizedJet F t v)) u = (Real.sqrt v : ℂ) * F 2 0 (u,v) := by
  rw [show deriv (fun t => normalizedJet F t v) = (fun t => (Real.sqrt v : ℂ) * F 1 0 (t,v))
    from funext (fun t => normalized_x F hF t v hv)]
  exact ((has_x F hF 1 0 u v hv).const_mul (Real.sqrt v : ℂ)).deriv

include hF in
lemma normalized_y (u v : ℝ) (hv : 0 < v) :
    deriv (fun t => normalizedJet F u t) v =
      SqrtProductDifferential.first v * F 0 0 (u,v) + (Real.sqrt v : ℂ) * F 0 1 (u,v) :=
  (SqrtProductDifferential.derivative_product hv (has_y F hF 0 0 u v hv)).deriv

include hF in
lemma normalized_yy (u v : ℝ) (hv : 0 < v) :
    deriv (deriv (fun t => normalizedJet F u t)) v =
      SqrtProductDifferential.second v * F 0 0 (u,v) +
        (Real.sqrt v : ℂ) / (v : ℂ) * F 0 1 (u,v) + (Real.sqrt v : ℂ) * F 0 2 (u,v) := by
  have he : deriv (fun t => normalizedJet F u t) =ᶠ[nhds v]
      (fun t => SqrtProductDifferential.first t * F 0 0 (u,t) + (Real.sqrt t : ℂ) * F 0 1 (u,t)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hv] with t ht
    exact normalized_y F hF u t ht
  exact he.deriv_eq.trans (SqrtProductDifferential.derivative_product_first hv
    (has_y F hF 0 0 u v hv) (has_y F hF 0 1 u v hv)).deriv

include hF in
/-- The sqrt(v) contributions cancel exactly in weight one half. -/
lemma weight_formula (u v : ℝ) (hv : 0 < v) :
    weightLap (1/2) (normalizedJet F) u v = (Real.sqrt v : ℂ) *
      (-(v : ℂ)^2 * (F 2 0 (u,v) + F 0 2 (u,v)) +
        Complex.I * (v : ℂ)/2 * F 1 0 (u,v) - 3*(v : ℂ)/2 * F 0 1 (u,v)) := by
  have hv0 : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  rw [weightLap,normalized_xx F hF u v hv,normalized_yy F hF u v hv,
    normalized_x F hF u v hv,normalized_y F hF u v hv]
  simp only [SqrtProductDifferential.first,SqrtProductDifferential.second,
    ofReal_div,ofReal_one,ofReal_ofNat]
  field_simp
  ring

variable {F hF}

lemma sumJet_derivatives (N : ℕ) [NeZero N] (r : Residues N) (z : ℍ) :
    ∀ j k p, 0 < p.2 → HasFDerivAt (PlaneJetSeries.sumJet (jet N r z) j k)
      (gradient (PlaneJetSeries.sumJet (jet N r z) (j+1) k p)
        (PlaneJetSeries.sumJet (jet N r z) j (k+1) p)) p := by
  intro j k p hp
  exact PlaneJetSeries.hasFDerivAt_sumJet (bandBounds N r z) (hasMixedDerivatives N r z) j k hp

lemma normalizedJet_eq_kernel (N : ℕ) (r : Residues N) (z : ℍ) (w : Fin 3 → ℤ) :
    normalizedJet (jet N r z w) =
      fun u v => kernel (2*Real.pi) z.re z.im u v (point N r w) := by
  funext u v
  unfold normalizedJet jet kernel TernaryThetaPartialDerivatives.scalarTerm
    TernaryThetaPartialDerivatives.uFactor TernaryThetaPartialDerivatives.vFactor
  rw [TernaryThetaMajorantDifferential.R_eq_majorant]
  simp only [pow_zero,one_mul]
  congr 2
  push_cast
  ring

lemma normalizedJet_eq_normalized (N : ℕ) (r : Residues N) (z τ : ℍ) :
    normalizedJet (PlaneJetSeries.sumJet (jet N r z)) τ.re τ.im = normalized N r z τ := by
  rw [normalizedJet,← raw_eq_sumJet]
  rfl

lemma summable_jet (N : ℕ) [NeZero N] (r : Residues N) (z : ℍ) (j k : ℕ)
    (u v : ℝ) (hv : 0 < v) : Summable (fun w => jet N r z w j k (u,v)) :=
  (PlaneJetSeries.summable_norm (bandBounds N r z) j k (p:=(u,v)) hv).of_norm

/-- True tau differentiation commutes with the normalized infinite coset series. -/
lemma weightLap_eq_tsum (N : ℕ) [NeZero N] (r : Residues N) (z τ : ℍ) :
    weightLap (1/2) (normalizedJet (PlaneJetSeries.sumJet (jet N r z))) τ.re τ.im =
      ∑' w, weightLap (1/2) (fun u v => kernel (2*Real.pi) z.re z.im u v (point N r w)) τ.re τ.im := by
  rw [weight_formula _ (sumJet_derivatives N r z) τ.re τ.im τ.im_pos]
  have hw (w : Fin 3 → ℤ) : weightLap (1/2)
      (fun u v => kernel (2*Real.pi) z.re z.im u v (point N r w)) τ.re τ.im =
      (Real.sqrt τ.im : ℂ) * (-(τ.im : ℂ)^2 * (jet N r z w 2 0 (τ.re,τ.im) + jet N r z w 0 2 (τ.re,τ.im)) +
        Complex.I*(τ.im : ℂ)/2 * jet N r z w 1 0 (τ.re,τ.im) - 3*(τ.im : ℂ)/2 * jet N r z w 0 1 (τ.re,τ.im)) := by
    rw [← normalizedJet_eq_kernel]
    exact weight_formula _ (hasMixedDerivatives N r z w) τ.re τ.im τ.im_pos
  simp_rw [hw]
  rw [tsum_mul_left]
  congr 1
  have h20 := summable_jet N r z 2 0 τ.re τ.im τ.im_pos
  have h02 := summable_jet N r z 0 2 τ.re τ.im τ.im_pos
  have h10 := summable_jet N r z 1 0 τ.re τ.im τ.im_pos
  have h01 := summable_jet N r z 0 1 τ.re τ.im τ.im_pos
  rw [(((h20.add h02).mul_left _).add (h10.mul_left _)).tsum_sub (h01.mul_left _),
    ((h20.add h02).mul_left _).tsum_add (h10.mul_left _),tsum_mul_left,tsum_mul_left,
    tsum_mul_left,h20.tsum_add h02]
  rfl

end DirichletWeylBound.TernaryThetaCosetTauDifferential
