module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRamifiedOddTauRegularity
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRamifiedOddSummandDifferential
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCosetTauDifferential
public import LeanEval.DirichletWeyl.WeylBoundDraft.OddSqrtProductDifferential

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaRamifiedOddTauDifferential
open Complex Set Filter UpperHalfPlane EisensteinSpatialKernel
open TernaryThetaRamifiedOddTauRegularity TernaryThetaRamifiedOddSummandDifferential
open TernaryThetaSummandDifferential (weightLap)
open TernaryThetaCosetTauDifferential (has_x has_y)
open scoped ContDiff

variable (F : ℕ→ℕ→Plane→ℂ)
  (hF : ∀j k p,0<p.2 → HasFDerivAt (F j k) (gradient (F (j+1) k p) (F j (k+1) p)) p)

def normalizedJet (u v : ℝ) : ℂ := OddSqrtProductDifferential.value v*F 0 0 (u,v)

include hF in
lemma normalized_x (u v : ℝ) (hv : 0<v) :
    deriv (fun t => normalizedJet F t v) u=OddSqrtProductDifferential.value v*F 1 0 (u,v) :=
  ((has_x F hF 0 0 u v hv).const_mul _).deriv

include hF in
lemma normalized_xx (u v : ℝ) (hv : 0<v) :
    deriv (deriv (fun t => normalizedJet F t v)) u=OddSqrtProductDifferential.value v*F 2 0 (u,v) := by
  rw [show deriv (fun t => normalizedJet F t v)=(fun t => OddSqrtProductDifferential.value v*F 1 0 (t,v))
    from funext (fun t => normalized_x F hF t v hv)]
  exact ((has_x F hF 1 0 u v hv).const_mul _).deriv

include hF in
lemma normalized_y (u v : ℝ) (hv : 0<v) :
    deriv (fun t => normalizedJet F u t) v=
      OddSqrtProductDifferential.first v*F 0 0 (u,v)+OddSqrtProductDifferential.value v*F 0 1 (u,v) :=
  (OddSqrtProductDifferential.derivative_product hv (has_y F hF 0 0 u v hv)).deriv

include hF in
lemma normalized_yy (u v : ℝ) (hv : 0<v) :
    deriv (deriv (fun t => normalizedJet F u t)) v=
      OddSqrtProductDifferential.second v*F 0 0 (u,v)+3*(Real.sqrt v:ℂ)*F 0 1 (u,v)+
        OddSqrtProductDifferential.value v*F 0 2 (u,v) := by
  have he : deriv (fun t => normalizedJet F u t) =ᶠ[nhds v]
      fun t => OddSqrtProductDifferential.first t*F 0 0 (u,t)+OddSqrtProductDifferential.value t*F 0 1 (u,t) := by
    filter_upwards [isOpen_Ioi.mem_nhds hv] with t ht
    exact normalized_y F hF u t ht
  exact he.deriv_eq.trans (OddSqrtProductDifferential.derivative_product_first hv
    (has_y F hF 0 0 u v hv) (has_y F hF 0 1 u v hv)).deriv

include hF in
lemma weight_formula (u v : ℝ) (hv : 0<v) :
    weightLap (-1/2) (normalizedJet F) u v=OddSqrtProductDifferential.value v*
      (-(v:ℂ)^2*(F 2 0 (u,v)+F 0 2 (u,v))-Complex.I*(v:ℂ)/2*F 1 0 (u,v)-5*(v:ℂ)/2*F 0 1 (u,v)) := by
  have hv0 : (v:ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  rw [weightLap,normalized_xx F hF u v hv,normalized_yy F hF u v hv,
    normalized_x F hF u v hv,normalized_y F hF u v hv]
  simp only [OddSqrtProductDifferential.first,OddSqrtProductDifferential.second,OddSqrtProductDifferential.value,
    ofReal_div,ofReal_neg,ofReal_one,ofReal_ofNat]
  field_simp
  ring

variable {F hF} {q : ℕ} [NeZero q]

omit [NeZero q] in
lemma normalizedJet_eq_summand (χ : DirichletCharacter ℂ q) (z : ℍ) (w : Fin 3→ℤ) :
    normalizedJet (jet χ z w)=fun u v => summand χ w z.re z.im u v := by
  funext u v
  have h := congrFun (congrFun (TernaryThetaCosetTauDifferential.normalizedJet_eq_kernel (q*q) 0 z w) u) v
  unfold TernaryThetaCosetTauDifferential.normalizedJet at h
  unfold normalizedJet jet summand TernaryThetaOddSummandDifferential.kernel OddSqrtProductDifferential.value
  rw [TernaryThetaNegativeDifferential.N_eq_negative,←h]
  ring

lemma normalizedJet_eq_normalized (χ : DirichletCharacter ℂ q) (z τ : ℍ) :
    normalizedJet (PlaneJetSeries.sumJet (jet χ z)) τ.re τ.im=TernaryThetaRamifiedOddFinite.normalized χ z τ := by
  rw [normalizedJet,←raw_eq_sumJet,OddSqrtProductDifferential.value_eq_rpow τ.im_pos]
  rfl

omit [NeZero q] in
lemma summand_weight_formula (χ : DirichletCharacter ℂ q) (z τ : ℍ) (w : Fin 3→ℤ) :
    weightLap (-1/2) (fun u v => summand χ w z.re z.im u v) τ.re τ.im=
      OddSqrtProductDifferential.value τ.im*
        (-(τ.im:ℂ)^2*(jet χ z w 2 0 (τ.re,τ.im)+jet χ z w 0 2 (τ.re,τ.im))-
          Complex.I*(τ.im:ℂ)/2*jet χ z w 1 0 (τ.re,τ.im)-5*(τ.im:ℂ)/2*jet χ z w 0 1 (τ.re,τ.im)) := by
  rw [←normalizedJet_eq_summand]
  exact weight_formula _ (hasMixedDerivatives χ z w) τ.re τ.im τ.im_pos

lemma summable_weight (χ : DirichletCharacter ℂ q) (z τ : ℍ) :
    Summable (fun w => weightLap (-1/2) (fun u v => summand χ w z.re z.im u v) τ.re τ.im) := by
  simp_rw [summand_weight_formula]
  exact (((((summable_jet χ z 2 0 τ.re τ.im τ.im_pos).add
    (summable_jet χ z 0 2 τ.re τ.im τ.im_pos)).mul_left _).sub
      ((summable_jet χ z 1 0 τ.re τ.im τ.im_pos).mul_left _)).sub
        ((summable_jet χ z 0 1 τ.re τ.im τ.im_pos).mul_left _)).mul_left _

lemma weightLap_eq_tsum (χ : DirichletCharacter ℂ q) (z τ : ℍ) :
    weightLap (-1/2) (normalizedJet (PlaneJetSeries.sumJet (jet χ z))) τ.re τ.im=
      ∑'w,weightLap (-1/2) (fun u v => summand χ w z.re z.im u v) τ.re τ.im := by
  rw [weight_formula _ (sumJet_derivatives χ z) τ.re τ.im τ.im_pos]
  simp_rw [summand_weight_formula]
  rw [tsum_mul_left]
  congr 1
  have h20 := summable_jet χ z 2 0 τ.re τ.im τ.im_pos
  have h02 := summable_jet χ z 0 2 τ.re τ.im τ.im_pos
  have h10 := summable_jet χ z 1 0 τ.re τ.im τ.im_pos
  have h01 := summable_jet χ z 0 1 τ.re τ.im τ.im_pos
  rw [(((h20.add h02).mul_left _).sub (h10.mul_left _)).tsum_sub (h01.mul_left _),
    ((h20.add h02).mul_left _).tsum_sub (h10.mul_left _),tsum_mul_left,tsum_mul_left,
    tsum_mul_left,h20.tsum_add h02]
  rfl

end DirichletWeylBound.TernaryThetaRamifiedOddTauDifferential
