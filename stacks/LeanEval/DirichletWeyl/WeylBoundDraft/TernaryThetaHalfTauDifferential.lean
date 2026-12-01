module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaHalfSummandDifferential
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRectangularTauJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRamifiedOddTauDifferential

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaHalfTauDifferential
open UpperHalfPlane Complex EisensteinSpatialKernel
open TernaryThetaRectangularDiscriminant
open TernaryThetaHalfZRegularity TernaryThetaHalfSummandDifferential TernaryThetaRectangularTauJets
open TernaryThetaSelectedDilation TernaryThetaPartialDerivatives
open TernaryThetaSummandDifferential (weightLap)

def normalFactor (odd : Bool) (v : ℝ) : ℂ :=
  if odd then OddSqrtProductDifferential.value v else (Real.sqrt v : ℂ)
def xFactor (odd : Bool) (v : ℝ) : ℂ :=
  if odd then -Complex.I*(v:ℂ)/2 else Complex.I*(v:ℂ)/2
def yFactor (odd : Bool) (v : ℝ) : ℂ :=
  if odd then 5*(v:ℂ)/2 else 3*(v:ℂ)/2

def normalizedJet (odd : Bool) (F : ℕ → ℕ → Plane → ℂ) (u v : ℝ) : ℂ :=
  normalFactor odd v * F 0 0 (u,v)

lemma weight_formula (odd : Bool) (F : ℕ → ℕ → Plane → ℂ)
    (hF : ∀ j k p, 0 < p.2 → HasFDerivAt (F j k) (gradient (F (j+1) k p) (F j (k+1) p)) p)
    (u v : ℝ) (hv : 0 < v) :
    weightLap (weight odd) (normalizedJet odd F) u v = normalFactor odd v *
      (-(v:ℂ)^2*(F 2 0 (u,v)+F 0 2 (u,v)) + xFactor odd v*F 1 0 (u,v) - yFactor odd v*F 0 1 (u,v)) := by
  cases odd
  · exact TernaryThetaCosetTauDifferential.weight_formula F hF u v hv
  · change weightLap (-1/2) (TernaryThetaRamifiedOddTauDifferential.normalizedJet F) u v =
      OddSqrtProductDifferential.value v * (-(v:ℂ)^2*(F 2 0 (u,v)+F 0 2 (u,v)) +
        (-Complex.I*(v:ℂ)/2)*F 1 0 (u,v) - (5*(v:ℂ)/2)*F 0 1 (u,v))
    rw [TernaryThetaRamifiedOddTauDifferential.weight_formula F hF u v hv]
    ring

lemma scalar_kernel_eq (z : ℍ) (w : Fin 3 → ℝ) (u v : ℝ) :
    TernaryThetaSummandDifferential.kernel (2*Real.pi) z.re z.im u v w =
      (Real.sqrt v : ℂ)*scalarTerm z u v w := by
  unfold TernaryThetaSummandDifferential.kernel scalarTerm uFactor vFactor
  rw [TernaryThetaMajorantDifferential.R_eq_majorant]
  congr 2
  push_cast
  ring

lemma normalizedJet_eq_summand (odd : Bool) (M R : ℕ) (r : Residues M R)
    (z : ℍ) (w : Fin 3 → ℤ) :
    normalizedJet odd (jet odd M R r (halfSource z) w) =
      fun u v => summand odd M R r w z.re z.im u v := by
  funext u v
  cases odd
  · simp only [normalizedJet,normalFactor,jet,coefficient,summand,Bool.false_eq_true,↓reduceIte,
      pow_zero,one_mul,scalar_kernel_eq,physicalPoint,scalarTerm_dilate]
  · simp only [normalizedJet,normalFactor,jet,coefficient,summand,↓reduceIte,pow_zero,one_mul,
      TernaryThetaOddSummandDifferential.kernel,scalar_kernel_eq,OddSqrtProductDifferential.value,
      TernaryThetaNegativeDifferential.N_eq_negative,physicalPoint,negative_dilate,scalarTerm_dilate]
    ring

lemma normalizedJet_eq_normalized (odd : Bool) (M R : ℕ) (r : Residues M R) (z τ : ℍ) :
    normalizedJet odd (PlaneJetSeries.sumJet (jet odd M R r (halfSource z))) τ.re τ.im =
      normalized odd M R r z τ := by
  cases odd
  · rw [normalizedJet,normalFactor,normalized]
    simp only [Bool.false_eq_true,↓reduceIte]
    rw [←even_raw_eq]
    rfl
  · rw [normalizedJet,normalFactor,normalized]
    simp only [↓reduceIte]
    rw [←odd_raw_eq,OddSqrtProductDifferential.value_eq_rpow τ.im_pos]
    rfl

lemma summable_jet (odd : Bool) (M R : ℕ) [NeZero M] [NeZero R]
    (r : Residues M R) (z τ : ℍ) (j k : ℕ) :
    Summable (fun w => jet odd M R r (halfSource z) w j k (τ.re,τ.im)) :=
  (PlaneJetSeries.summable_norm (bandBounds odd M R r (halfSource z)) j k τ.im_pos).of_norm

lemma summand_weight_formula (odd : Bool) (M R : ℕ) (r : Residues M R) (z τ : ℍ)
    (w : Fin 3 → ℤ) :
    weightLap (weight odd) (fun u v => summand odd M R r w z.re z.im u v) τ.re τ.im =
      normalFactor odd τ.im * (-(τ.im:ℂ)^2*
        (jet odd M R r (halfSource z) w 2 0 (τ.re,τ.im)+jet odd M R r (halfSource z) w 0 2 (τ.re,τ.im)) +
        xFactor odd τ.im*jet odd M R r (halfSource z) w 1 0 (τ.re,τ.im) -
        yFactor odd τ.im*jet odd M R r (halfSource z) w 0 1 (τ.re,τ.im)) := by
  rw [←normalizedJet_eq_summand]
  exact weight_formula odd _ (hasMixedDerivatives odd M R r (halfSource z) w) τ.re τ.im τ.im_pos

lemma weightLap_eq_tsum (odd : Bool) (M R : ℕ) [NeZero M] [NeZero R]
    (r : Residues M R) (z τ : ℍ) :
    weightLap (weight odd) (normalizedJet odd (PlaneJetSeries.sumJet (jet odd M R r (halfSource z)))) τ.re τ.im =
      ∑' w, weightLap (weight odd) (fun u v => summand odd M R r w z.re z.im u v) τ.re τ.im := by
  rw [weight_formula odd _ (sumJet_derivatives odd M R r (halfSource z)) τ.re τ.im τ.im_pos]
  simp_rw [summand_weight_formula]
  rw [tsum_mul_left]
  congr 1
  have h20 := summable_jet odd M R r z τ 2 0
  have h02 := summable_jet odd M R r z τ 0 2
  have h10 := summable_jet odd M R r z τ 1 0
  have h01 := summable_jet odd M R r z τ 0 1
  rw [(((h20.add h02).mul_left _).add (h10.mul_left _)).tsum_sub (h01.mul_left _),
    ((h20.add h02).mul_left _).tsum_add (h10.mul_left _),tsum_mul_left,tsum_mul_left,
    tsum_mul_left,h20.tsum_add h02]
  rfl

lemma summable_weight (odd : Bool) (M R : ℕ) [NeZero M] [NeZero R]
    (r : Residues M R) (z τ : ℍ) :
    Summable (fun w => weightLap (weight odd) (fun u v => summand odd M R r w z.re z.im u v) τ.re τ.im) := by
  simp_rw [summand_weight_formula]
  exact (((((summable_jet odd M R r z τ 2 0).add
    (summable_jet odd M R r z τ 0 2)).mul_left _).add
      ((summable_jet odd M R r z τ 1 0).mul_left _)).sub
        ((summable_jet odd M R r z τ 0 1).mul_left _)).mul_left _

end DirichletWeylBound.TernaryThetaHalfTauDifferential
