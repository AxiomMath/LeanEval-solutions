module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaFrequency
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaJetEnvelope
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaKernelCoefficient
open UpperHalfPlane Complex MeasureTheory Set
open TernaryThetaDiscriminant TernaryThetaCosetKernel TernaryThetaCosetTranslation
open TernaryThetaPartialDerivatives TernaryThetaFrequency

def horizontal (v : ℝ) (hv : 0 < v) (x : ℝ) : ℍ := ⟨⟨x,v⟩,hv⟩

lemma continuous_horizontal (v : ℝ) (hv : 0 < v) : Continuous (horizontal v hv) := by
  exact (Complex.equivRealProdCLM.symm.continuous.comp
    (continuous_id.prodMk continuous_const)).upperHalfPlaneMk _

/-- Unit-interval Fourier coefficient, retaining the coset-dependent shifted frequency. -/
def coefficient (N : ℕ) (r : Residues N) (n : ℤ) (F : ℍ → ℂ) (v : ℝ) (hv : 0 < v) : ℂ :=
  ∫ x in Ioc (0:ℝ) 1, e (-frequency N r n*x) * F (horizontal v hv x)

/-- Actual selected quadratic-fiber Gaussian; no orbit, including an isotropic orbit, is deleted. -/
def fiberSum (N : ℕ) (r : Residues N) (n : ℤ) (z : ℍ) (v : ℝ) : ℂ :=
  ∑' w : Fin 3 → ℤ, if index N r w=n then
    (Real.exp (-(2*Real.pi*v)*TernaryThetaMajorant.majorant z (point N r w)):ℂ) else 0

lemma summand_norm (N : ℕ) (r : Residues N) (n : ℤ) (z : ℍ) (v : ℝ) (hv : 0 < v)
    (w : Fin 3 → ℤ) (x : ℝ) :
    ‖e (-frequency N r n*x)*term N r z (horizontal v hv x) w‖ =
      ‖term N r z (horizontal v hv 0) w‖ := by
  rw [norm_mul,norm_e,one_mul,norm_term,norm_term]
  rfl

lemma continuous_summand (N : ℕ) (r : Residues N) (n : ℤ) (z : ℍ) (v : ℝ) (hv : 0 < v)
    (w : Fin 3 → ℤ) : Continuous (fun x => e (-frequency N r n*x)*term N r z (horizontal v hv x) w) := by
  exact (continuous_e.comp (continuous_const.mul continuous_id)).mul
    ((TernaryThetaCosetRegularity.continuous_term N r w).comp
      (continuous_const.prodMk (continuous_horizontal v hv)))

lemma raw_coefficient (N : ℕ) [NeZero N] (r : Residues N) (n : ℤ) (z : ℍ)
    (v : ℝ) (hv : 0 < v) :
    coefficient N r n (raw N r z) v hv = fiberSum N r n z v := by
  have hs := TernaryThetaCosetKernel.summable_norm N r z (horizontal v hv 0)
  have h := MeasureTheory.hasSum_integral_of_dominated_convergence
    (μ:=volume.restrict (Ioc (0:ℝ) 1))
    (F:=fun w x => e (-frequency N r n*x)*term N r z (horizontal v hv x) w)
    (f:=fun x => e (-frequency N r n*x)*raw N r z (horizontal v hv x))
    (fun w _ => ‖term N r z (horizontal v hv 0) w‖)
    (fun w => (continuous_summand N r n z v hv w).aestronglyMeasurable)
    (fun w => ae_of_all _ (fun x => (summand_norm N r n z v hv w x).le))
    (ae_of_all _ (fun _ => hs)) (integrableOn_const (by simp))
    (ae_of_all _ (fun x => (TernaryThetaCosetKernel.summable N r z (horizontal v hv x)).hasSum.mul_left _))
  have hcoef (w : Fin 3 → ℤ) :
      (∫ x in Ioc (0:ℝ) 1, e (-frequency N r n*x)*term N r z (horizontal v hv x) w) =
      if index N r w=n then (Real.exp (-(2*Real.pi*v)*TernaryThetaMajorant.majorant z (point N r w)):ℂ) else 0 := by
    rw [←intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact summand_coefficient N r n z v w
  exact h.tsum_eq.symm.trans (tsum_congr hcoef)

lemma normalized_coefficient (N : ℕ) [NeZero N] (r : Residues N) (n : ℤ) (z : ℍ)
    (v : ℝ) (hv : 0 < v) :
    coefficient N r n (normalized N r z) v hv = (Real.sqrt v:ℂ)*fiberSum N r n z v := by
  unfold coefficient normalized
  change (∫ x in Ioc (0:ℝ) 1, e (-frequency N r n*x)*((Real.sqrt v:ℂ)*raw N r z (horizontal v hv x))) = _
  simp_rw [mul_left_comm (e _) (Real.sqrt v:ℂ)]
  rw [integral_const_mul]
  congr 1
  exact raw_coefficient N r n z v hv

end DirichletWeylBound.TernaryThetaKernelCoefficient
