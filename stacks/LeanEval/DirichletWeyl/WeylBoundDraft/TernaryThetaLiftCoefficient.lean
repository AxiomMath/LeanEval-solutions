module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaKernelCoefficient
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaLift
public import Mathlib.MeasureTheory.Integral.Prod

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaLiftCoefficient
open UpperHalfPlane Complex MeasureTheory Set
open TernaryThetaDiscriminant TernaryThetaCosetKernel TernaryThetaCosetTranslation
open TernaryThetaFrequency TernaryThetaKernelCoefficient TernaryThetaPrincipalDomain
open TernaryThetaCuspPairing TernaryThetaDomainPairing

lemma norm_raw_horizontal (N : ℕ) [NeZero N] (r : Residues N) (z : ℍ)
    (v : ℝ) (hv : 0 < v) (x : ℝ) :
    ‖raw N r z (horizontal v hv x)‖ ≤ ‖raw N r z (horizontal v hv 0)‖ := by
  calc
    _ ≤ ∑' w, ‖term N r z (horizontal v hv x) w‖ := norm_tsum_le_tsum_norm (TernaryThetaCosetKernel.summable_norm N r z _)
    _ = ∑' w, ‖term N r z (horizontal v hv 0) w‖ := by
      apply tsum_congr
      intro w
      rw [norm_term,norm_term]
      rfl
    _ = _ := TernaryThetaJetEnvelope.norm_raw_pure N r z _ rfl

lemma norm_normalized_horizontal (N : ℕ) [NeZero N] (r : Residues N) (z : ℍ)
    (v : ℝ) (hv : 0 < v) (x : ℝ) :
    ‖normalized N r z (horizontal v hv x)‖ ≤ ‖normalized N r z (horizontal v hv 0)‖ := by
  simp only [normalized,norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_raw_horizontal N r z v hv x) (norm_nonneg _)

variable (N : ℕ) [NeZero N] (F : ℍ → ℂ) (hF : Continuous F) (r : Residues N)
  (hd : AllCuspDecay F)

include hF hd in
lemma integrable_product (n : ℤ) (v : ℝ) (hv : 0 < v) :
    Integrable (fun p : ℝ × ℍ => e (-frequency N r n*p.1)*pairing N F r p.2 (horizontal v hv p.1))
      ((volume.restrict (Ioc (0:ℝ) 1)).prod (volume.restrict (domain N))) := by
  have hc : Continuous (fun p : ℝ × ℍ => e (-frequency N r n*p.1)*pairing N F r p.2 (horizontal v hv p.1)) :=
    (continuous_e.comp (continuous_const.mul continuous_fst)).mul
      ((continuous_pairing N F hF r).comp (continuous_snd.prodMk ((continuous_horizontal v hv).comp continuous_fst)))
  have hi := (integrable_pairing N F hF r hd (horizontal v hv 0)).norm.comp_snd
    (volume.restrict (Ioc (0:ℝ) 1))
  exact hi.mono' hc.aestronglyMeasurable (ae_of_all _ (fun p => by
    rw [norm_mul,norm_e,one_mul,norm_pairing,norm_pairing]
    exact mul_le_mul_of_nonneg_left (norm_normalized_horizontal N r p.2 v hv p.1) (norm_nonneg _)))

include hF hd in
/-- Literal Fourier coefficient of the principal-domain theta lift as a genuine
quadratic-fiber period, with exact sqrt(v) and reciprocal effective degree. -/
lemma coefficient_lift (n : ℤ) (v : ℝ) (hv : 0 < v) :
    coefficient N r n (TernaryThetaLift.lift N F r) v hv =
      (coveringDegree N:ℂ)⁻¹*(Real.sqrt v:ℂ)*
        ∫ z in domain N, star (F z)*fiberSum N r n z v := by
  unfold coefficient TernaryThetaLift.lift TernaryThetaDomainPairing.integral
  have he0 : (fun x => e (-frequency N r n*x)*((coveringDegree N:ℂ)⁻¹*
      ∫ z in domain N, pairing N F r z (horizontal v hv x))) =
      fun x => (coveringDegree N:ℂ)⁻¹ * ∫ z in domain N,
        e (-frequency N r n*x)*pairing N F r z (horizontal v hv x) := by
    funext x
    rw [integral_const_mul]
    ring
  rw [he0,integral_const_mul]
  rw [integral_integral_swap (integrable_product N F hF r hd n v hv)]
  have he (z : ℍ) :
      (∫ x in Ioc (0:ℝ) 1, e (-frequency N r n*x)*pairing N F r z (horizontal v hv x)) =
      (Real.sqrt v:ℂ)*(star (F z)*fiberSum N r n z v) := by
    unfold pairing
    simp_rw [mul_left_comm (e _) (star (F z))]
    rw [integral_const_mul]
    change star (F z)*coefficient N r n (normalized N r z) v hv = _
    rw [normalized_coefficient]
    ring
  simp_rw [he]
  rw [integral_const_mul]
  ring

include hF hd in
lemma integrable_fiber_pairing (n : ℤ) (v : ℝ) (hv : 0 < v) :
    Integrable (fun z => star (F z)*fiberSum N r n z v) (volume.restrict (domain N)) := by
  have hi := (integrable_product N F hF r hd n v hv).integral_prod_right
  have he (z : ℍ) :
      (∫ x in Ioc (0:ℝ) 1, e (-frequency N r n*x)*pairing N F r z (horizontal v hv x)) =
      (Real.sqrt v:ℂ)*(star (F z)*fiberSum N r n z v) := by
    unfold pairing
    simp_rw [mul_left_comm (e _) (star (F z))]
    rw [integral_const_mul]
    change star (F z)*coefficient N r n (normalized N r z) v hv = _
    rw [normalized_coefficient]
    ring
  simp_rw [he] at hi
  have hs : (Real.sqrt v:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hv).ne'
  convert! hi.const_mul (Real.sqrt v:ℂ)⁻¹ using 1
  funext z
  rw [←mul_assoc,inv_mul_cancel₀ hs,one_mul]

end DirichletWeylBound.TernaryThetaLiftCoefficient
