module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaLiftCoefficient
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaEffectiveOrbits

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaFiberPeriods
open UpperHalfPlane Complex MeasureTheory Set Filter
open TernaryThetaDiscriminant TernaryThetaCosetKernel TernaryThetaCosetTranslation
open TernaryThetaFrequency TernaryThetaKernelCoefficient TernaryThetaPrincipalDomain
open TernaryThetaCuspPairing TernaryThetaDomainPairing TernaryThetaEffectiveOrbits

/-- The exact positive-height Gaussian on one original coset point. -/
def gaussian (N : ℕ) (r : Residues N) (v : ℝ) (w : Fin 3 → ℤ) (z : ℍ) : ℂ :=
  (Real.exp (-(2*Real.pi*v)*TernaryThetaMajorant.majorant z (point N r w)):ℂ)

lemma gaussian_term (N : ℕ) (r : Residues N) (v : ℝ) (hv : 0 < v) (w : Fin 3 → ℤ) (z : ℍ) :
    gaussian N r v w z = term N r z (horizontal v hv 0) w := by
  rw [term,TernaryThetaFrequency.scalar_factor]
  simp [horizontal,gaussian,e]

lemma continuous_gaussian (N : ℕ) (r : Residues N) (v : ℝ) (w : Fin 3 → ℤ) :
    Continuous (gaussian N r v w) := by
  exact Complex.continuous_ofReal.comp ((continuous_const.mul
    (TernaryThetaCoercivity.continuous_majorant.comp
      (f:=fun z : ℍ => (z,point N r w)) (continuous_id.prodMk continuous_const))).rexp)

variable (N : ℕ) [NeZero N] (F : ℍ → ℂ) (hF : Continuous F) (r : Residues N)
  (hd : AllCuspDecay F)

/-- Literal one-vector Gaussian period on the original effective principal domain. -/
def vectorPeriod (v : ℝ) (w : Fin 3 → ℤ) : ℂ :=
  ∫ z in domain N, star (F z)*gaussian N r v w z

include hF hd in
lemma integrable_raw_pairing (v : ℝ) (hv : 0 < v) :
    Integrable (fun z => star (F z)*raw N r z (horizontal v hv 0)) (volume.restrict (domain N)) := by
  have hi := integrable_pairing N F hF r hd (horizontal v hv 0)
  have hs : (Real.sqrt v:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hv).ne'
  convert! hi.const_mul (Real.sqrt v:ℂ)⁻¹ using 1
  funext z
  dsimp [pairing,normalized,horizontal]
  field_simp

lemma sum_norm_pairing (v : ℝ) (hv : 0 < v) (z : ℍ) :
    (∑' w, ‖star (F z)*gaussian N r v w z‖) =
      ‖star (F z)*raw N r z (horizontal v hv 0)‖ := by
  simp_rw [gaussian_term N r v hv,norm_mul]
  rw [tsum_mul_left,TernaryThetaJetEnvelope.norm_raw_pure N r z _ rfl]

lemma summable_norm_pairing (v : ℝ) (hv : 0 < v) (z : ℍ) :
    Summable (fun w => ‖star (F z)*gaussian N r v w z‖) := by
  simp_rw [gaussian_term N r v hv,norm_mul]
  exact (TernaryThetaCosetKernel.summable_norm N r z _).mul_left _

include hF hd in
lemma hasSum_integral_norm (v : ℝ) (hv : 0 < v) :
    HasSum (fun w => ∫ z in domain N, ‖star (F z)*gaussian N r v w z‖)
      (∫ z in domain N, ‖star (F z)*raw N r z (horizontal v hv 0)‖) := by
  apply MeasureTheory.hasSum_integral_of_dominated_convergence
    (fun w z => ‖star (F z)*gaussian N r v w z‖)
  · intro w
    exact (hF.star.mul (continuous_gaussian N r v w)).norm.aestronglyMeasurable
  · intro w
    exact ae_of_all _ (fun z => by rw [Real.norm_of_nonneg (norm_nonneg _)])
  · exact ae_of_all _ (summable_norm_pairing N F r v hv)
  · simpa only [sum_norm_pairing N F r v hv] using (integrable_raw_pairing N F hF r hd v hv).norm
  · exact ae_of_all _ (fun z => (sum_norm_pairing N F r v hv z) ▸ (summable_norm_pairing N F r v hv z).hasSum)

include hF hd in
lemma integrable_vector (v : ℝ) (hv : 0 < v) (w : Fin 3 → ℤ) :
    Integrable (fun z => star (F z)*gaussian N r v w z) (volume.restrict (domain N)) := by
  apply (integrable_raw_pairing N F hF r hd v hv).norm.mono'
    (hF.star.mul (continuous_gaussian N r v w)).aestronglyMeasurable
  exact ae_of_all _ (fun z => (sum_norm_pairing N F r v hv z) ▸
    (summable_norm_pairing N F r v hv z).le_tsum w (fun _ _ => norm_nonneg _))

include hF hd in
lemma summable_vectorPeriod (v : ℝ) (hv : 0 < v) : Summable (vectorPeriod N F r v) :=
  (hasSum_integral_norm N F hF r hd v hv).summable.of_norm_bounded
    (fun _ => norm_integral_le_integral_norm _)

include hF hd in
lemma fiber_period (n : ℤ) (v : ℝ) (hv : 0 < v) :
    (∫ z in domain N, star (F z)*fiberSum N r n z v) =
      ∑' w : TernaryThetaEffectiveOrbits.Fiber N r n, vectorPeriod N F r v w := by
  have hi := fun w : TernaryThetaEffectiveOrbits.Fiber N r n => integrable_vector N F hF r hd v hv w
  have hs := (hasSum_integral_norm N F hF r hd v hv).summable.subtype (fun w => index N r w=n)
  have he := MeasureTheory.integral_tsum_of_summable_integral_norm hi hs
  have hsum (z : ℍ) : (∑' w : TernaryThetaEffectiveOrbits.Fiber N r n,
      star (F z)*gaussian N r v w z) = star (F z)*fiberSum N r n z v := by
    rw [tsum_mul_left]
    congr 1
    convert! tsum_subtype {w | index N r w=n} (fun w => gaussian N r v w z) using 1
    simp only [Set.indicator,fiberSum,gaussian,Set.mem_ofPred_eq]
    apply tsum_congr
    intro w
    split_ifs <;> rfl
  simp_rw [hsum] at he
  exact he.symm

include hF hd in
lemma coefficient_period (n : ℤ) (v : ℝ) (hv : 0 < v) :
    coefficient N r n (TernaryThetaLift.lift N F r) v hv =
      (coveringDegree N:ℂ)⁻¹*(Real.sqrt v:ℂ)*
        ∑' w : TernaryThetaEffectiveOrbits.Fiber N r n, vectorPeriod N F r v w := by
  rw [TernaryThetaLiftCoefficient.coefficient_lift N F hF r hd n v hv,fiber_period N F hF r hd n v hv]

end DirichletWeylBound.TernaryThetaFiberPeriods
