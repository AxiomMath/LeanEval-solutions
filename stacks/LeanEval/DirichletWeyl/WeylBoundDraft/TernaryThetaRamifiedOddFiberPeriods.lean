module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRamifiedOddLiftCoefficient
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaFiberPeriods

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaRamifiedOddFiberPeriods
open UpperHalfPlane Complex MeasureTheory Set
open TernaryThetaRamifiedOddFinite TernaryThetaRamifiedOddBounds TernaryThetaRamifiedOddCoefficient
open TernaryThetaPrincipalDomain TernaryThetaEffectiveOrbits
open TernaryThetaKernelCoefficient (horizontal coefficient)
open TernaryThetaDomainPairing (AllCuspDecay)
variable {q : ℕ} [NeZero q]

lemma norm_gaussian_le (χ : DirichletCharacter ℂ q) (v : ℝ) (hv : 0<v) (w : Fin 3→ℤ) (z : ℍ) :
    ‖gaussian χ v w z‖≤(2*(1+1/(Real.pi*v)))*‖TernaryThetaFiberPeriods.gaussian (q*q) 0 (v/2) w z‖ := by
  have h := norm_le_even χ hv z (horizontal v hv 0) le_rfl w
  have hh : TernaryThetaOddVectorDecay.heightPoint (v/2) (by positivity)=horizontal (v/2) (by positivity) 0 := by
    apply UpperHalfPlane.ext
    apply Complex.ext <;> simp [TernaryThetaOddVectorDecay.heightPoint,horizontal]
  rw [gaussian_term χ v hv,TernaryThetaFiberPeriods.gaussian_term (q*q) 0 (v/2) (by positivity)]
  simpa only [show (horizontal v hv 0).im=v from rfl,hh] using h

variable (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (hF : Continuous F) (hd : AllCuspDecay F)

def vectorPeriod (v : ℝ) (w : Fin 3→ℤ) : ℂ := ∫z in domain (q*q),star (F z)*gaussian χ v w z

lemma norm_pairing_le (v : ℝ) (hv : 0<v) (w : Fin 3→ℤ) (z : ℍ) :
    ‖star (F z)*gaussian χ v w z‖≤(2*(1+1/(Real.pi*v)))*
      ‖star (F z)*TernaryThetaFiberPeriods.gaussian (q*q) 0 (v/2) w z‖ := by
  simp only [norm_mul,norm_star]
  calc
    _≤‖F z‖*((2*(1+1/(Real.pi*v)))*‖TernaryThetaFiberPeriods.gaussian (q*q) 0 (v/2) w z‖) :=
      mul_le_mul_of_nonneg_left (norm_gaussian_le χ v hv w z) (norm_nonneg _)
    _=_ := by ring

include hF hd in
lemma integrable_vector (v : ℝ) (hv : 0<v) (w : Fin 3→ℤ) :
    Integrable (fun z=>star (F z)*gaussian χ v w z) (volume.restrict (domain (q*q))) := by
  have h := (TernaryThetaFiberPeriods.integrable_vector (q*q) F hF 0 hd (v/2) (by positivity) w).norm.const_mul
    (2*(1+1/(Real.pi*v)))
  exact h.mono' (hF.star.mul (continuous_gaussian χ v hv w)).aestronglyMeasurable
    (ae_of_all _ (norm_pairing_le χ F v hv w))

include hF hd in
lemma summable_integral_norm (v : ℝ) (hv : 0<v) :
    Summable (fun w=>∫z in domain (q*q),‖star (F z)*gaussian χ v w z‖) := by
  have hs := (TernaryThetaFiberPeriods.hasSum_integral_norm (q*q) F hF 0 hd (v/2) (by positivity)).summable
  apply (hs.mul_left (2*(1+1/(Real.pi*v)))).of_nonneg_of_le (fun _=>integral_nonneg (fun _=>norm_nonneg _))
  intro w
  have h := integral_mono_ae (integrable_vector χ F hF hd v hv w).norm
    ((TernaryThetaFiberPeriods.integrable_vector (q*q) F hF 0 hd (v/2) (by positivity) w).norm.const_mul
      (2*(1+1/(Real.pi*v)))) (ae_of_all _ (norm_pairing_le χ F v hv w))
  simpa only [integral_const_mul] using h

include hF hd in
lemma summable_vectorPeriod (v : ℝ) (hv : 0<v) : Summable (vectorPeriod χ F v) :=
  (summable_integral_norm χ F hF hd v hv).of_norm_bounded (fun _=>norm_integral_le_integral_norm _)

include hF hd in
lemma fiber_period (n : ℤ) (v : ℝ) (hv : 0<v) :
    (∫z in domain (q*q),star (F z)*fiberSum χ n z v)=
      ∑'w : Fiber (q*q) 0 n,vectorPeriod χ F v w := by
  have hi := fun w : Fiber (q*q) 0 n=>integrable_vector χ F hF hd v hv w
  have hs := (summable_integral_norm χ F hF hd v hv).subtype (fun w=>TernaryThetaFrequency.index (q*q) 0 w=n)
  have he := MeasureTheory.integral_tsum_of_summable_integral_norm hi hs
  have hsum (z : ℍ) : (∑'w : Fiber (q*q) 0 n,star (F z)*gaussian χ v w z)=star (F z)*fiberSum χ n z v := by
    rw [tsum_mul_left]
    congr 1
    convert! tsum_subtype {w | TernaryThetaFrequency.index (q*q) 0 w=n} (fun w=>gaussian χ v w z) using 1
    simp only [Set.indicator,fiberSum,Set.mem_ofPred_eq]
  simp_rw [hsum] at he
  exact he.symm

include hF hd in
lemma coefficient_period (n : ℤ) (v : ℝ) (hv : 0<v) :
    coefficient (q*q) 0 n (TernaryThetaRamifiedOddLift.lift χ F) v hv=
      (coveringDegree (q*q):ℂ)⁻¹*((v^(3/2:ℝ):ℝ):ℂ)*∑'w : Fiber (q*q) 0 n,vectorPeriod χ F v w := by
  rw [TernaryThetaRamifiedOddLiftCoefficient.coefficient_lift χ F hF hd n v hv,fiber_period χ F hF hd n v hv]

end DirichletWeylBound.TernaryThetaRamifiedOddFiberPeriods
