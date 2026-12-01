module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineEvenGaussian
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRamifiedEvenFiberPeriods

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaAffineEvenFiberPeriods
open UpperHalfPlane Complex MeasureTheory Set
open TernaryThetaAffineEvenGaussian TernaryThetaPrincipalDomain TernaryThetaEffectiveOrbits
open TernaryThetaDomainPairing (AllCuspDecay)
variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (hF : Continuous F) (hd : AllCuspDecay F)

def vectorPeriod (v : ℝ) (w : Fin 3→ℤ) : ℂ := ∫z in domain (q*q),star (F z)*gaussian χ v w z

omit [NeZero q] in
lemma norm_pairing_le (v : ℝ) (w : Fin 3→ℤ) (z : ℍ) :
    ‖star (F z)*gaussian χ v w z‖≤‖star (F z)*TernaryThetaRamifiedEvenCoefficient.gaussian χ v w z‖ := by
  simp only [norm_mul,norm_star]
  exact mul_le_mul_of_nonneg_left (norm_gaussian_le χ v w z) (norm_nonneg _)

include hF hd in
lemma integrable_vector (v : ℝ) (hv : 0<v) (w : Fin 3→ℤ) :
    Integrable (fun z=>star (F z)*gaussian χ v w z) (volume.restrict (domain (q*q))) :=
  (TernaryThetaRamifiedEvenFiberPeriods.integrable_vector χ F hF hd v hv w).norm.mono'
    (hF.star.mul (continuous_gaussian χ v hv w)).aestronglyMeasurable
    (ae_of_all _ (norm_pairing_le χ F v w))

include hF hd in
lemma summable_integral_norm (v : ℝ) (hv : 0<v) :
    Summable (fun w=>∫z in domain (q*q),‖star (F z)*gaussian χ v w z‖) := by
  have hs := TernaryThetaRamifiedEvenFiberPeriods.summable_integral_norm χ F hF hd v hv
  apply hs.of_nonneg_of_le (fun _=>integral_nonneg (fun _=>norm_nonneg _))
  intro w
  exact integral_mono_ae (integrable_vector χ F hF hd v hv w).norm
    (TernaryThetaRamifiedEvenFiberPeriods.integrable_vector χ F hF hd v hv w).norm
    (ae_of_all _ (norm_pairing_le χ F v w))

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

end DirichletWeylBound.TernaryThetaAffineEvenFiberPeriods
