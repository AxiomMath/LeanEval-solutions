module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaHalfIntegralJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRectangularVectorGap

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaCenteredJets
open UpperHalfPlane Complex MeasureTheory Set
open TernaryThetaRectangularDiscriminant TernaryThetaRectangularVectorKernel
open TernaryThetaRectangularTauJets TernaryThetaSelectedDilation TernaryThetaPartialDerivatives
open TernaryThetaPrincipalDomain TernaryThetaDomainPairing

variable (odd : Bool) (M R : ℕ) [NeZero M] [NeZero R] (r : Residues M R)

/-- Remove exactly the literal zero vector, retaining every nonzero isotropic vector. -/
def term (z : ℍ) (w : Fin 3 → ℤ) (j k : ℕ) (p : ℝ × ℝ) : ℂ :=
  if point M R r w = 0 then 0 else jet odd M R r (halfSource z) w j k p

def sum (z : ℍ) (j k : ℕ) (p : ℝ × ℝ) : ℂ := ∑' w, term odd M R r z w j k p

omit [NeZero M] [NeZero R] in
lemma norm_term_le (z : ℍ) (w : Fin 3 → ℤ) (j k : ℕ) (p : ℝ × ℝ) :
    ‖term odd M R r z w j k p‖ ≤ ‖jet odd M R r (halfSource z) w j k p‖ := by
  unfold term
  split_ifs <;> simp

lemma summable (z : ℍ) (j k : ℕ) {p : ℝ × ℝ} (hp : 0 < p.2) :
    Summable (fun w => term odd M R r z w j k p) := by
  exact Summable.of_norm_bounded (PlaneJetSeries.summable_norm
    (bandBounds odd M R r (halfSource z)) j k hp) (fun w => norm_term_le odd M R r z w j k p)

/-- A literal source-independent zero-vector sum; no arithmetic classification of zero cosets is assumed. -/
def zeroPart (j k : ℕ) (p : ℝ × ℝ) : ℂ :=
  ∑' w, (jet odd M R r (halfSource UpperHalfPlane.I) w j k p - term odd M R r UpperHalfPlane.I w j k p)

omit [NeZero M] [NeZero R] in
lemma zero_term_independent (z : ℍ) (w : Fin 3 → ℤ) (j k : ℕ) (p : ℝ × ℝ) :
    jet odd M R r (halfSource z) w j k p - term odd M R r z w j k p =
      jet odd M R r (halfSource UpperHalfPlane.I) w j k p - term odd M R r UpperHalfPlane.I w j k p := by
  by_cases hw : point M R r w = 0
  · simp only [term,hw,↓reduceIte,sub_zero,jet]
    have hm (t : ℍ) : TernaryThetaMajorant.majorant t 0 = 0 :=
      (TernaryThetaMajorant.zero_iff t 0).mpr rfl
    simp [coefficient,TernaryThetaOddSchwartz.negative,TernaryThetaMajorant.conjugate_zero,
      TernaryThetaOddSchwartz.negativeBase,hm,vFactor,scalarTerm]
  · simp only [term,hw,↓reduceIte,sub_self]

lemma sum_eq (z : ℍ) (j k : ℕ) {p : ℝ × ℝ} (hp : 0 < p.2) :
    sum odd M R r z j k p = PlaneJetSeries.sumJet (jet odd M R r (halfSource z)) j k p - zeroPart odd M R r j k p := by
  have hs := PlaneJetSeries.summable_norm (bandBounds odd M R r (halfSource z)) j k hp
  have ht := summable odd M R r z j k hp
  have he : zeroPart odd M R r j k p =
      PlaneJetSeries.sumJet (jet odd M R r (halfSource z)) j k p - sum odd M R r z j k p := by
    change zeroPart odd M R r j k p = (∑' w, jet odd M R r (halfSource z) w j k p) - ∑' w, term odd M R r z w j k p
    rw [←hs.of_norm.tsum_sub ht]
    exact tsum_congr (fun w => (zero_term_independent odd M R r z w j k p).symm)
  rw [he]
  ring

lemma measurable_sum (j k : ℕ) {p : ℝ × ℝ} (hp : 0 < p.2) :
    Measurable (fun z => sum odd M R r z j k p) := by
  simp_rw [sum_eq odd M R r _ j k hp]
  exact (TernaryThetaHalfJetEnvelope.measurable_sumJet odd M R r j k p).sub measurable_const

lemma integral_eq (D : ℕ) [NeZero D] (F : ℍ → ℂ) (hF : Continuous F) (hd : AllCuspDecay F)
    (hFi : IntegrableOn (fun z => star (F z)) (domain D)) (hmean : (∫ z in domain D, star (F z)) = 0)
    (j k : ℕ) {p : ℝ × ℝ} (hp : 0 < p.2) :
    (∫ z in domain D, star (F z)*sum odd M R r z j k p) =
      TernaryThetaHalfIntegralJets.integralJet odd D M R r F j k p := by
  simp_rw [sum_eq odd M R r _ j k hp,mul_sub]
  have hi := TernaryThetaHalfIntegralJets.integrable_integrand odd D M R r F hF hd j k hp
  change Integrable (fun z => star (F z)*PlaneJetSeries.sumJet (jet odd M R r (halfSource z)) j k p) _ at hi
  rw [integral_sub hi (hFi.mul_const (zeroPart odd M R r j k p)),integral_mul_const,hmean,zero_mul,sub_zero]
  rfl

end DirichletWeylBound.TernaryThetaCenteredJets
