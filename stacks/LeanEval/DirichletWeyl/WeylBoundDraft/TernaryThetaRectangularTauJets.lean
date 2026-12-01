module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCosetTauRegularity
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRectangularEvenRegularity
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddPolynomialEnvelope
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddGaussianBound

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaRectangularTauJets
open UpperHalfPlane Complex Set EisensteinSpatialKernel
open TernaryThetaRectangularDiscriminant TernaryThetaRectangularVectorKernel
open TernaryThetaPartialDerivatives TernaryThetaMajorant
open scoped ContDiff

/-- The even scalar and odd linear Schwartz coefficients on the same actual lattice. -/
def coefficient (odd : Bool) (z : ℍ) (w : Fin 3 → ℝ) : ℂ :=
  if odd then (TernaryThetaOddSchwartz.negative z w : ℂ) else 1

lemma coefficient_bound (odd : Bool) (z : ℍ) (w : Fin 3 → ℝ) :
    ‖coefficient odd z w‖ ≤ 2*(1+majorant z w) := by
  cases odd
  · simp only [coefficient, Bool.false_eq_true, ↓reduceIte, norm_one]
    linarith [nonneg z w]
  · simpa [coefficient, Complex.norm_real, Real.norm_eq_abs] using
      TernaryThetaOddGaussianBound.negative_le z w

def jet (odd : Bool) (M R : ℕ) (r : Residues M R) (z : ℍ)
    (w : Fin 3 → ℤ) (j k : ℕ) (p : ℝ × ℝ) : ℂ :=
  coefficient odd z (point M R r w) *
    (vFactor z (point M R r w)^k * uFactor (point M R r w)^j *
      scalarTerm z p.1 p.2 (point M R r w))

lemma hasMixedDerivatives (odd : Bool) (M R : ℕ) (r : Residues M R) (z : ℍ) :
    PlaneJetSeries.HasMixedDerivatives (jet odd M R r z) := by
  intro w j k p _
  have h := (TernaryThetaCosetTauRegularity.scalar_gradient z (point M R r w) p).const_mul
    (coefficient odd z (point M R r w) *
      (vFactor z (point M R r w)^k * uFactor (point M R r w)^j))
  refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun a => ?_)
  · apply ContinuousLinearMap.ext
    intro a
    simp only [jet, gradient_apply, smul_apply, smul_eq_mul, pow_succ]
    ring
  · simp only [jet]
    ring

/-- Every true mixed jet is uniformly dominated by a lower-height actual even Gaussian. -/
lemma pointwise_bound (odd : Bool) (M R : ℕ) (r : Residues M R)
    {δ : ℝ} (hδ : 0 < δ) (j k : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ τ : ℍ, τ.re = 0 ∧ ∀ z : ℍ, ∀ p : ℝ × ℝ, δ ≤ p.2 →
      ∀ w : Fin 3 → ℤ, ‖jet odd M R r z w j k p‖ ≤
        D * ‖TernaryThetaRectangularEvenKernel.term M R r z τ w‖ := by
  let τ : ℍ := ⟨(⟨0,δ/2⟩:ℂ), by dsimp; positivity⟩
  let D := 2*(2*Real.pi)^(k+j)*(Real.exp (Real.pi*δ)*((k+j+1).factorial:ℝ)/(Real.pi*δ)^(k+j+1))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨D,hD,τ,rfl,?_⟩
  intro z p hp w
  let A := majorant z (point M R r w)
  have hA : 0 ≤ A := nonneg _ _
  have hn : ‖coefficient odd z (point M R r w)‖ ≤ 2*(1+A) := coefficient_bound odd z _
  have hu : ‖uFactor (point M R r w)‖ ≤ (2*Real.pi)*(1+A) :=
    (norm_uFactor_le z _).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hv : ‖vFactor z (point M R r w)‖ ≤ (2*Real.pi)*(1+A) := by
    rw [norm_vFactor]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have he : Real.exp (-(2*Real.pi*p.2)*A) ≤
      Real.exp (-(Real.pi*δ)*A)*Real.exp (-(Real.pi*δ)*A) := by
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [Real.pi_pos, mul_nonneg (sub_nonneg.mpr hp) hA]
  have hpol := TernaryThetaOddPolynomialEnvelope.one_add_exp_bound
    (by positivity : 0 < Real.pi*δ) hA (k+j+1)
  simp only [jet,norm_mul,norm_pow,TernaryThetaCosetTauRegularity.norm_scalarTerm]
  calc
    _ ≤ (2*(1+A))*((((2*Real.pi)*(1+A))^k*((2*Real.pi)*(1+A))^j)*
        Real.exp (-(2*Real.pi*p.2)*A)) := by
      exact mul_le_mul hn (mul_le_mul (mul_le_mul
        (pow_le_pow_left₀ (norm_nonneg _) hv k) (pow_le_pow_left₀ (norm_nonneg _) hu j)
          (by positivity) (by positivity)) le_rfl (by positivity) (by positivity))
          (by positivity) (by positivity)
    _ ≤ (2*(1+A))*((((2*Real.pi)*(1+A))^k*((2*Real.pi)*(1+A))^j)*
        (Real.exp (-(Real.pi*δ)*A)*Real.exp (-(Real.pi*δ)*A))) := by gcongr
    _ = (2*(2*Real.pi)^(k+j))*((1+A)^(k+j+1)*Real.exp (-(Real.pi*δ)*A))*
        Real.exp (-(Real.pi*δ)*A) := by
      rw [←pow_add,mul_pow,pow_succ]
      ring
    _ ≤ D * ‖TernaryThetaRectangularEvenKernel.term M R r z τ w‖ := by
      rw [TernaryThetaRectangularEvenRegularity.norm_term]
      have ht : -(2*Real.pi*τ.im)*majorant z (point M R r w) = -(Real.pi*δ)*A := by
        dsimp [τ,A]; ring
      rw [ht]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpol (by positivity)) (Real.exp_pos _).le

lemma bandBounds (odd : Bool) (M R : ℕ) [NeZero M] [NeZero R]
    (r : Residues M R) (z : ℍ) :
    PlaneJetSeries.HasSummableBandBounds (jet odd M R r z) := by
  intro j k δ _ hδ
  obtain ⟨D,hD,τ,_,h⟩ := pointwise_bound odd M R r hδ j k
  exact ⟨fun w => D*‖TernaryThetaRectangularEvenKernel.term M R r z τ w‖,
    (TernaryThetaRectangularEvenKernel.summable M R r z τ).norm.mul_left D,
    fun w p hp => h z p hp.1 w⟩

lemma even_raw_eq (M R : ℕ) (r : Residues M R) (z τ : ℍ) :
    TernaryThetaRectangularEvenKernel.raw M R r z τ =
      PlaneJetSeries.sumJet (jet false M R r z) 0 0 (τ.re,τ.im) := by
  simp only [TernaryThetaRectangularEvenKernel.raw, TernaryThetaRectangularEvenKernel.term,
    TernaryThetaSchwartz.gaussian_apply, PlaneJetSeries.sumJet, jet, coefficient,
    Bool.false_eq_true, ↓reduceIte, pow_zero, one_mul]

lemma odd_raw_eq (M R : ℕ) (r : Residues M R) (z τ : ℍ) :
    TernaryThetaRectangularVectorKernel.raw M R r z τ =
      PlaneJetSeries.sumJet (jet true M R r z) 0 0 (τ.re,τ.im) := by
  simp only [TernaryThetaRectangularVectorKernel.raw, TernaryThetaRectangularVectorKernel.term,
    TernaryThetaOddSchwartz.test_apply, PlaneJetSeries.sumJet, jet, coefficient,
    ↓reduceIte, pow_zero, one_mul]

lemma sumJet_derivatives (odd : Bool) (M R : ℕ) [NeZero M] [NeZero R]
    (r : Residues M R) (z : ℍ) :
    ∀ j k p, 0 < p.2 → HasFDerivAt (PlaneJetSeries.sumJet (jet odd M R r z) j k)
      (gradient (PlaneJetSeries.sumJet (jet odd M R r z) (j+1) k p)
        (PlaneJetSeries.sumJet (jet odd M R r z) j (k+1) p)) p := by
  intro j k p hp
  exact PlaneJetSeries.hasFDerivAt_sumJet (bandBounds odd M R r z)
    (hasMixedDerivatives odd M R r z) j k hp

lemma contDiffOn_sumJet (odd : Bool) (M R : ℕ) [NeZero M] [NeZero R]
    (r : Residues M R) (z : ℍ) (j k : ℕ) :
    ContDiffOn ℝ ∞ (PlaneJetSeries.sumJet (jet odd M R r z) j k) PlaneJetSeries.upper :=
  PlaneJetSeries.contDiffOn_sumJet (bandBounds odd M R r z)
    (hasMixedDerivatives odd M R r z) j k

end DirichletWeylBound.TernaryThetaRectangularTauJets
