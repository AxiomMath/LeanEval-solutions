module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GaussTwistGaussSum
public import LeanEval.DirichletWeyl.WeylBoundDraft.SmoothInfinityCoefficient
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteTranslationDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.PeriodicMeanTranslation
public import LeanEval.DirichletWeyl.WeylBoundDraft.PeriodicFourierTransfer

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.GaussTwistFourier
open Complex MeasureTheory Set CuspFourierPhase CompactQuotientGreen
open scoped ContDiff

lemma phase_cancel_shift (n : ℤ) (x a : ℝ) : phase n a*phase (-n) (x+a)=phase (-n) x := by
  simp only [phase,←Complex.exp_add]
  congr 1
  simp only [frequency,Complex.ofReal_add,Int.cast_neg]
  ring

/-- Exact literal Fourier integral under horizontal translation, including negative and zero frequencies. -/
lemma coeff_translate {f : ℝ → ℂ} (hp : Function.Periodic f 1) (n : ℤ) (a : ℝ) :
    UnitIntervalFourier.coeff (fun x => f (x+a)) n=phase n a*UnitIntervalFourier.coeff f n := by
  have ht := PeriodicMeanTranslation.integral (PeriodicFourierTransfer.weighted_periodic hp n) a
  calc
    _ = phase n a*(∫ x in Ico (0:ℝ) 1, phase (-n) (x+a)*f (x+a)) := by
      rw [←integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ico
      intro x _
      dsimp only
      rw [←mul_assoc,phase_cancel_shift]
    _ = _ := congrArg (phase n a*·) ht

lemma coeff_const_mul (f : ℝ → ℂ) (w : ℂ) (n : ℤ) :
    UnitIntervalFourier.coeff (fun x => w*f x) n=w*UnitIntervalFourier.coeff f n := by
  unfold UnitIntervalFourier.coeff
  simp_rw [mul_left_comm (phase (-n) _) w]
  exact integral_const_mul w _

/-- Finite translated Fourier integrals commute with the genuine finite sum, with all integrability proved. -/
lemma coeff_finite {ι : Type*} [Fintype ι] (w : ι → ℂ) (r : ι → ℝ)
    {f : ℝ → ℂ} (hf : Continuous f) (hp : Function.Periodic f 1) (n : ℤ) :
    UnitIntervalFourier.coeff (fun x => ∑ a, w a*f (x+r a)) n=
      (∑ a, w a*phase n (r a))*UnitIntervalFourier.coeff f n := by
  have hi (a : ι) : IntegrableOn (fun x : ℝ => phase (-n) x*(w a*f (x+r a))) (Ico 0 1) := by
    have hcont : Continuous (fun x : ℝ => phase (-n) x*(w a*f (x+r a))) :=
      (smooth (-n)).continuous.mul (continuous_const.mul (hf.comp (continuous_id.add continuous_const)))
    exact (hcont.integrableOn_Icc).mono_set Ico_subset_Icc_self
  change (∫ x in Ico (0:ℝ) 1, phase (-n) x*(∑ a, w a*f (x+r a)))=_
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun a _ => hi a),Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  change UnitIntervalFourier.coeff (fun x => w a*f (x+r a)) n=_
  rw [coeff_const_mul,coeff_translate hp,mul_assoc]

variable {q : ℕ} [NeZero q]

/-- The actual 2π Fourier phase equals Mathlib's positive standard finite additive character. -/
lemma phase_fraction (n : ℤ) (a : ZMod q) :
    phase n ((a.val:ℝ)/(q:ℝ))=ZMod.stdAddChar ((n:ZMod q)*a) := by
  have hz : ((n*(a.val:ℤ):ℤ):ZMod q)=(n:ZMod q)*a := by simp only [Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
  rw [←hz,ZMod.stdAddChar_coe]
  simp only [phase,frequency,Complex.ofReal_div,Complex.ofReal_natCast,Int.cast_mul,Int.cast_natCast]
  congr 1
  ring

/-- Period one survives the actual finite Gauss twist by direct finite translation algebra. -/
theorem periodic (χ : DirichletCharacter ℂ q) (F : UpperHalfPlane → ℂ)
    {y : ℝ} (hy : 0<y)
    (hp : Function.Periodic (fun x : ℝ => F (UpperHalfPlane.ofComplex (⟨x,y⟩:ℂ))) 1) :
    Function.Periodic (fun x : ℝ => GaussTwist.apply χ F (UpperHalfPlane.ofComplex (⟨x,y⟩:ℂ))) 1 := by
  intro x
  simp only [GaussTwist.apply,GaussTwist.sum,FiniteTranslationDecay.translate_point _ _ _ hy]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  have h := hp (x+(a.val:ℝ)/(q:ℝ))
  simpa only [add_assoc,add_comm,add_left_comm] using h

/-- The genuine primitive finite Gauss twist multiplies EVERY literal Fourier coefficient by chi(n). -/
theorem coefficient (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (F : UpperHalfPlane → ℂ)
    (hF : ContDiffOn ℝ ∞ (coord F) CompactPoincareSeries.upper)
    {y : ℝ} (hy : 0<y)
    (hp : Function.Periodic (fun x : ℝ => F (UpperHalfPlane.ofComplex (⟨x,y⟩:ℂ))) 1) (n : ℤ) :
    SmoothInfinityCoefficient.coefficient (GaussTwist.apply χ F) n y=
      χ (n:ZMod q)*SmoothInfinityCoefficient.coefficient F n y := by
  simp only [SmoothInfinityCoefficient.coefficient,GaussTwist.apply,GaussTwist.sum,
    FiniteTranslationDecay.translate_point _ _ _ hy]
  rw [coeff_const_mul,coeff_finite _ _ (FiniteTranslationDecay.smooth_slice hF hy).continuous hp]
  simp_rw [phase_fraction]
  rw [←mul_assoc,GaussTwist.normalized_multiplier_int χ hχ n]

end DirichletWeylBound.GaussTwistFourier
