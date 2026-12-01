module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryPartialGaussianSeries
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryPartialFourierSupport
public import LeanEval.DirichletWeyl.WeylBoundDraft.UnitIntervalFourier

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BinaryGaussianFourierMode
open Classical Complex MeasureTheory CuspFourierPhase

lemma coefficient_phase (k n : ℤ) :
    UnitIntervalFourier.coeff (phase k) n=if n=k then 1 else 0 := by
  let : Fact ((0:ℝ)<1) := ⟨by norm_num⟩
  have he : UnitIntervalFourier.coeff (phase k) n=fourierCoeff (T:=(1:ℝ)) (fourier k) n := by
    rw [UnitIntervalFourier.coeff_eq_fourierCoeffOn,fourierCoeffOn_eq_integral,
      fourierCoeff_eq_intervalIntegral _ _ 0]
    simp only [sub_zero,zero_add,div_one,one_smul,UnitIntervalFourier.phase_eq_fourier,
      fourier_coe_apply,Complex.ofReal_one]
  rw [he,fourierCoeff_fourier]
  simp [Pi.single_apply]

lemma coefficient_const_mul (f : ℝ→ℂ) (c : ℂ) (n : ℤ) :
    UnitIntervalFourier.coeff (fun x=>c*f x) n=c*UnitIntervalFourier.coeff f n := by
  unfold UnitIntervalFourier.coeff
  rw [←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ico
  intro x _
  ring

variable (q : ℕ) [NeZero q]

lemma term_phase (K : ZMod q→ZMod q→ℂ) (y t : ℝ) (p : ℤ × ℤ) (k : ℤ)
    (hk : p.1*p.2=(q:ℤ)*k) (x : ℝ) :
    BinaryPartialGaussianSeries.term q K y t x p=
      BinaryPartialGaussianSeries.term q K y t 0 p*phase k x := by
  have hq : (q:ℂ)≠0 := by exact_mod_cast NeZero.ne q
  have hcm : (p.1:ℂ)*(p.2:ℂ)=(q:ℂ)*(k:ℂ) := by exact_mod_cast hk
  have he : 2*Real.pi*Complex.I*p.2*((p.1:ℝ)*x/(q:ℝ))=frequency k*(x:ℂ) := by
    unfold frequency
    push_cast
    field_simp
    linear_combination (x:ℂ)*hcm
  unfold BinaryPartialGaussianSeries.term phase
  simp only [ofReal_zero,mul_zero,zero_div,Complex.exp_zero,mul_one]
  rw [he]

/-- A true horizontal Fourier mode of the Gaussian Poisson term is supported on c*m=n*q.
The support is derived from actual translation covariance of the finite coefficient. -/
lemma coefficient_term (K : ZMod q→ZMod q→ℂ)
    (hU : ∀ c d b,K c (c*b+d)=K c d) (y t : ℝ) (p : ℤ × ℤ) (n : ℤ) :
    UnitIntervalFourier.coeff (fun x=>BinaryPartialGaussianSeries.term q K y t x p) n=
      if p.1*p.2=n*(q:ℤ) then BinaryPartialGaussianSeries.term q K y t 0 p else 0 := by
  by_cases hv : BoundaryPartialFourier.value q K (p.1:ZMod q) (-(p.2:ZMod q))=0
  · simp only [BinaryPartialGaussianSeries.term,hv,zero_mul,UnitIntervalFourier.coeff,
      mul_zero,integral_zero,ite_self]
  · have hz : (p.1:ZMod q)*(-(p.2:ZMod q))=0 := by
      by_contra hn
      exact hv (BoundaryPartialFourierSupport.eq_zero K hU _ _ hn)
    have hd : (q:ℤ)∣p.1*p.2 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp
      push_cast
      simpa only [mul_neg,neg_eq_zero] using hz
    obtain ⟨k,hk⟩ := hd
    have hf : (fun x : ℝ=>BinaryPartialGaussianSeries.term q K y t x p)=
        (fun x=>BinaryPartialGaussianSeries.term q K y t 0 p*phase k x) :=
      funext (term_phase q K y t p k hk)
    rw [hf]
    rw [coefficient_const_mul,coefficient_phase]
    have hq : (q:ℤ)≠0 := by exact_mod_cast NeZero.ne q
    have hc : p.1*p.2=n*(q:ℤ) ↔ n=k := by
      constructor
      · intro h
        apply Eq.symm
        apply mul_left_cancel₀ hq
        calc (q:ℤ)*k=p.1*p.2 := hk.symm
             _=n*(q:ℤ) := h
             _=(q:ℤ)*n := mul_comm _ _
      · intro h
        rw [h,hk,mul_comm]
    simp only [hc]
    split_ifs <;> simp

end DirichletWeylBound.BinaryGaussianFourierMode
