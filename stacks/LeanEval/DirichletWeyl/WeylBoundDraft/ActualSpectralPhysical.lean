module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualSpectralRemainderLoss
public import LeanEval.DirichletWeyl.WeylBoundDraft.TriplePhaseCoshMain
public import LeanEval.DirichletWeyl.WeylBoundDraft.NormalizedMinusFourier

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualSpectralPhysical
open Complex Real MeasureTheory Set CoupledPoissonWeight
open scoped FourierTransform

/-- The actual full finite spectral expansion with the original physical cutoff and 1/(2i). -/
def main (R : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c : ℝ)
    (n : DyadicSeries.Scale) (x : Space) : ℂ :=
  ((NormalizedDyadicWeight.cutoff n).value x : ℂ)*
    CoshSpectralLocalized.main χ R 0 0 T (firstVariable q x) (secondVariable q d x) (besselArgument c x)/(2*I)

def remainder (R : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c : ℝ)
    (n : DyadicSeries.Scale) (x : Space) : ℂ :=
  NormalizedDyadicWeight.plus χ T d c n x-main R χ T d c n x

theorem normalization (R : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c : ℝ)
    (n : DyadicSeries.Scale) (x : Space) :
    (2*I)*remainder R χ T d c n x=((NormalizedDyadicWeight.cutoff n).value x : ℂ)*
      (CoupledPlusInterior.transform χ T (firstVariable q x) (secondVariable q d x) (besselArgument c x)-
        CoshSpectralLocalized.main χ R 0 0 T (firstVariable q x) (secondVariable q d x) (besselArgument c x)) := by
  have hp := CoupledPlusInteriorConsumer.compact_plus_eq (NormalizedDyadicWeight.cutoff n) χ T d c x
  change (2*I)*NormalizedDyadicWeight.plus χ T d c n x=_ at hp
  unfold remainder main
  field_simp
  linear_combination hp

/-- The one-term spectral main is exactly the previously verified signed-cosh spatial main. -/
theorem main_one {q : ℕ} (χ : DirichletCharacter ℂ q) {T : ℝ} (hT : T≠0)
    (d c : ℝ) (n : DyadicSeries.Scale) (x : Space) :
    main 1 χ T d c n x=TriplePhaseCoshMain.main χ T d c n x := by
  rw [main,CoshSpectralLocalized.main_one,← TriplePhaseCoshMain.main_eq χ hT d c n x]
  field_simp

theorem remainder_zero (R : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c : ℝ)
    (n : DyadicSeries.Scale) {x : Space} (hx : (NormalizedDyadicWeight.cutoff n).value x=0) :
    remainder R χ T d c n x=0 := by
  have h := normalization R χ T d c n x
  rw [hx,Complex.ofReal_zero,zero_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) I_ne_zero)

/-- A conductor-saving bound for the genuine spatial spectral error, with fixed height exponent. -/
theorem exists_pointwise_bound {κ B : ℝ} (hκ : 0<κ) :
    ∃ R : ℕ, ∃ K : ℝ, 0<K ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
      (T d c : ℝ) (n : DyadicSeries.Scale), 1≤T → 0<d → 0<c →
      T^2*(q:ℝ)^κ≤NormalizedMinusEstimate.argumentScale n c →
      ∀ x : Space, ‖remainder R χ T d c n x‖≤
        K*T^4/Real.sqrt (NormalizedMinusEstimate.volumeScale n)*(q:ℝ)^(-B) := by
  obtain ⟨R,K,hK,hb⟩ := ActualSpectralRemainderLoss.exists_bound 0 0 (B := B) hκ
  refine ⟨R,2*K,by positivity,?_⟩
  intro q _ χ T d c n hT hd hc hX x
  have hH := Real.sqrt_pos.mpr (NormalizedMinusEstimate.volumeScale_pos n)
  by_cases hx : DyadicPoisson.value n x=0
  · have hz : (NormalizedDyadicWeight.cutoff n).value x=0 := by
      rw [NormalizedDyadicWeight.cutoff_value_eq,hx,zero_div]
    rw [remainder_zero R χ T d c n hz,norm_zero]
    positivity
  · have hp := NormalizedMinusEstimate.support_positive n hx
    have hh := hb χ T (firstVariable q x) (secondVariable q d x) (besselArgument c x)
      (NeZero.one_le) hT (firstVariable_pos hp) (secondVariable_pos hd hp)
      (hX.trans (NormalizedMinusEstimate.argumentScale_le hc n hx))
    simp only [pow_zero,one_mul,iteratedDeriv_zero] at hh
    have hnorm := congrArg norm (normalization R χ T d c n x)
    simp only [norm_mul,Complex.norm_ofNat,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs] at hnorm
    have hroot : 0<Real.sqrt (x 0*x 1*x 2) := Real.sqrt_pos.mpr (mul_pos (mul_pos (hp 0) (hp 1)) (hp 2))
    have hcB : |(NormalizedDyadicWeight.cutoff n).value x|≤4/Real.sqrt (NormalizedMinusEstimate.volumeScale n) := by
      rw [NormalizedDyadicWeight.cutoff_value_eq,abs_div,abs_of_pos hroot]
      calc
        _ ≤ 1/Real.sqrt (x 0*x 1*x 2) := div_le_div_of_nonneg_right ?_ hroot.le
        _ ≤ _ := (div_le_div_iff₀ hroot hH).mpr (by simpa using NormalizedMinusEstimate.sqrt_scale_le n hx)
      rw [abs_of_nonneg (DyadicMinusBound.value_nonneg n x)]
      exact DyadicMinusBound.value_le_one n x
    have he := mul_le_mul hcB hh (norm_nonneg _) (by positivity)
    rw [← hnorm] at he
    calc
      _ ≤ ((4/Real.sqrt (NormalizedMinusEstimate.volumeScale n))*(K*T^4*(q:ℝ)^(-B)))/2 := by linarith
      _ = _ := by ring

end DirichletWeylBound.ActualSpectralPhysical
