module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SignedKFourierReconstruction
public import LeanEval.DirichletWeyl.WeylBoundDraft.SmoothInfinityCoefficient
public import LeanEval.DirichletWeyl.WeylBoundDraft.SelfFrickeProfiles
public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickeHorizontalDerivative

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualParityMellinSeries
open Complex UpperHalfPlane MeasureTheory Set CompactQuotientGreen
open FourierBesselSmoothSynthesis OriginalPoincareBessel
open scoped ContDiff

variable (F : ℍ → ℂ) (hF : ContDiffOn ℝ ∞ (coord F) CompactPoincareSeries.upper)
  (hp : ∀ y : ℝ, 0<y → Function.Periodic (fun x : ℝ => F (ofComplex (⟨x,y⟩:ℂ))) 1)
  (ν : ℂ) (c : ℤ → ℂ) (hc : Subexponential c) (h0 : c 0=0)
  (hf : ∀ n : ℤ, ∀ y : ℝ, 0<y → SmoothInfinityCoefficient.coefficient F n y=c n*profile ν n y)

include hF in
lemma slice_continuous {y : ℝ} (hy : 0<y) :
    Continuous (fun x : ℝ => F (ofComplex (⟨x,y⟩:ℂ))) := by
  have hcont := continuous_of_coord hF.continuousOn
  have hm : Continuous (fun x : ℝ => (⟨(⟨x,y⟩:ℂ),hy⟩:ℍ)) := by
    apply Continuous.upperHalfPlaneMk
    exact Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)
  convert hcont.comp hm using 1
  funext x
  congr 1
  exact ofComplex_apply_of_im_pos hy

include hF hp hf in
/-- Vanishing of every literal coefficient forces the actual function to vanish everywhere. -/
theorem eq_zero (hz : ∀ n : ℤ, c n=0) : F=0 := by
  funext z
  have hh := PeriodicFourierReconstruction.eq_zero (slice_continuous F hF z.im_pos) (hp z.im z.im_pos)
    (fun n => by simpa only [SmoothInfinityCoefficient.coefficient,hz,zero_mul] using hf n z.im z.im_pos)
  have h := congrFun hh z.re
  have he : ofComplex (⟨z.re,z.im⟩:ℂ)=z := by
    rw [show (⟨z.re,z.im⟩:ℂ)=(z:ℂ) by rfl,ofComplex_apply]
  simpa only [he,Pi.zero_apply] using h

include hF hp hc h0 hf in
/-- Actual scalar axis values equal the even K series by literal Fourier uniqueness. -/
theorem even_eq (hpar : ∀ n : ℤ, c (-n)=c n) (ρ : ℂ) (A : ℕ → ℂ)
    (hA : ∀ n : ℕ, 0<n → c (n:ℤ)=ρ*A n) {y : ℝ} (hy : 0<y) :
    SelfFrickeProfiles.axis F y=MaassParityMellinSeries.evenSeries ν ρ A y := by
  have hz : (⟨0,y⟩:ℂ)=Complex.I*y := by apply Complex.ext <;> simp
  unfold SelfFrickeProfiles.axis
  rw [←hz,SignedKFourierReconstruction.eq_synthesis (slice_continuous F hF hy) (hp y hy)
    ν hc h0 hy (fun n => hf n y hy)]
  exact SignedKFourierReconstruction.even_axis ν ρ hc h0 hpar A hA hy

include hF hp hc h0 hf in
/-- The actual y-scaled horizontal derivative equals the rigorously differentiated odd K series. -/
theorem odd_eq (hpar : ∀ n : ℤ, c (-n)= -c n) (ρ : ℂ) (A : ℕ → ℂ)
    (hA : ∀ n : ℕ, 0<n → c (n:ℤ)=ρ*A n) {y : ℝ} (hy : 0<y) :
    SelfFrickeProfiles.oddAxis F y=MaassParityMellinSeries.oddSeries ν ρ A y := by
  have hz : (⟨0,y⟩:ℂ)=Complex.I*y := by apply Complex.ext <;> simp
  unfold SelfFrickeProfiles.oddAxis SelfFrickeProfiles.horizontal
  rw [←hz,FrickeHorizontalDerivative.D_horizontal hF 0 y hy,
    SignedKFourierReconstruction.deriv_eq_synthesis (slice_continuous F hF hy) (hp y hy)
      ν hc h0 hy (fun n => hf n y hy)]
  exact SignedKFourierReconstruction.odd_axis ν ρ hc h0 hpar A hA hy

include hF hp hc h0 hf in
/-- True right-half-plane Mellin identification of the actual even function, with absolute integrability. -/
theorem even_mellin (hpar : ∀ n : ℤ, c (-n)=c n) (ρ : ℂ) (A : ℕ → ℂ)
    (hA : ∀ n : ℕ, 0<n → c (n:ℤ)=ρ*A n) {C : ℝ} {k : ℕ}
    (hbound : ∀ n : ℕ, 0<n → ‖A n‖≤C*(n:ℝ)^k)
    {s : ℂ} (hν : |ν.re|<s.re) (hs : (k:ℝ)+1<s.re) :
    IntegrableOn (fun y : ℝ => SelfFrickeProfiles.axis F y*(y:ℂ)^(s-3/2)) (Ioi 0) ∧
    (∫ y : ℝ in Ioi 0, SelfFrickeProfiles.axis F y*(y:ℂ)^(s-3/2))=
      (ρ/2)*(Real.pi:ℂ)^(-s)*Gamma ((s+ν)/2)*Gamma ((s-ν)/2)*LSeries A s := by
  have heq (y : ℝ) (hy : y∈Ioi (0:ℝ)) := even_eq F hF hp ν c hc h0 hf hpar ρ A hA hy
  refine ⟨IntegrableOn.congr_fun (MaassParityMellinSeries.even_integrable hbound hν hs ρ)
    (fun y hy => by rw [heq y hy]) measurableSet_Ioi,?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi (fun (y : ℝ) hy => congrArg (·*(y:ℂ)^(s-3/2)) (heq y hy))]
  exact MaassParityMellinSeries.even_integral hbound hν hs ρ

include hF hp hc h0 hf in
/-- True right-half-plane Mellin identification of the actual odd derivative, with absolute integrability. -/
theorem odd_mellin (hpar : ∀ n : ℤ, c (-n)= -c n) (ρ : ℂ) (A : ℕ → ℂ)
    (hA : ∀ n : ℕ, 0<n → c (n:ℤ)=ρ*A n) {C : ℝ} {k : ℕ}
    (hbound : ∀ n : ℕ, 0<n → ‖A n‖≤C*(n:ℝ)^k)
    {s : ℂ} (hν : |ν.re|<(s+1).re) (hs : (k:ℝ)+1<s.re) :
    IntegrableOn (fun y : ℝ => SelfFrickeProfiles.oddAxis F y*(y:ℂ)^(s-3/2)) (Ioi 0) ∧
    (∫ y : ℝ in Ioi 0, SelfFrickeProfiles.oddAxis F y*(y:ℂ)^(s-3/2))=
      (Complex.I*ρ)*(Real.pi:ℂ)^(-s)*Gamma ((s+1+ν)/2)*Gamma ((s+1-ν)/2)*LSeries A s := by
  have heq (y : ℝ) (hy : y∈Ioi (0:ℝ)) := odd_eq F hF hp ν c hc h0 hf hpar ρ A hA hy
  refine ⟨IntegrableOn.congr_fun (MaassParityMellinSeries.odd_integrable hbound hν hs ρ)
    (fun y hy => by rw [heq y hy]) measurableSet_Ioi,?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi (fun (y : ℝ) hy => congrArg (·*(y:ℂ)^(s-3/2)) (heq y hy))]
  exact MaassParityMellinSeries.odd_integral hbound hν hs ρ

end DirichletWeylBound.ActualParityMellinSeries
