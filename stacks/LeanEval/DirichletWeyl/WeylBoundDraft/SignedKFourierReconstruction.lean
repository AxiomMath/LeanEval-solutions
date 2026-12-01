module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PeriodicFourierReconstruction
public import LeanEval.DirichletWeyl.WeylBoundDraft.PolynomialSubexponential
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalPoincareBessel
public import LeanEval.DirichletWeyl.WeylBoundDraft.MaassParityMellinSeries

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SignedKFourierReconstruction
open FourierBesselSmoothSynthesis FourierBesselAllJets OriginalPoincareBessel
open CuspFourierPhase Complex

lemma phase_eq (n : ℤ) (x : ℝ) :
    PoincareFourier.phase ((n:ℝ)*x)=phase n x := by
  simp only [PoincareFourier.phase,phase,frequency,Complex.ofReal_mul,Complex.ofReal_intCast]
  congr 1
  ring

lemma weightedJet_zero (ν : ℂ) {c : ℤ → ℂ} (h0 : c 0=0)
    {x y : ℝ} (hy : 0<y) (n : ℤ) :
    weightedJet ν c n 0 0 (x,y)=c n*profile ν n y*phase n x := by
  by_cases hn : n=0
  · simp [weightedJet,hn,h0]
  · simp only [weightedJet,ite_eq_right hn,mixedJet_zero,BesselKSpatialJets.radial_eq _ _ hy,
      phase_eq,profile,FourierBesselSpatialJets.frequency]
    ring

lemma weightedJet_one (ν : ℂ) {c : ℤ → ℂ} (h0 : c 0=0)
    {x y : ℝ} (hy : 0<y) (n : ℤ) :
    weightedJet ν c n 1 0 (x,y)=frequency n*c n*profile ν n y*phase n x := by
  have he : weightedJet ν c n 1 0 (x,y)=frequency n*weightedJet ν c n 0 0 (x,y) := by
    by_cases hn : n=0
    · simp [weightedJet,hn]
    · simp only [weightedJet,ite_eq_right hn,mixedJet,pow_one,pow_zero,one_mul,
        FourierBesselSpatialJets.omega,frequency]
      ring
  rw [he,weightedJet_zero ν h0 hy]
  ring

lemma summable_profile (ν : ℂ) {c : ℤ → ℂ} (hc : Subexponential c) (h0 : c 0=0)
    {y : ℝ} (hy : 0<y) : Summable (fun n : ℤ => c n*profile ν n y) := by
  have h := (summable_norm_seriesJet ν hc 0 0 (p := (0,y)) hy).of_norm
  apply h.congr
  intro n
  simpa only [phase,ofReal_zero,mul_zero,exp_zero,mul_one] using weightedJet_zero ν h0 (x := 0) hy n

/-- Fourier uniqueness identifies the genuine continuous periodic function at every horizontal point. -/
theorem eq_synthesis {f : ℝ → ℂ} (hf : Continuous f) (hp : Function.Periodic f 1)
    (ν : ℂ) {c : ℤ → ℂ} (hc : Subexponential c) (h0 : c 0=0)
    {y : ℝ} (hy : 0<y) (hcoeff : ∀ n : ℤ, UnitIntervalFourier.coeff f n=c n*profile ν n y)
    (x : ℝ) : f x=synthesis ν c (x,y) := by
  have hs : Summable (UnitIntervalFourier.coeff f) := by
    rw [show UnitIntervalFourier.coeff f=(fun n => c n*profile ν n y) from funext hcoeff]
    exact summable_profile ν hc h0 hy
  rw [← (PeriodicFourierReconstruction.hasSum hf hp hs x).tsum_eq]
  exact tsum_congr fun n => by rw [hcoeff,← weightedJet_zero ν h0 hy]

/-- The genuine horizontal derivative is the absolutely convergent first Fourier jet. -/
theorem deriv_eq_synthesis {f : ℝ → ℂ} (hf : Continuous f) (hp : Function.Periodic f 1)
    (ν : ℂ) {c : ℤ → ℂ} (hc : Subexponential c) (h0 : c 0=0)
    {y : ℝ} (hy : 0<y) (hcoeff : ∀ n : ℤ, UnitIntervalFourier.coeff f n=c n*profile ν n y)
    (x : ℝ) : deriv f x=seriesJet ν c 1 0 (x,y) := by
  rw [show f=(fun x => synthesis ν c (x,y)) from funext (eq_synthesis hf hp ν hc h0 hy hcoeff)]
  simpa only [iteratedDeriv_one,iteratedDeriv_zero] using mixed_iteratedDeriv_synthesis ν hc 1 0 x hy

lemma profile_neg (ν : ℂ) (n : ℤ) (y : ℝ) : profile ν (-n) y=profile ν n y := by
  simp only [profile,Int.cast_neg,abs_neg]

lemma frequency_neg (n : ℤ) : frequency (-n)=-frequency n := by
  simp only [frequency,Int.cast_neg,mul_neg]

/-- Even signed synthesis has exactly twice its positive-frequency part. -/
theorem even_axis (ν ρ : ℂ) {c : ℤ → ℂ} (hc : Subexponential c) (h0 : c 0=0)
    (hp : ∀ n : ℤ, c (-n)=c n) (A : ℕ → ℂ)
    (hA : ∀ n : ℕ, 0<n → c (n:ℤ)=ρ*A n) {y : ℝ} (hy : 0<y) :
    synthesis ν c (0,y)=MaassParityMellinSeries.evenSeries ν ρ A y := by
  have he : Function.Even (fun n : ℤ => c n*profile ν n y) := by
    intro n; dsimp only; rw [hp,profile_neg]
  have hs := summable_profile ν hc h0 hy
  have ht : synthesis ν c (0,y)=∑' n : ℤ, c n*profile ν n y := by
    apply tsum_congr
    intro n
    simpa only [phase,ofReal_zero,mul_zero,exp_zero,mul_one] using weightedJet_zero ν h0 (x := 0) hy n
  rw [ht,tsum_int_eq_zero_add_two_mul_tsum_pnat he hs,h0,zero_mul,zero_add]
  simp only [nsmul_eq_mul]
  have heq : (∑' n : ℕ+, c (n.val:ℤ)*profile ν (n.val:ℤ) y)=
      ρ*MaassFourierMellin.fourier ν (2*Real.pi) A y := by
    unfold MaassFourierMellin.fourier
    rw [← tsum_mul_left, ← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [hA n.val n.pos]
    simp only [profile,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg n.val : (0:ℝ)≤n.val)]
    ring
  rw [heq,MaassParityMellinSeries.evenSeries]
  ring

/-- Odd signed synthesis has exactly the predicted y-weighted horizontal derivative. -/
theorem odd_axis (ν ρ : ℂ) {c : ℤ → ℂ} (hc : Subexponential c) (h0 : c 0=0)
    (hp : ∀ n : ℤ, c (-n)= -c n) (A : ℕ → ℂ)
    (hA : ∀ n : ℕ, 0<n → c (n:ℤ)=ρ*A n) {y : ℝ} (hy : 0<y) :
    (y:ℂ)*seriesJet ν c 1 0 (0,y)=MaassParityMellinSeries.oddSeries ν ρ A y := by
  have he : Function.Even (fun n : ℤ => frequency n*c n*profile ν n y) := by
    intro n; dsimp only; rw [hp,frequency_neg,profile_neg]; ring
  have hs : Summable (fun n : ℤ => frequency n*c n*profile ν n y) := by
    apply ((summable_norm_seriesJet ν hc 1 0 (p := (0,y)) hy).of_norm).congr
    intro n
    simpa only [phase,ofReal_zero,mul_zero,exp_zero,mul_one] using weightedJet_one ν h0 (x := 0) hy n
  have ht : seriesJet ν c 1 0 (0,y)=∑' n : ℤ, frequency n*c n*profile ν n y := by
    apply tsum_congr
    intro n
    simpa only [phase,ofReal_zero,mul_zero,exp_zero,mul_one] using weightedJet_one ν h0 (x := 0) hy n
  rw [ht,tsum_int_eq_zero_add_two_mul_tsum_pnat he hs,h0,mul_zero,zero_mul,zero_add]
  simp only [nsmul_eq_mul]
  have heq : (∑' n : ℕ+, frequency (n.val:ℤ)*c (n.val:ℤ)*profile ν (n.val:ℤ) y)=
      (2*(Real.pi:ℂ)*I*ρ)*MaassFourierMellin.fourier ν (2*Real.pi) (fun n => (n:ℂ)*A n) y := by
    unfold MaassFourierMellin.fourier
    rw [← tsum_mul_left,← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [hA n.val n.pos]
    simp only [profile,frequency,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg n.val : (0:ℝ)≤n.val)]
    ring
  rw [heq,MaassParityMellinSeries.oddSeries]
  ring

end DirichletWeylBound.SignedKFourierReconstruction
