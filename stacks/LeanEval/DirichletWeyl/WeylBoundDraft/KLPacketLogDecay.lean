module

public import LeanEval.DirichletWeyl.WeylBoundDraft.KLPacketFourier
public import LeanEval.DirichletWeyl.WeylBoundDraft.SchwartzCoshCancellation

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.KLPacketLogDecay
open Complex Set MeasureTheory
open scoped FourierTransform SchwartzMap ContDiff

/-- Explicit nonnegative moment constant for the actual compact smooth KL packet. -/
def smallConstant (N : ℕ) (h : ℝ → ℂ) (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) : ℝ :=
  (2/Real.pi)*CoshCancellationBound.constant N (2*Real.pi)*
    SchwartzCoshCancellation.moment N (𝓕⁻ (KLPacketFourier.spectralSchwartz h hh hc))

lemma smallConstant_nonneg (N : ℕ) (h : ℝ → ℂ) (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) :
    0 ≤ smallConstant N h hh hc := by
  exact mul_nonneg (mul_nonneg (by positivity)
    (CoshCancellationBound.constant_pos N (by positivity : 0≤2*Real.pi)).le)
    (SchwartzCoshCancellation.moment_nonneg _ _)

lemma norm_synthesis {a b : ℝ} (ha : 0<a) (h : ℝ → ℂ) (hh : ContDiff ℝ ∞ h)
    (hc : HasCompactSupport h) (hs : Function.support h ⊆ Icc a b) {x : ℝ} (hx : 0<x) :
    ‖KLCompactIsometry.synthesis h x‖ = (2/Real.pi) *
      ‖SchwartzCoshCancellation.laplace (2*Real.pi) (𝓕⁻ (KLPacketFourier.spectralSchwartz h hh hc)) x‖ := by
  rw [KLPacketFourier.synthesis_eq ha h hh hc hs hx, norm_mul]
  congr 1
  rw [norm_div, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]

/-- Every fixed inverse-logarithmic power is valid at the actual singular spatial endpoint. -/
theorem small_x (N : ℕ) {a b : ℝ} (ha : 0<a) (h : ℝ → ℂ) (hh : ContDiff ℝ ∞ h)
    (hc : HasCompactSupport h) (hs : Function.support h ⊆ Icc a b) {x : ℝ} (hx : 0<x) (hx1 : x≤1) :
    ‖KLCompactIsometry.synthesis h x‖ ≤ smallConstant N h hh hc / (1+|Real.log x|)^N := by
  rw [norm_synthesis ha h hh hc hs hx]
  have H := SchwartzCoshCancellation.small_x N (by positivity : 0≤2*Real.pi)
    (𝓕⁻ (KLPacketFourier.spectralSchwartz h hh hc))
    (KLPacketFourier.integral_spectral_inverse h hh hc) hx hx1
  apply (mul_le_mul_of_nonneg_left H (by positivity : 0≤2/Real.pi)).trans_eq
  unfold smallConstant
  ring

/-- Exponential large-x decay, with a genuine finite Schwartz L¹ constant. -/
theorem exp_decay {a b : ℝ} (ha : 0<a) (h : ℝ → ℂ) (hh : ContDiff ℝ ∞ h)
    (hc : HasCompactSupport h) (hs : Function.support h ⊆ Icc a b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0<x → ‖KLCompactIsometry.synthesis h x‖ ≤ C*Real.exp (-x) := by
  refine ⟨(2/Real.pi)*(∫ u : ℝ, ‖(𝓕⁻ (KLPacketFourier.spectralSchwartz h hh hc)) u‖),
    mul_nonneg (by positivity) (integral_nonneg (fun _ => norm_nonneg _)), ?_⟩
  intro x hx
  rw [norm_synthesis ha h hh hc hs hx]
  have H := SchwartzCoshCancellation.exp_bound (2*Real.pi)
    (𝓕⁻ (KLPacketFourier.spectralSchwartz h hh hc)) hx.le
  exact (mul_le_mul_of_nonneg_left H (by positivity : 0≤2/Real.pi)).trans_eq (by ring)

/-- A global inverse-logarithmic bound, including the large-x region. -/
theorem global_log_decay {a b : ℝ} (ha : 0<a) (h : ℝ → ℂ) (hh : ContDiff ℝ ∞ h)
    (hc : HasCompactSupport h) (hs : Function.support h ⊆ Icc a b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0<x →
      ‖KLCompactIsometry.synthesis h x‖ ≤ C/(1+|Real.log x|)^3 := by
  obtain ⟨D,hD,hDb⟩ := exp_decay ha h hh hc hs
  let P : ℝ := 2^3*(Nat.factorial 3 : ℝ)*Real.exp 1
  let C : ℝ := smallConstant 3 h hh hc + D*P
  have hP : 0≤P := by dsimp [P]; positivity
  have hC : 0≤C := add_nonneg (smallConstant_nonneg 3 h hh hc) (mul_nonneg hD hP)
  refine ⟨C,hC,fun x hx => ?_⟩
  have hd : 0 < (1+|Real.log x|)^3 := by positivity
  by_cases hx1 : x≤1
  · apply (small_x 3 ha h hh hc hs hx hx1).trans
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hD hP)) hd.le
  have hl : 0≤Real.log x := Real.log_nonneg (by linarith)
  have hlx : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hx).trans (by linarith)
  have hexp : (1+|Real.log x|)^3*Real.exp (-x) ≤ P := by
    calc
      _ ≤ (1+x)^3*Real.exp (-x/2) := by
        rw [abs_of_nonneg hl]
        gcongr
        linarith
      _ ≤ P := CoshCancellationBound.polynomial_exp_bound 3 hx.le
  rw [le_div_iff₀ hd]
  calc
    _ ≤ (D*Real.exp (-x))*(1+|Real.log x|)^3 := mul_le_mul_of_nonneg_right (hDb x hx) hd.le
    _ ≤ D*P := by
      rw [mul_assoc, mul_comm (Real.exp (-x))]
      exact mul_le_mul_of_nonneg_left hexp hD
    _ ≤ C := le_add_of_nonneg_left (smallConstant_nonneg 3 h hh hc)

end DirichletWeylBound.KLPacketLogDecay
