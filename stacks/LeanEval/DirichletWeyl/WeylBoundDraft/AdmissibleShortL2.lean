module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortRoot
public import LeanEval.DirichletWeyl.WeylBoundDraft.KLHilbertMeasures

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortL2
open Complex Set MeasureTheory PositiveWeightedL2Core KLHilbertMeasures
open AdmissibleShortRoot

lemma abs_sinh_le (x : ℝ) : |Real.sinh x|≤Real.cosh x := by
  apply abs_le.mpr
  constructor
  · have h:=Real.sinh_lt_cosh (-x)
    simp only [Real.sinh_neg,Real.cosh_neg] at h
    linarith
  · exact (Real.sinh_lt_cosh x).le

lemma density_bound (T Δ t : ℝ) :
    ‖root T Δ (t:ℝ)‖^2*|t*Real.sinh (Real.pi*t)|≤
      |t| *‖AdmissibleShortTest.test T Δ (t:ℂ)‖ := by
  rw [abs_mul]
  calc
    _ ≤ ‖root T Δ (t:ℝ)‖^2*(|t| *Real.cosh (Real.pi*t)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_sinh_le _) (abs_nonneg _)) (sq_nonneg _)
    _ = |t| *(AdmissibleShortTest.test T Δ (t:ℂ)).re := by
      rw [←normalization];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (abs_nonneg _)

lemma parameter_le {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) : Δ≤T := by nlinarith

/-- All polynomial weighted squared moments of the actual spectral root converge. -/
lemma integrable_moment {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) (n : ℕ) :
    Integrable (fun t : ℝ => (1+|t|)^n*‖root T Δ (t:ℝ)‖^2*|t*Real.sinh (Real.pi*t)|) := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortTest.exists_weighted_moment (n+1)
  have hi:=(hb T Δ hΔ (parameter_le hΔ hT)).1
  apply hi.mono'
  · exact (((continuous_const.add continuous_abs).pow n).mul
      ((continuous_real T Δ).norm.pow 2) |>.mul
      ((continuous_id.mul (Real.continuous_sinh.comp (continuous_const.mul continuous_id))).abs)).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro t
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    calc
      _ = (1+|t|)^n*(‖root T Δ (t:ℝ)‖^2*|t*Real.sinh (Real.pi*t)|) := by ring
      _ ≤ (1+|t|)^n*(|t| *‖AdmissibleShortTest.test T Δ (t:ℂ)‖) :=
        mul_le_mul_of_nonneg_left (density_bound T Δ t) (by positivity)
      _ ≤ (1+|t|)^(n+1)*‖AdmissibleShortTest.test T Δ (t:ℂ)‖ := by
        rw [pow_succ]
        nlinarith [mul_nonneg (pow_nonneg (by positivity : 0≤1+|t|) n)
          (norm_nonneg (AdmissibleShortTest.test T Δ (t:ℂ)))]

lemma integrable_spectral_moment {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) (n : ℕ) :
    Integrable (fun t : Positive => (1+|(t:ℝ)|)^n*‖root T Δ (t:ℝ)‖^2) spectral := by
  rw [spectral,integrable_weighted continuous_spectralWeight (fun t => (spectralWeight_pos t).le)
    (fun t : ℝ => (1+|t|)^n*‖root T Δ (t:ℝ)‖^2)]
  apply (((integrable_moment hΔ hT n).const_mul (2/Real.pi^2)).integrableOn).congr_fun
  · intro t ht
    have hs : 0≤t*Real.sinh (Real.pi*t) := mul_nonneg ht.le
      (Real.sinh_nonneg_iff.mpr (mul_nonneg Real.pi_pos.le ht.le))
    simp only [smul_eq_mul,spectralWeight,abs_of_nonneg hs]
    ring
  · exact measurableSet_Ioi

lemma memLp {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) :
    MemLp (fun t : Positive => root T Δ (t:ℝ)) 2 spectral := by
  have hm : AEStronglyMeasurable (fun t : Positive => root T Δ (t:ℝ)) spectral :=
    ((continuous_real T Δ).comp continuous_subtype_val).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  simpa only [pow_zero,one_mul] using integrable_spectral_moment hΔ hT 0

/-- The genuine vector in the original spectral Hilbert space. -/
def vector (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) : Hspec :=
  (memLp hΔ hT).toLp (fun t : Positive => root T Δ (t:ℝ))

lemma vector_ae (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) :
    (vector T Δ hΔ hT : Positive→ℂ)=ᵐ[spectral] (fun t => root T Δ (t:ℝ)) :=
  (memLp hΔ hT).coeFn_toLp

end DirichletWeylBound.AdmissibleShortL2
