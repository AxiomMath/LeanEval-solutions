module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OneDimensionalMellin
public import Mathlib.MeasureTheory.Integral.Prod

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CubicPhaseMellin
open Complex Real MeasureTheory Set ProductMellin
open scoped ContDiff

def ratio (x : Space 4) : ℝ := x 0*x 1*x 2/x 3

def linearRatio (u : Space 4) : ℝ := u 0+u 1+u 2-u 3

def shift (s : Fin 4 → ℂ) (t : ℝ) : Fin 4 → ℂ :=
  ![s 0-(t:ℂ)*I,s 1-(t:ℂ)*I,s 2-(t:ℂ)*I,s 3+(t:ℂ)*I]

lemma ratio_pos {x : Space 4} (hx : x ∈ positive) : 0 < ratio x :=
  div_pos (mul_pos (mul_pos (hx 0) (hx 1)) (hx 2)) (hx 3)

lemma ratio_expPoint (u : Space 4) : ratio (expPoint u) = Real.exp (-linearRatio u) := by
  simp only [ratio,expPoint,linearRatio,WithLp.ofLp_toLp]
  rw [← Real.exp_add,← Real.exp_add,← Real.exp_sub]
  congr 1
  ring

lemma log_ratio_expPoint (u : Space 4) : Real.log (ratio (expPoint u)) = -linearRatio u := by
  rw [ratio_expPoint,Real.log_exp]

/-- The full logarithmic Mellin integrand, retaining the real exponent. -/
def logIntegrand (G : Space 4 → ℂ) (s : Fin 4 → ℂ) (u : Space 4) : ℂ :=
  Complex.exp (-∑ i, s i*(u i : ℂ))*G (expPoint u)

lemma integrable_logIntegrand {G : Space 4 → ℂ} {a b : Fin 4 → ℝ}
    (hG : Continuous G) (ha : ∀ i, 0 < a i) (hs : Function.support G ⊆ box a b)
    (s : Fin 4 → ℂ) : Integrable (logIntegrand G s) := by
  have he : logPullback G (fun _ => 0) = fun u => G (expPoint u) := by
    funext u; simp [logPullback]
  have hc : HasCompactSupport (fun u => G (expPoint u)) := by
    rw [← he]; exact hasCompactSupport_logPullback ha hs _
  have hcoord (i : Fin 4) := (contDiff_coordinate i).continuous
  have hexp := contDiff_expPoint (d := 4) |>.continuous
  have ht : Continuous (logIntegrand G s) := by
    unfold logIntegrand
    fun_prop
  exact ht.integrable_of_hasCompactSupport hc.mul_left

/-- Mellin's inverse phase on the positive ratio, in globally smooth log coordinates. -/
def ratioPhase (u : Space 4) (t : ℝ) : ℂ := Complex.exp ((t*linearRatio u : ℝ)*I)

lemma norm_ratioPhase (u : Space 4) (t : ℝ) : ‖ratioPhase u t‖ = 1 := by
  simp [ratioPhase,Complex.norm_exp]

lemma continuous_ratioPhase : Continuous (fun p : Space 4 × ℝ => ratioPhase p.1 p.2) := by
  have hc (i : Fin 4) := (contDiff_coordinate i).continuous
  unfold ratioPhase linearRatio
  fun_prop

lemma logIntegrand_shift (G : Space 4 → ℂ) (s : Fin 4 → ℂ) (u : Space 4) (t : ℝ) :
    logIntegrand G (shift s t) u = logIntegrand G s u*ratioPhase u t := by
  simp only [logIntegrand,ratioPhase]
  rw [mul_right_comm,← Complex.exp_add]
  congr 2
  simp [shift,Fin.sum_univ_succ,linearRatio]
  ring

/-- Absolute two-variable convergence follows from two genuine integrable profiles and a unit phase. -/
theorem integrable_joint {G : Space 4 → ℂ} {a b : Fin 4 → ℝ}
    (hG : Continuous G) (ha : ∀ i, 0 < a i) (hs : Function.support G ⊆ box a b)
    {f : ℝ → ℂ} {l r : ℝ} (hf : ContDiff ℝ ∞ f) (hl : 0 < l)
    (hfs : Function.support f ⊆ Icc l r) (s : Fin 4 → ℂ) :
    Integrable (fun p : Space 4 × ℝ => logIntegrand G s p.1*ratioPhase p.1 p.2*
      OneDimensionalMellin.spectrum f p.2) := by
  have h := ((integrable_logIntegrand hG ha hs s).mul_prod
    (OneDimensionalMellin.integrable_spectrum hf hl hfs)).bdd_mul
    continuous_ratioPhase.aestronglyMeasurable (Filter.Eventually.of_forall (fun p => (norm_ratioPhase p.1 p.2).le))
  refine h.congr (Filter.Eventually.of_forall fun p => ?_)
  ring

/-- Literal phase separation, with exact signs and the one-dimensional inverse Mellin normalization. -/
theorem mellin_mul_ratio {G : Space 4 → ℂ} {a b : Fin 4 → ℝ}
    (hG : Continuous G) (ha : ∀ i, 0 < a i) (hs : Function.support G ⊆ box a b)
    {f : ℝ → ℂ} {l r : ℝ} (hf : ContDiff ℝ ∞ f) (hl : 0 < l)
    (hfs : Function.support f ⊆ Icc l r) (s : Fin 4 → ℂ) :
    mellin (fun x => f (ratio x)*G x) s = (2*π : ℂ)⁻¹ *
      ∫ t : ℝ, OneDimensionalMellin.spectrum f t * mellin G (shift s t) := by
  rw [mellin_eq_logIntegral]
  have hp (u : Space 4) :
      Complex.exp (-∑ i, s i*(u i : ℂ))*(f (ratio (expPoint u))*G (expPoint u)) =
        (2*π : ℂ)⁻¹ * ∫ t : ℝ, logIntegrand G s u*ratioPhase u t*OneDimensionalMellin.spectrum f t := by
    have hi : f (ratio (expPoint u)) = (2*π : ℂ)⁻¹ *
        ∫ t : ℝ, ratioPhase u t*OneDimensionalMellin.spectrum f t := by
      simpa only [log_ratio_expPoint,mul_neg,Complex.ofReal_neg,neg_neg,ratioPhase] using
        OneDimensionalMellin.inversion hf hl hfs (ratio_pos (expPoint_pos u))
    rw [hi]
    simp only [logIntegrand,mul_assoc]
    rw [integral_const_mul,integral_const_mul]
    ring
  simp_rw [hp]
  rw [integral_const_mul,integral_integral_swap (integrable_joint hG ha hs hf hl hfs s)]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with t
  rw [mellin_eq_logIntegral,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with u
  change logIntegrand G s u*ratioPhase u t*_ = _*logIntegrand G (shift s t) u
  rw [logIntegrand_shift]
  ring

/-- A genuine compact scalar phase profile, retaining an arbitrary signed phase parameter. -/
def phaseProfile (η : ℝ → ℂ) (P : ℝ) (y : ℝ) : ℂ := η y*Complex.exp (I*(P*y : ℝ))

def phase (P : ℝ) (x : Space 4) : ℂ := Complex.exp (I*(P*ratio x : ℝ))

lemma contDiff_phaseProfile {η : ℝ → ℂ} (hη : ContDiff ℝ ∞ η) (P : ℝ) :
    ContDiff ℝ ∞ (phaseProfile η P) := by
  exact hη.mul (Complex.contDiff_exp.comp (contDiff_const.mul
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id))))

lemma support_phaseProfile (η : ℝ → ℂ) (P : ℝ) :
    Function.support (phaseProfile η P) ⊆ Function.support η := by
  intro y hy h0
  exact hy (by simp [phaseProfile,h0])

lemma phase_mul_eq {G : Space 4 → ℂ} (η : ℝ → ℂ) (P : ℝ)
    (hη : ∀ x ∈ Function.support G, η (ratio x) = 1) :
    (fun x => phase P x*G x) = fun x => phaseProfile η P (ratio x)*G x := by
  funext x
  by_cases hx : G x = 0
  · simp [hx]
  · simp [phaseProfile,phase,hη x hx]

/-- Actual compact-cutoff cubic phase separation with no assumed spectral support. -/
theorem mellin_phase {G : Space 4 → ℂ} {a b : Fin 4 → ℝ}
    (hG : Continuous G) (ha : ∀ i, 0 < a i) (hs : Function.support G ⊆ box a b)
    {η : ℝ → ℂ} {l r : ℝ} (hη : ContDiff ℝ ∞ η) (hl : 0 < l)
    (hηs : Function.support η ⊆ Icc l r) (hηone : ∀ x ∈ Function.support G, η (ratio x) = 1)
    (P : ℝ) (s : Fin 4 → ℂ) :
    mellin (fun x => phase P x*G x) s = (2*π : ℂ)⁻¹ *
      ∫ t : ℝ, OneDimensionalMellin.spectrum (phaseProfile η P) t * mellin G (shift s t) := by
  rw [phase_mul_eq η P hηone]
  exact mellin_mul_ratio hG ha hs (contDiff_phaseProfile hη P) hl ((support_phaseProfile η P).trans hηs) s

end DirichletWeylBound.CubicPhaseMellin
