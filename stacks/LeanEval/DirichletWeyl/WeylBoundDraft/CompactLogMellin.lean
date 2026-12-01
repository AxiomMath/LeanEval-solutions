module

public import LeanEval.DirichletWeyl.WeylBoundDraft.MellinHolomorphy
public import LeanEval.DirichletWeyl.WeylBoundDraft.QuantitativeMellinJets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff FourierTransform
namespace DirichletWeylBound.CompactLogMellin
open ProductMellin
variable {d : ℕ}

/-- Actual compact logarithmic density, with no positive-coordinate Jacobian suppressed. -/
def weighted (g : Space d → ℂ) (σ : Fin d → ℝ) (u : Space d) : ℂ :=
  Real.exp (-∑i,σ i*u i) • g u

def transform (g : Space d → ℂ) (s : Fin d → ℂ) : ℂ :=
  ∫u : Space d, Complex.exp (-∑i,s i*(u i:ℂ))*g u

lemma contDiff_weighted {g : Space d → ℂ} (hg : ContDiff ℝ ∞ g) (σ : Fin d → ℝ) :
    ContDiff ℝ ∞ (weighted g σ) := by
  have hsum : ContDiff ℝ ∞ (fun u : Space d => ∑i,σ i*u i) :=
    ContDiff.sum (fun i _ => contDiff_const.mul (contDiff_coordinate i))
  exact hsum.neg.exp.smul hg

lemma compact_weighted {g : Space d → ℂ} (hg : HasCompactSupport g) (σ : Fin d → ℝ) :
    HasCompactSupport (weighted g σ) := by
  change HasCompactSupport ((fun u : Space d => Real.exp (-∑i,σ i*u i)) • g)
  exact hg.smul_left

lemma transform_eq_fourier (g : Space d → ℂ) (s : Fin d → ℂ) :
    transform g s=𝓕 (weighted g (fun i => (s i).re)) (frequency s) := by
  rw [transform,Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards [] with u
  rw [fourier_exponent]
  change _=Complex.exp _*((Real.exp (-∑i,(s i).re*u i):ℂ)*g u)
  ring

lemma transform_fourierLine (g : Space d → ℂ) (σ : Fin d → ℝ) (t : Space d) :
    transform g (fourierLine σ t)=𝓕 (weighted g σ) t := by
  rw [transform_eq_fourier,frequency_fourierLine,real_fourierLine]

lemma transform_verticalLine (g : Space d → ℂ) (σ : Fin d → ℝ) (t : Space d) :
    transform g (verticalLine σ t)=𝓕 (weighted g σ) ((2*Real.pi)⁻¹ • t) := by
  rw [← fourierLine_smul,transform_fourierLine]

/-- Entire dependence on every affine complex Mellin line follows from the true compact density. -/
theorem differentiable_affine {g : Space d → ℂ} (hg : Continuous g) (hgc : HasCompactSupport g)
    (s v : Fin d → ℂ) : Differentiable ℂ (fun z : ℂ => transform g (fun i => s i+z*v i)) := by
  let f : Space d → ℂ := fun u => g u*Complex.exp (-∑i,s i*(u i:ℂ))
  have hf : Continuous f := hg.mul (Complex.continuous_exp.comp (MellinHolomorphy.continuous_direction s))
  have hfc : HasCompactSupport f := hgc.mul_right
  have he : (fun z : ℂ => transform g (fun i => s i+z*v i))=
      (fun z : ℂ => ∫u : Space d, f u*Complex.exp (z*MellinHolomorphy.direction v u)) := by
    funext z
    apply integral_congr_ae
    filter_upwards [] with u
    dsimp [transform,f,MellinHolomorphy.direction]
    have hsum : (-∑i,(s i+z*v i)*(u i:ℂ))=
        (-∑i,s i*(u i:ℂ))+z*(-∑i,v i*(u i:ℂ)) := by
      simp only [add_mul,Finset.sum_add_distrib,neg_add,mul_neg,Finset.mul_sum,mul_assoc]
    rw [hsum,Complex.exp_add]
    ring
  rw [he]
  exact MellinHolomorphy.differentiable_laplace hf hfc (MellinHolomorphy.continuous_direction v)

lemma differentiable_update {g : Space d → ℂ} (hg : Continuous g) (hgc : HasCompactSupport g)
    (s : Fin d → ℂ) (i : Fin d) :
    Differentiable ℂ (fun z : ℂ => transform g (Function.update s i z)) := by
  have h := differentiable_affine hg hgc (Function.update s i 0) (Pi.single i 1)
  convert h using 1
  funext z
  congr 1
  funext j
  by_cases hji : j=i
  · subst j; simp
  · simp [Function.update,hji]

/-- Exact inversion in Fourier-normalized Mellin coordinates. -/
theorem inversion {g : Space d → ℂ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (σ : Fin d → ℝ) (u : Space d) :
    g u=(Real.exp (∑i,σ i*u i):ℂ)*𝓕⁻ (fun t => transform g (fourierLine σ t)) u := by
  let h : SchwartzMap (Space d) ℂ := (compact_weighted hgc σ).toSchwartzMap (contDiff_weighted hg σ)
  have hi : 𝓕⁻ (𝓕 (weighted g σ)) u=weighted g σ u :=
    h.integrable.fourierInv_fourier_eq (𝓕 h).integrable h.continuous.continuousAt
  simp_rw [transform_fourierLine]
  rw [hi,weighted]
  change g u=(Real.exp (∑i,σ i*u i):ℂ)*((Real.exp (-∑i,σ i*u i):ℂ)*g u)
  rw [← mul_assoc,← Complex.ofReal_mul,← Real.exp_add,add_neg_cancel,Real.exp_zero,Complex.ofReal_one,one_mul]

/-- Quantitative rapid transverse decay from a finite list of genuine logarithmic jet masses. -/
theorem vertical_bound {g : Space d → ℂ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (σ : Fin d → ℝ) (N : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀j ≤ N,(∫u : Space d,‖iteratedFDeriv ℝ j (weighted g σ) u‖) ≤ B) (t : Space d) :
    (1+‖t‖)^N*‖transform g (verticalLine σ t)‖ ≤ (1+2*Real.pi)^N*4^N*(N+1 : ℕ)*B := by
  have hF := QuantitativeMellinJets.fourier_bound (contDiff_weighted hg σ) (compact_weighted hgc σ)
    N hB hb ((2*Real.pi)⁻¹ • t)
  have he : ‖t‖=(2*Real.pi)*‖(2*Real.pi)⁻¹ • t‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : (0:ℝ)<(2*Real.pi)⁻¹)]
    field_simp
  have hnorm : 1+‖t‖ ≤ (1+2*Real.pi)*(1+‖(2*Real.pi)⁻¹ • t‖) := by
    rw [he]
    nlinarith [norm_nonneg ((2*Real.pi)⁻¹ • t),Real.pi_pos]
  rw [transform_verticalLine]
  calc
    _ ≤ ((1+2*Real.pi)*(1+‖(2*Real.pi)⁻¹ • t‖))^N*‖𝓕 (weighted g σ) ((2*Real.pi)⁻¹ • t)‖ := by gcongr
    _ = (1+2*Real.pi)^N*((1+‖(2*Real.pi)⁻¹ • t‖)^N*‖𝓕 (weighted g σ) ((2*Real.pi)⁻¹ • t)‖) := by rw [mul_pow,mul_assoc]
    _ ≤ (1+2*Real.pi)^N*(4^N*(N+1 : ℕ)*B) := mul_le_mul_of_nonneg_left hF (by positivity)
    _ = _ := by ring

end DirichletWeylBound.CompactLogMellin
