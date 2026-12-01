module
public import LeanEval.DirichletWeyl.WeylBoundDraft.KLSpectralSlice

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.KLSpectralKernel
open Complex Set Filter MeasureTheory GammaProbabilityKernel
open scoped Topology

lemma integrable_half_difference {e : ℝ} (he : 0<e) (t : ℝ) :
    Integrable (fun r:ℝ => kappa e ((t-r)/2)) := by
  have h := (((integrable he).comp_mul_left' (by norm_num : (1/2:ℝ)≠0)).comp_add_left t).comp_neg
  convert h using 1
  funext r
  congr 1
  ring

lemma integral_half_difference {e : ℝ} (he : 0<e) (t : ℝ) :
    (∫r:ℝ,kappa e ((t-r)/2))=2 := by
  have h := GammaApproximateIdentity.integral_half_difference e t (fun _ => (1:ℂ))
  simp only [mul_one] at h
  have hr : (∫r:ℝ,kappa e ((t-r)/2))=2*(∫r:ℝ,kappa e r) := by exact_mod_cast h
  simpa only [GammaProbabilityMass.integral he,mul_one] using hr

def slice (e t : ℝ) (g : ℝ → ℂ) : ℂ :=
  ∫r:ℝ,(kappa e ((t-r)/2):ℂ)*(KLCompactGamma.factor e ((t+r)/2):ℂ)*g r

/-- A mass-two bound for the actual unfrozen Gamma multiplier on a positive spectral square. -/
lemma norm_slice_le {a b e t C M : ℝ} (he : 0<e) (hC : 0≤C) (hM : 0≤M)
    (ht : t∈Icc a b) (hfactor : ∀y∈Icc a b,KLCompactGamma.factor e y≤C)
    {g : ℝ → ℂ} (hg : ∀r,‖g r‖≤M) (hgs : Function.support g⊆Icc a b) :
    ‖slice e t g‖≤2*C*M := by
  calc
    _ ≤ ∫r:ℝ,kappa e ((t-r)/2)*(C*M) := by
      apply norm_integral_le_of_norm_le ((integrable_half_difference he t).mul_const _)
      apply Eventually.of_forall
      intro r
      by_cases hr : g r=0
      · simp only [hr,mul_zero,norm_zero]
        exact mul_nonneg (nonneg he _) (mul_nonneg hC hM)
      have hrs := hgs hr
      have hyr : (t+r)/2∈Icc a b := ⟨by linarith [ht.1,hrs.1],by linarith [ht.2,hrs.2]⟩
      have hfact : 0≤KLCompactGamma.factor e ((t+r)/2) := sq_nonneg _
      simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (nonneg he _),abs_of_nonneg hfact]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hfactor _ hyr) (hg r) (norm_nonneg _) hC) (nonneg he _)
    _ = 2*C*M := by rw [integral_mul_const,integral_half_difference he]; ring

/-- The actual positive-damping spectral slice is continuous in its remaining spectral variable. -/
lemma continuous_slice {e : ℝ} (he : 0<e) {g : ℝ → ℂ}
    (hg : Continuous g) (hgc : HasCompactSupport g) : Continuous (fun t:ℝ => slice e t g) := by
  have hk : Continuous (fun y:ℝ => KLCompactGamma.factor e y) :=
    (GammaProbabilityBounds.gamma_continuous he).norm.pow 2
  have hi : Continuous (fun p:ℝ×ℝ => (kappa e ((p.1-p.2)/2):ℂ)*
      (KLCompactGamma.factor e ((p.1+p.2)/2):ℂ)*g p.2) := by
    apply Continuous.mul
    · apply Continuous.mul
      · exact Complex.continuous_ofReal.comp ((continuous he).comp (by fun_prop))
      · exact Complex.continuous_ofReal.comp (hk.comp (by fun_prop))
    · exact hg.comp continuous_snd
  have h := continuousOn_integral_of_compact_support (μ := volume) (s := (univ:Set ℝ))
    (f := fun t r:ℝ => (kappa e ((t-r)/2):ℂ)*(KLCompactGamma.factor e ((t+r)/2):ℂ)*g r) hgc hi.continuousOn
    (fun t r _ hr => by simp [image_eq_zero_of_notMem_tsupport hr])
  exact continuousOn_univ.mp h

end DirichletWeylBound.KLSpectralKernel
