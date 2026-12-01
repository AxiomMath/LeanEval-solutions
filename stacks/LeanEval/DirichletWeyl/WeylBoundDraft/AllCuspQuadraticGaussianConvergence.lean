module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspQuadraticSchwartzExtension
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspGaussianConvergence

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspQuadraticGaussianConvergence
open Classical Complex MeasureTheory Filter AllCuspLogPackets
open AllCuspQuadraticSchwartzSynthesis
open AllCuspWeightedMatrix
open scoped Topology
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2=1)
include hχ

lemma wave_sub (g h : SingularCusp χ→SchwartzMap ℝ ℂ) : wave χ (g-h)=wave χ g-wave χ h :=
  (AllCuspQuadraticSchwartzExtension.linear χ hχ).map_sub g h

/-- Actual original waves are continuous under convergence of the genuine weighted Fourier data. -/
lemma tendsto_wave_of_weighted (f : ℕ→SingularCusp χ→SchwartzMap ℝ ℂ)
    (g : SingularCusp χ→SchwartzMap ℝ ℂ)
    (hf : Tendsto (fun n=>AllCuspSchwartzSynthesis.data χ (f n)) atTop (𝓝 (AllCuspSchwartzSynthesis.data χ g))) :
    Tendsto (fun n=>wave χ (f n)) atTop (𝓝 (wave χ g)) := by
  have hd := hf.sub (tendsto_const_nhds (x:=AllCuspSchwartzSynthesis.data χ g))
  simp only [sub_self] at hd
  have hr := Complex.continuous_re.continuousAt.tendsto.comp
    (((continuous_form χ).continuousAt.tendsto.comp (hd.prodMk_nhds hd)).const_smul ((2*Real.pi)⁻¹))
  have hn (n : ℕ) : ‖wave χ (f n)-wave χ g‖^2=
      ((2*Real.pi)⁻¹ • form χ (AllCuspSchwartzSynthesis.data χ (f n)-AllCuspSchwartzSynthesis.data χ g) (AllCuspSchwartzSynthesis.data χ (f n)-AllCuspSchwartzSynthesis.data χ g)).re := by
    rw [←wave_sub χ hχ,norm_sq_eq_re_inner (𝕜:=ℂ),wave_gram χ hχ]
    have he : AllCuspSchwartzSynthesis.data χ (f n-g)=AllCuspSchwartzSynthesis.data χ (f n)-AllCuspSchwartzSynthesis.data χ g := by
      funext i
      exact SchwartzWeightedL2.linear.map_sub (f n i) (g i)
    rw [he]
    rfl
  have hh : Tendsto (fun n=>‖wave χ (f n)-wave χ g‖^2) atTop (𝓝 (0:ℝ)) := by
    simpa only [Function.comp_def,form_zero_zero,smul_zero,zero_re,←hn] using hr
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq_eq_abs,abs_norm,Real.sqrt_zero] using hh.sqrt

lemma tendsto_wave (g : SingularCusp χ→SchwartzMap ℝ ℂ) :
    Tendsto (fun n : ℕ=>AllCuspQuadraticSchwartzSynthesis.wave χ (AllCuspGaussianConvergence.approx χ g n)) atTop
      (𝓝 (AllCuspQuadraticSchwartzSynthesis.wave χ g)) :=
  tendsto_wave_of_weighted χ hχ _ _ (AllCuspGaussianConvergence.tendsto_data χ g)

end DirichletWeylBound.AllCuspQuadraticGaussianConvergence
