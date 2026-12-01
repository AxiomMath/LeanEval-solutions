module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspCompactLaplacian
public import LeanEval.DirichletWeyl.WeylBoundDraft.SchwartzWeightedGraph

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspSchwartzResolvent
open Classical Complex MeasureTheory Filter AllCuspLogPackets AllCuspCompactSynthesis
open AllCuspSchwartzSynthesis AllCuspWeightedCompactGram AllCuspWeightedMatrix
open AllCuspCompactLaplacian EffectiveNebentypus ScalarSchwartzOperator SchwartzCompactCutoff
open scoped Topology
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2≠1)

include hχ in
lemma wave_sub (g h : SingularCusp χ→SchwartzMap ℝ ℂ) : wave χ (g-h)=wave χ g-wave χ h :=
  (AllCuspSchwartzExtension.linear χ hχ).map_sub g h

include hχ in
/-- Actual original waves are continuous under convergence of the genuine weighted Fourier data. -/
lemma tendsto_wave_of_weighted (f : ℕ→SingularCusp χ→SchwartzMap ℝ ℂ)
    (g : SingularCusp χ→SchwartzMap ℝ ℂ)
    (hf : Tendsto (fun n=>data χ (f n)) atTop (𝓝 (data χ g))) :
    Tendsto (fun n=>wave χ (f n)) atTop (𝓝 (wave χ g)) := by
  have hd := hf.sub (tendsto_const_nhds (x:=data χ g))
  simp only [sub_self] at hd
  have hr := Complex.continuous_re.continuousAt.tendsto.comp
    (((continuous_form χ).continuousAt.tendsto.comp (hd.prodMk_nhds hd)).const_smul ((2*Real.pi)⁻¹))
  have hn (n : ℕ) : ‖wave χ (f n)-wave χ g‖^2=
      ((2*Real.pi)⁻¹ • form χ (data χ (f n)-data χ g) (data χ (f n)-data χ g)).re := by
    rw [←wave_sub χ hχ,norm_sq_eq_re_inner (𝕜:=ℂ),wave_gram χ hχ]
    have he : data χ (f n-g)=data χ (f n)-data χ g := by
      funext i
      exact SchwartzWeightedL2.linear.map_sub (f n i) (g i)
    rw [he]
    rfl
  have hh : Tendsto (fun n=>‖wave χ (f n)-wave χ g‖^2) atTop (𝓝 (0:ℝ)) := by
    simpa only [Function.comp_def,form_zero_zero,smul_zero,zero_re,←hn] using hr
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq_eq_abs,abs_norm,Real.sqrt_zero] using hh.sqrt

lemma schwartz_shift (g : CompactSmoothL2Tests.space) :
    schwartz (logOp g+g)=lap (5/4) (schwartz g) := by
  ext r
  rw [lap_apply]
  change (-deriv (deriv g.val) r+(1/4:ℂ)*g.val r)+g.val r=
    -deriv (deriv g.val) r+((5/4:ℝ):ℂ)*g.val r
  push_cast
  ring

include hχ in
lemma tendsto_shifted_synthesis (g : SingularCusp χ→SchwartzMap ℝ ℂ) :
    Tendsto (fun n=>synthesis χ (fun i=>logOp (tests χ g n i)+tests χ g n i)) atTop
      (𝓝 (wave χ (fun i=>lap (5/4) (g i)))) := by
  have he (n : ℕ) : synthesis χ (fun i=>logOp (tests χ g n i)+tests χ g n i)=
      wave χ (fun i=>lap (5/4) (approx (g i) n).val) := by
    rw [←AllCuspSchwartzExtension.wave_eq_synthesis χ hχ]
    congr 1
    funext i
    rw [schwartz_shift,schwartz_tests]
  simp_rw [he]
  apply tendsto_wave_of_weighted χ hχ
  apply tendsto_pi_nhds.mpr
  intro i
  exact SchwartzWeightedGraph.tendsto_weighted_lap (5/4) (g i)

include hχ in
/-- Exact original base-resolvent recovery for every full-index genuine Schwartz wave. -/
lemma base_wave_shift (g : SingularCusp χ→SchwartzMap ℝ ℂ) :
    AutomorphicLaplacian.baseResolvent (character χ) (norm_character χ)
      (wave χ (fun i=>lap (5/4) (g i)))=wave χ g := by
  have hl := (AutomorphicLaplacian.baseResolvent (character χ) (norm_character χ)).continuous.continuousAt.tendsto.comp
    (tendsto_shifted_synthesis χ hχ g)
  have he (n : ℕ) : AutomorphicLaplacian.baseResolvent (character χ) (norm_character χ)
      (synthesis χ (fun i=>logOp (tests χ g n i)+tests χ g n i))=approximant χ g n :=
    base_synthesis χ (tests χ g n)
  exact tendsto_nhds_unique (hl.congr' (Filter.Eventually.of_forall he)) (tendsto_wave χ hχ g)

end DirichletWeylBound.AllCuspSchwartzResolvent
