module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ModularHeightCutoff
public import LeanEval.DirichletWeyl.WeylBoundDraft.SmoothHeightCutoffDerivatives
public import LeanEval.DirichletWeyl.WeylBoundDraft.VerticalCoordinateDifferential
public import LeanEval.DirichletWeyl.WeylBoundDraft.MobiusGradient

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ModularHeightCutoffDifferential
open UpperHalfPlane Complex Set Filter Matrix
open ModularHeightCutoff SmoothHeightCutoffDerivatives CompactEuclideanGreen CompactQuotientGreen
open scoped ContDiff Topology

lemma norm_cutoff_le_one {Y : ℝ} (hY : 3 ≤ Y) (z : ℍ) : ‖cutoff Y z‖ ≤ 1 := by
  have h := cutoff_range hY z
  have he : cutoff Y z = ((cutoff Y z).re : ℂ) := by
    apply Complex.ext <;> simp [h.2.2]
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h.1]
  exact h.2.1

lemma coord_eventually {Y : ℝ} (hY : 0 < Y) (z : ℍ) (hz : 1/z.im < Y) :
    coord (cutoff Y) =ᶠ[nhds (z : ℂ)] (fun w : ℂ => (profile (w.im/Y) : ℂ)) := by
  have hc : ContinuousAt (fun w : ℂ => 1/w.im) (z : ℂ) :=
    continuousAt_const.div Complex.continuous_im.continuousAt z.im_pos.ne'
  filter_upwards [upper_open.mem_nhds z.im_pos,hc.eventually (eventually_lt_nhds hz)] with w hw ht
  change cutoff Y (UpperHalfPlane.ofComplex w) = _
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hw,cutoff_eq_height hY (⟨w,hw⟩ : ℍ) ht]
  simp only [tailSeed,profile,Complex.ofReal_sub,Complex.ofReal_one]
  rfl

lemma coordinate_formulas {Y : ℝ} (hY : 0 < Y) (z : ℍ) (hz : 1/z.im < Y) :
    D (coord (cutoff Y)) 1 z = 0 ∧
    D (coord (cutoff Y)) Complex.I z = ((deriv (fun t => profile (t/Y)) z.im : ℝ) : ℂ) ∧
    Delta (cutoff Y) z = -(z.im : ℂ)^2 * ((deriv (deriv (fun t => profile (t/Y))) z.im : ℝ) : ℂ) := by
  have he := coord_eventually hY z hz
  have hf : ContDiff ℝ ∞ (fun t => profile (t/Y)) := smooth_profile.comp (contDiff_id.div_const Y)
  have hd : DifferentiableAt ℝ (fun t => profile (t/Y)) z.im := (hf.differentiable (by simp)).differentiableAt
  constructor
  · rw [(MobiusLaplacian.D_eventually he 1).eq_of_nhds,
      VerticalCoordinateDifferential.D_vertical hd,Complex.one_im,Complex.ofReal_zero,mul_zero]
  constructor
  · rw [(MobiusLaplacian.D_eventually he Complex.I).eq_of_nhds,
      VerticalCoordinateDifferential.D_vertical hd,Complex.I_im,Complex.ofReal_one,mul_one]
    rfl
  · exact (MobiusLaplacian.hypLap_congr he).trans (VerticalCoordinateDifferential.lap_vertical hf _)

lemma fd_coordinate_formulas {Y : ℝ} (hY : 3 ≤ Y) (z : ℍ) (hz : z ∈ ModularGroup.fd) :
    D (coord (cutoff Y)) 1 z = 0 ∧
    D (coord (cutoff Y)) Complex.I z = ((deriv (fun t => profile (t/Y)) z.im : ℝ) : ℂ) ∧
    Delta (cutoff Y) z = -(z.im : ℂ)^2 * ((deriv (deriv (fun t => profile (t/Y))) z.im : ℝ) : ℂ) := by
  have hy : 1/2 ≤ z.im := by nlinarith [ModularGroup.three_le_four_mul_im_sq_of_mem_fd hz,z.im_pos]
  have ht : 1/z.im ≤ 2 := (div_le_iff₀ z.im_pos).mpr (by linarith)
  exact coordinate_formulas (by linarith) z (by linarith)

lemma Delta_invariant {Y : ℝ} (hY : 0 < Y) (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℍ) :
    Delta (cutoff Y) (g • z) = Delta (cutoff Y) z := by
  let a : CongruenceSubgroup.Gamma0 1 := ⟨g,CongruenceSubgroup.Gamma0_mem.mpr (Subsingleton.elim _ _)⟩
  have hA : ∀ h : HyperbolicQuotient.effectiveGamma0 1, ∀ w, cutoff Y (h • w) = cutoff Y w := by
    intro h w
    obtain ⟨b,rfl⟩ := HyperbolicQuotient.gamma0Projection_surjective 1 h
    exact invariant Y b.val w
  exact CompactQuotientGreen.Delta_automorphic 1 ((ModularHeightCutoff.smooth hY).of_le (by simp))
    hA (HyperbolicQuotient.gamma0Projection 1 a) z

lemma energy_invariant {Y : ℝ} (hY : 0 < Y) (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℍ) :
    CompactQuotientEnergy.energyDensity (cutoff Y) (g • z) =
      CompactQuotientEnergy.energyDensity (cutoff Y) z := by
  have hd : DifferentiableAt ℝ (coord (cutoff Y)) (g • z : ℍ) :=
    ((ModularHeightCutoff.smooth hY).contDiffAt (upper_open.mem_nhds (g • z).im_pos)).differentiableAt (by simp)
  have hg : 0 < (g : GL (Fin 2) ℝ).val.det := by
    change 0 < ((Matrix.SpecialLinearGroup.mapGL ℝ g).det : ℝ)
    simp
  have h := MobiusGradient.energyDensity_smul (cutoff Y) (g : GL (Fin 2) ℝ) hg z hd
  have he : (fun w : ℍ => cutoff Y ((g : GL (Fin 2) ℝ) • w)) = cutoff Y := funext (invariant Y g)
  rw [he] at h
  exact h.symm

lemma uniform_bounds : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ Y : ℝ, 3 ≤ Y → ∀ z : ℍ,
    z.im*‖D (coord (cutoff Y)) 1 z‖ ≤ A ∧
    z.im*‖D (coord (cutoff Y)) Complex.I z‖ ≤ A ∧ ‖Delta (cutoff Y) z‖ ≤ B := by
  obtain ⟨A,B,hA,hB,h⟩ := uniform_scaled_bounds
  refine ⟨A,B,hA,hB,?_⟩
  intro Y hY z
  obtain ⟨g,hg⟩ := ModularGroup.exists_smul_mem_fd z
  have he := fd_coordinate_formulas hY (g • z) hg
  have hh := h Y (g • z).im (g • z).im_pos
  have hE : CompactQuotientEnergy.energyDensity (cutoff Y) (g • z) ≤ A^2 := by
    rw [CompactQuotientEnergy.energyDensity,he.1,he.2.1,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),zero_add,
      Complex.norm_real,Real.norm_eq_abs]
    have hp : 0 ≤ (g • z).im * |deriv (fun t => profile (t/Y)) (g • z).im| := by positivity
    have hsq := (sq_le_sq₀ hp hA).mpr hh.1
    nlinarith only [hsq]
  have hL : ‖Delta (cutoff Y) (g • z)‖ ≤ B := by
    rw [he.2.2,norm_mul,norm_neg,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (g • z).im_pos,
      Complex.norm_real,Real.norm_eq_abs]
    exact hh.2
  rw [energy_invariant (by linarith : 0 < Y)] at hE
  rw [Delta_invariant (by linarith : 0 < Y)] at hL
  have hs : (z.im*‖D (coord (cutoff Y)) 1 z‖)^2 +
      (z.im*‖D (coord (cutoff Y)) Complex.I z‖)^2 ≤ A^2 := by
    dsimp only [CompactQuotientEnergy.energyDensity] at hE
    nlinarith only [hE]
  have hp : 0 ≤ z.im*‖D (coord (cutoff Y)) 1 z‖ := by positivity
  have hq : 0 ≤ z.im*‖D (coord (cutoff Y)) Complex.I z‖ := by positivity
  refine ⟨?_,?_,hL⟩
  · nlinarith [sq_nonneg (z.im*‖D (coord (cutoff Y)) Complex.I z‖)]
  · nlinarith [sq_nonneg (z.im*‖D (coord (cutoff Y)) 1 z‖)]

lemma eventually_one_near (z : ℍ) :
    ∀ᶠ Y : ℝ in atTop, coord (cutoff Y) =ᶠ[nhds (z : ℂ)] fun _ => (1 : ℂ) := by
  filter_upwards [eventually_ge_atTop (max 3 (max (1/z.im+1) (z.im+1)))] with Y hY
  have h3 : 3 ≤ Y := (le_max_left _ _).trans hY
  have h1 : 1/z.im < Y := by have := (le_max_left (1/z.im+1) (z.im+1)).trans ((le_max_right _ _).trans hY);linarith
  have h2 : z.im < Y := by have := (le_max_right (1/z.im+1) (z.im+1)).trans ((le_max_right _ _).trans hY);linarith
  have he := coord_eventually (by linarith : 0 < Y) z h1
  have hh := Complex.continuous_im.continuousAt.eventually (eventually_lt_nhds h2)
  filter_upwards [he,hh] with w hw ht
  rw [hw,profile_one ((div_le_one (by linarith : 0 < Y)).mpr ht.le),Complex.ofReal_one]

/-- For each fixed point the actual truncated Laplacian eventually equals the original one;
this follows from local equality, not merely pointwise cutoff convergence. -/
lemma eventually_Delta_mul (F : ℍ → ℂ) (z : ℍ) :
    ∀ᶠ Y : ℝ in atTop, Delta (fun w => cutoff Y w*F w) z = Delta F z := by
  filter_upwards [eventually_one_near z] with Y hY
  apply MobiusLaplacian.hypLap_congr
  filter_upwards [hY] with w hw
  change coord (cutoff Y) w * coord F w = coord F w
  rw [hw,one_mul]

end DirichletWeylBound.ModularHeightCutoffDifferential
