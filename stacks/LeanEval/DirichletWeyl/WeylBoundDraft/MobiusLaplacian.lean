module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ConformalLaplacian

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.MobiusLaplacian
open HyperbolicQuotient CompactPoincareSeries CompactEuclideanGreen ConformalLaplacian
open Complex Filter
open scoped Topology ContDiff MatrixGroups

theorem smooth_mobius (g : SL2) {z : ℂ} (hz : z ∈ upper) {k : WithTop ℕ∞} :
    ContDiffAt ℂ k (PoincareSeries.mobius g) z := by
  unfold PoincareSeries.mobius
  exact ((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const).div
    ((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const)
    (PoincareSeries.denominator_ne_zero g ⟨z, hz⟩)

theorem hasDerivAt_mobius (g : SL2) {z : ℂ} (hz : z ∈ upper) :
    HasDerivAt (PoincareSeries.mobius g) (1 / ((g 1 0 : ℂ)*z+(g 1 1 : ℂ))^2) z := by
  have hdet : (g 0 0 : ℂ)*(g 1 1 : ℂ)-(g 0 1 : ℂ)*(g 1 0 : ℂ)=1 := by
    exact_mod_cast (show g 0 0*g 1 1-g 0 1*g 1 0=1 by simpa only [Matrix.det_fin_two] using g.property)
  refine ((((hasDerivAt_id z).const_mul (g 0 0 : ℂ)).add_const (g 0 1 : ℂ)).div
    (((hasDerivAt_id z).const_mul (g 1 0 : ℂ)).add_const (g 1 1 : ℂ))
    (PoincareSeries.denominator_ne_zero g ⟨z, hz⟩)).congr_deriv ?_
  simp only [id_eq, mul_one]
  congr 1
  linear_combination hdet

theorem coe_mobius (g : SL2) (z : UpperHalfPlane) :
    PoincareSeries.mobius g z = (g • z : UpperHalfPlane) := by
  simpa [PoincareSeries.mobius] using (UpperHalfPlane.coe_specialLinearGroup_apply g z).symm

theorem hypLap_mobius (g : SL2) {f : ℂ → ℂ} {z : ℂ} (hz : z ∈ upper)
    (hf : ContDiffAt ℝ 2 f (PoincareSeries.mobius g z)) :
    hypLap (f ∘ PoincareSeries.mobius g) z = hypLap f (PoincareSeries.mobius g z) := by
  rw [hypLap, lap_comp hf (smooth_mobius g hz), (hasDerivAt_mobius g hz).deriv]
  have him : (PoincareSeries.mobius g z).im = z.im / ‖((g 1 0 : ℂ)*z+(g 1 1 : ℂ))‖^2 := by
    have hi := PoincareSeries.im_smul_eq_div_norm_sq g (⟨z,hz⟩ : UpperHalfPlane)
    change (PoincareSeries.mobius g (⟨z,hz⟩ : UpperHalfPlane)).im = _
    rw [coe_mobius]
    exact hi
  rw [hypLap, him]
  simp only [norm_div, norm_one, norm_pow, RCLike.real_smul_eq_coe_mul]
  push_cast
  ring_nf
  exact mul_right_comm _ _ _

/-- Local equality preserves actual directional derivatives. -/
theorem D_eventually {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) (v : ℂ) :
    D f v =ᶠ[𝓝 z] D g v :=
  h.fderiv.mono (fun _ hw => congrArg (fun L : ℂ →L[ℝ] ℂ => L v) hw)

theorem hypLap_congr {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) :
    hypLap f z = hypLap g z := by
  rw [hypLap, hypLap, lap, lap, ((D_eventually (D_eventually h 1) 1).eq_of_nhds),
    ((D_eventually (D_eventually h I) I).eq_of_nhds)]

/-- Exact covariance of each genuine group term, independent of representatives. -/
theorem hypLap_term (q : ℕ) {φ : ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (g : effectiveGamma0 q) {z : ℂ} (hz : z ∈ upper) :
    hypLap (fun w => term q φ g (UpperHalfPlane.ofComplex w)) z =
      term q (hypLap φ) g (UpperHalfPlane.ofComplex z) := by
  obtain ⟨a,rfl⟩ := gamma0Projection_surjective q g
  have he : (fun w => term q φ (gamma0Projection q a) (UpperHalfPlane.ofComplex w)) =ᶠ[𝓝 z]
      φ ∘ PoincareSeries.mobius a.val := by
    filter_upwards [upper_open.mem_nhds hz] with w hw
    change φ (a.val • UpperHalfPlane.ofComplex w : UpperHalfPlane) = φ (PoincareSeries.mobius a.val w)
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hw]
    rw [coe_mobius a.val (⟨w,hw⟩ : UpperHalfPlane)]
  rw [hypLap_congr he, hypLap_mobius a.val hz (hφ.of_le (by simp)).contDiffAt]
  change hypLap φ (PoincareSeries.mobius a.val z) = hypLap φ (a.val • UpperHalfPlane.ofComplex z : UpperHalfPlane)
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz, coe_mobius a.val ⟨z,hz⟩]

end DirichletWeylBound.MobiusLaplacian
