module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactC2Green
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactPoincareLaplacian
public import LeanEval.DirichletWeyl.WeylBoundDraft.PoincareUnfolding

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CompactHyperbolicGreen
open CompactPoincareSeries CompactEuclideanGreen CompactPoincareLaplacian MobiusLaplacian
open MeasureTheory Complex Filter
open scoped ComplexConjugate ContDiff Topology

/-- The coordinate change cancels precisely y² against the genuine hyperbolic density y⁻². -/
theorem lift_height_sq (F : ℂ → ℂ) {w : ℂ} (hw : w ∈ upper) :
    PoincareUnfolding.complexLift (fun z : UpperHalfPlane => (z.im : ℂ)^2 * F z) w = F w := by
  unfold PoincareUnfolding.complexLift
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hw]
  change ((1/w.im)^2 : ℝ) • ((w.im : ℂ)^2 * F w) = F w
  simp only [RCLike.real_smul_eq_coe_mul]
  push_cast
  field_simp [show (w.im : ℂ) ≠ 0 by exact_mod_cast (ne_of_gt hw)]
  rfl

theorem coe_univ : UpperHalfPlane.coe '' Set.univ = upper := by
  rw [Set.image_univ, UpperHalfPlane.range_coe]
  rfl

theorem integral_height_sq (F : ℂ → ℂ) (hF : ∀ w ∉ upper, F w = 0) :
    (∫ z : UpperHalfPlane, (z.im : ℂ)^2 * F z) = ∫ w : ℂ, F w := by
  rw [← setIntegral_univ, PoincareUnfolding.hyperbolic_setIntegral _ _ MeasurableSet.univ, coe_univ]
  calc
    (∫ w in upper, PoincareUnfolding.complexLift (fun z : UpperHalfPlane => (z.im : ℂ)^2 * F z) w) =
        ∫ w in upper, F w := setIntegral_congr_fun upper_open.measurableSet (fun w hw => lift_height_sq F hw)
    _ = ∫ w, F w := setIntegral_eq_integral_of_forall_compl_eq_zero hF

theorem integrable_height_sq {F : ℂ → ℂ} (hF : Integrable F) :
    Integrable (fun z : UpperHalfPlane => (z.im : ℂ)^2 * F z) := by
  rw [← integrableOn_univ, PoincareUnfolding.hyperbolic_integrableOn_iff _ _ MeasurableSet.univ, coe_univ]
  exact hF.integrableOn.congr_fun (fun w hw => (lift_height_sq F hw).symm) upper_open.measurableSet

theorem lap_congr {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) : lap f z = lap g z := by
  rw [lap, lap, ((D_eventually (D_eventually h 1) 1).eq_of_nhds),
    ((D_eventually (D_eventually h I) I).eq_of_nhds)]

theorem lap_zero : lap (fun _ : ℂ => (0 : ℂ)) = fun _ => 0 := by
  funext z
  have hD (v : ℂ) : D (fun _ : ℂ => (0 : ℂ)) v = fun _ => 0 := by
    funext w
    change fderiv ℝ (fun _ : ℂ => (0 : ℂ)) w v = 0
    simp only [fderiv_fun_const, Pi.zero_apply, zero_apply]
  simp only [lap, hD, add_zero, neg_zero]

theorem tsupport_lap_subset (f : ℂ → ℂ) : tsupport (lap f) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport f)
  intro z hz
  by_contra hn
  have he : f =ᶠ[𝓝 z] (fun _ => 0) := notMem_tsupport_iff_eventuallyEq.mp hn
  have h0 := lap_congr he
  rw [lap_zero] at h0
  exact hz h0

theorem support_lap {f : ℂ → ℂ} (hs : SeedSupport f) : SeedSupport (lap f) :=
  ⟨hs.1.of_isClosed_subset (isClosed_tsupport _) (tsupport_lap_subset f),
    (tsupport_lap_subset f).trans hs.2⟩

theorem support_pair {φ : ℂ → ℂ} (hs : SeedSupport φ) (g : ℂ → ℂ) :
    SeedSupport (fun z => φ z * conj (g z)) :=
  ⟨hs.1.mul_right, tsupport_mul_subset_left.trans hs.2⟩

theorem zero_outside {φ : ℂ → ℂ} (hs : SeedSupport φ) {z : ℂ} (hz : z ∉ upper) : φ z = 0 := by
  by_contra hn
  exact hz (hs.2 (subset_tsupport φ hn))

theorem smooth_lap {φ : ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (lap φ) :=
  ((smooth_D (smooth_D hφ 1) 1).add (smooth_D (smooth_D hφ I) I)).neg

/-- Multiplying by a compact seed extends local smoothness to a genuine globally smooth seed. -/
theorem smooth_pair {φ g : ℂ → ℂ} (hs : SeedSupport φ) (hφ : ContDiff ℝ ∞ φ)
    (hg : ContDiffOn ℝ ∞ g upper) : ContDiff ℝ ∞ (fun z => φ z * conj (g z)) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ tsupport φ
  · exact hφ.contDiffAt.mul ((starL' ℝ : ℂ ≃L[ℝ] ℂ).contDiff.contDiffAt.comp z (hg.contDiffAt (upper_open.mem_nhds (hs.2 hz))))
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with w hw
    simpa only [Pi.zero_apply, zero_mul] using congrArg (fun a : ℂ => a * conj (g w)) hw

/-- Weak hyperbolic Green for a compact seed and an actual C² function on H. -/
theorem green {φ g : ℂ → ℂ} (hs : SeedSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hg : ContDiffOn ℝ 2 g upper) :
    Integrable (fun z : UpperHalfPlane => hypLap φ z * conj (g z)) ∧
    Integrable (fun z : UpperHalfPlane => φ z * conj (hypLap g z)) ∧
    (∫ z : UpperHalfPlane, hypLap φ z * conj (g z)) =
      ∫ z : UpperHalfPlane, φ z * conj (hypLap g z) := by
  have hL : (fun z : UpperHalfPlane => hypLap φ z * conj (g z)) =
      (fun z : UpperHalfPlane => (z.im : ℂ)^2 * (lap φ z * conj (g z))) := by
    funext z
    simp [hypLap, mul_assoc]
  have hR : (fun z : UpperHalfPlane => φ z * conj (hypLap g z)) =
      (fun z : UpperHalfPlane => (z.im : ℂ)^2 * (φ z * conj (lap g z))) := by
    funext z
    simp only [hypLap, map_mul, map_pow, conj_ofReal]
    change φ z * ((z.im : ℂ)^2 * conj (lap g z)) = (z.im : ℂ)^2 * (φ z * conj (lap g z))
    ring
  rw [hL, hR]
  have hiL : Integrable (fun z : ℂ => lap φ z * conj (g z)) :=
    integrable_pair (support_lap hs) (smooth_lap hφ).continuous hg.continuousOn
  have hiR : Integrable (fun z : ℂ => φ z * conj (lap g z)) :=
    integrable_pair hs hφ.continuous (CompactC2Green.continuousOn_lap hg)
  refine ⟨integrable_height_sq (F := fun z => lap φ z * conj (g z)) hiL,
    integrable_height_sq (F := fun z => φ z * conj (lap g z)) hiR, ?_⟩
  rw [integral_height_sq _ (fun _ hz => zero_outside (support_pair (support_lap hs) g) hz),
    integral_height_sq _ (fun _ hz => zero_outside (support_pair hs (lap g)) hz)]
  exact CompactC2Green.green hs hφ hg

end DirichletWeylBound.CompactHyperbolicGreen
