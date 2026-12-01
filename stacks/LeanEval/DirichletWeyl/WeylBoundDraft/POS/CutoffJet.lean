module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ModularHeightCutoffCore
public import LeanEval.DirichletWeyl.WeylBoundDraft.MobiusLaplacian
public import LeanEval.DirichletWeyl.WeylBoundDraft.LaplacianProduct
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactQuotientGreen

set_option maxSynthPendingDepth 3

/-!
# Uniform jets of the modular height cutoff

`DirichletWeylBound.ModularHeightCutoff.cutoff Y` is `SL₂(ℤ)`-invariant and equals `1 - s(y/Y - 1)` near the
standard fundamental domain.  We prove that `y ‖∇ c_Y‖` and `Δ c_Y` are bounded uniformly in `Y ≥ 3` and everywhere
on `ℍ`, and that they vanish near a point once `Y` exceeds the height of its fundamental-domain representative.
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS.CutoffJet
open UpperHalfPlane Complex Filter MeasureTheory
open CompactEuclideanGreen CompactQuotientGreen LaplacianProduct MobiusLaplacian HyperbolicQuotient
open ModularHeightCutoff
open scoped Topology ContDiff MatrixGroups

/-- The complex-valued function `u ↦ g (Im u)` on `ℂ`. -/
def hfun (g : ℝ → ℝ) (u : ℂ) : ℂ := ((g u.im : ℝ) : ℂ)

lemma D_hfun {g : ℝ → ℝ} {u : ℂ} (hg : DifferentiableAt ℝ g u.im) (v : ℂ) :
    D (hfun g) v u = ((deriv g u.im * v.im : ℝ) : ℂ) := by
  have h1 : HasFDerivAt (fun u : ℂ => u.im) Complex.imCLM u := Complex.imCLM.hasFDerivAt
  have h2 := hg.hasDerivAt.comp_hasFDerivAt u h1
  have h3 := Complex.ofRealCLM.hasFDerivAt.comp u h2
  have h4 : hfun g = Complex.ofRealCLM ∘ (g ∘ fun u : ℂ => u.im) := rfl
  rw [D, h4, h3.fderiv]
  simp

lemma D_hfun_fun {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (v : ℂ) :
    D (hfun g) v = hfun (fun t => deriv g t * v.im) := by
  funext u
  rw [D_hfun (hg.differentiable (by simp)).differentiableAt]
  rfl

lemma contDiff_deriv_of {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (deriv g) :=
  (contDiff_infty_iff_deriv.mp hg).2

lemma lap_hfun {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (u : ℂ) :
    lap (hfun g) u = -((deriv (deriv g) u.im : ℝ) : ℂ) := by
  have hg' : Differentiable ℝ (deriv g) := (contDiff_deriv_of hg).differentiable (by simp)
  have hk (v : ℂ) : DifferentiableAt ℝ (fun t => deriv g t * v.im) u.im :=
    (hg'.differentiableAt).mul_const _
  simp only [lap, D_hfun_fun hg]
  rw [D_hfun (hk 1), D_hfun (hk Complex.I)]
  simp [deriv_mul_const (hg'.differentiableAt)]

/-! ### The profile `t ↦ 1 - s(t/Y - 1)` -/

/-- Height profile of the cutoff: `1 - s(t/Y - 1)` with `s = Real.smoothTransition`. -/
def prof (Y t : ℝ) : ℝ := 1 - Real.smoothTransition (t / Y - 1)

lemma contDiff_prof (Y : ℝ) : ContDiff ℝ ∞ (prof Y) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_id.div_const Y).sub contDiff_const))

lemma sigma_deriv_zero (U : Set ℝ) (hU : IsOpen U) (c : ℝ)
    (h : ∀ s ∈ U, Real.smoothTransition s = c) (t : ℝ) (ht : t ∈ U) :
    deriv Real.smoothTransition t = 0 ∧ deriv (deriv Real.smoothTransition) t = 0 := by
  have h1 : ∀ s ∈ U, deriv Real.smoothTransition s = 0 := by
    intro s hs
    have : Real.smoothTransition =ᶠ[𝓝 s] fun _ => c :=
      Filter.eventually_of_mem (hU.mem_nhds hs) fun r hr => h r hr
    rw [this.deriv_eq]; simp
  refine ⟨h1 t ht, ?_⟩
  have : deriv Real.smoothTransition =ᶠ[𝓝 t] fun _ => 0 :=
    Filter.eventually_of_mem (hU.mem_nhds ht) fun r hr => h1 r hr
  rw [this.deriv_eq]; simp

lemma sigma_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, |deriv Real.smoothTransition t| ≤ C ∧
    |deriv (deriv Real.smoothTransition) t| ≤ C ∧
    (t ∉ Set.Icc (0:ℝ) 1 → deriv Real.smoothTransition t = 0 ∧
      deriv (deriv Real.smoothTransition) t = 0) := by
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have h1 : Continuous (deriv Real.smoothTransition) := (contDiff_deriv_of hs).continuous
  have h2 : Continuous (deriv (deriv Real.smoothTransition)) :=
    (contDiff_deriv_of (contDiff_deriv_of hs)).continuous
  obtain ⟨C1, hC1⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn h1.continuousOn
  obtain ⟨C2, hC2⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn h2.continuousOn
  have hv : ∀ t, t ∉ Set.Icc (0:ℝ) 1 → deriv Real.smoothTransition t = 0 ∧
      deriv (deriv Real.smoothTransition) t = 0 := by
    intro t ht
    rcases lt_or_ge t 0 with h | h
    · exact sigma_deriv_zero (Set.Iio 0) isOpen_Iio 0
        (fun s hs => Real.smoothTransition.zero_of_nonpos (le_of_lt hs)) t h
    · have h' : 1 < t := by
        by_contra h'
        exact ht ⟨h, not_lt.mp h'⟩
      exact sigma_deriv_zero (Set.Ioi 1) isOpen_Ioi 1
        (fun s hs => Real.smoothTransition.one_of_one_le (le_of_lt hs)) t h'
  refine ⟨max (max C1 C2) 0, le_max_right _ _, fun t => ?_⟩
  by_cases ht : t ∈ Set.Icc (0:ℝ) 1
  · refine ⟨?_, ?_, fun h => absurd ht h⟩
    · have := hC1 t ht
      rw [Real.norm_eq_abs] at this
      exact this.trans ((le_max_left _ _).trans (le_max_left _ _))
    · have := hC2 t ht
      rw [Real.norm_eq_abs] at this
      exact this.trans ((le_max_right _ _).trans (le_max_left _ _))
  · refine ⟨?_, ?_, hv t⟩
    · rw [(hv t ht).1]; simp
    · rw [(hv t ht).2]; simp

lemma deriv_prof {Y : ℝ} (hY : 0 < Y) (t : ℝ) :
    deriv (prof Y) t = -(deriv Real.smoothTransition (t / Y - 1) / Y) := by
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have h1 : HasDerivAt (fun t : ℝ => t / Y - 1) (1 / Y) t := by
    simpa using ((hasDerivAt_id t).div_const Y).sub_const 1
  have h2 := ((hs.differentiable (by simp)) (t / Y - 1)).hasDerivAt.comp t h1
  have h3 := h2.const_sub 1
  change deriv (fun x => 1 - (Real.smoothTransition ∘ fun t => t / Y - 1) x) t = _
  rw [h3.deriv]
  ring

lemma deriv_deriv_prof {Y : ℝ} (hY : 0 < Y) (t : ℝ) :
    deriv (deriv (prof Y)) t = -(deriv (deriv Real.smoothTransition) (t / Y - 1) / Y ^ 2) := by
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hs' : Differentiable ℝ (deriv Real.smoothTransition) :=
    (contDiff_deriv_of hs).differentiable (by simp)
  have h1 : HasDerivAt (fun t : ℝ => t / Y - 1) (1 / Y) t := by
    simpa using ((hasDerivAt_id t).div_const Y).sub_const 1
  have h2 := (hs' (t / Y - 1)).hasDerivAt.comp t h1
  have h3 := (h2.div_const Y).neg
  have : deriv (prof Y) = fun t => -(deriv Real.smoothTransition (t / Y - 1) / Y) :=
    funext (deriv_prof hY)
  have h4 : HasDerivAt (fun t => -(deriv Real.smoothTransition (t / Y - 1) / Y))
      (-(deriv (deriv Real.smoothTransition) (t / Y - 1) * (1 / Y) / Y)) t := h3
  rw [this, h4.deriv]
  field_simp

/-- Uniform bounds of the profile jets. -/
lemma prof_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℝ, 0 < Y → ∀ y : ℝ, 0 < y →
    y * |deriv (prof Y) y| ≤ C ∧ y ^ 2 * |deriv (deriv (prof Y)) y| ≤ C ∧
    (y < Y → deriv (prof Y) y = 0 ∧ deriv (deriv (prof Y)) y = 0) := by
  obtain ⟨C, hC, h⟩ := sigma_bound
  refine ⟨4 * C, by positivity, fun Y hY y hy => ?_⟩
  have hyY : 0 < y / Y := div_pos hy hY
  have hz : y / Y ≤ 2 ∨ 2 < y / Y := le_or_gt _ _
  have hvan : y / Y < 1 → deriv Real.smoothTransition (y / Y - 1) = 0 ∧
      deriv (deriv Real.smoothTransition) (y / Y - 1) = 0 := by
    intro h1
    exact (h _).2.2 (fun hh => by linarith [hh.1])
  refine ⟨?_, ?_, fun hlt => ?_⟩
  · rw [deriv_prof hY]
    rcases hz with hz | hz
    · calc y * |-(deriv Real.smoothTransition (y / Y - 1) / Y)|
          = (y / Y) * |deriv Real.smoothTransition (y / Y - 1)| := by
            rw [abs_neg, abs_div, abs_of_pos hY]; field_simp
        _ ≤ 2 * C := mul_le_mul hz (h _).1 (abs_nonneg _) (by norm_num)
        _ ≤ 4 * C := by linarith
    · have := ((h (y / Y - 1)).2.2 (fun hh => by linarith [hh.2])).1
      rw [this]; simp; positivity
  · rw [deriv_deriv_prof hY]
    rcases hz with hz | hz
    · calc y ^ 2 * |-(deriv (deriv Real.smoothTransition) (y / Y - 1) / Y ^ 2)|
          = (y / Y) ^ 2 * |deriv (deriv Real.smoothTransition) (y / Y - 1)| := by
            rw [abs_neg, abs_div, abs_of_pos (by positivity : 0 < Y ^ 2)]; field_simp
        _ ≤ 2 ^ 2 * C := mul_le_mul (pow_le_pow_left₀ hyY.le hz 2) (h _).2.1 (abs_nonneg _) (by norm_num)
        _ = 4 * C := by norm_num
    · have := ((h (y / Y - 1)).2.2 (fun hh => by linarith [hh.2])).2
      rw [this]; simp; positivity
  · have h1 : y / Y < 1 := (div_lt_one hY).mpr hlt
    obtain ⟨a, b⟩ := hvan h1
    rw [deriv_prof hY, deriv_deriv_prof hY, a, b]; simp

/-! ### Local form of the cutoff and invariance transfer -/

/-- The cutoff in the standard complex coordinate. -/
abbrev cc (Y : ℝ) : ℂ → ℂ := coord (cutoff Y)

lemma cc_eq_hfun {Y : ℝ} (hY : 0 < Y) {u : ℂ} (hu : 1 / Y < u.im) : cc Y u = hfun (prof Y) u := by
  have hpos : 0 < u.im := lt_trans (by positivity) hu
  have h1 : 1 / u.im < Y := by
    rw [div_lt_iff₀ hpos]
    have := (div_lt_iff₀ hY).mp (by simpa using hu : 1 / Y < u.im)
    linarith
  have := cutoff_eq_height hY (UpperHalfPlane.ofComplex u) (by
    rwa [UpperHalfPlane.ofComplex_apply_of_im_pos hpos])
  rw [cc, coord, this, UpperHalfPlane.ofComplex_apply_of_im_pos hpos]
  simp [tailSeed, hfun, prof]

lemma cc_comp_mobius (Y : ℝ) (σ : SL2) {z : ℂ} (hz : z ∈ CompactPoincareSeries.upper) :
    cc Y ∘ PoincareSeries.mobius σ =ᶠ[𝓝 z] cc Y := by
  filter_upwards [upper_open.mem_nhds hz] with w hw
  change cutoff Y (UpperHalfPlane.ofComplex (PoincareSeries.mobius σ w)) =
    cutoff Y (UpperHalfPlane.ofComplex w)
  have hh : UpperHalfPlane.ofComplex (PoincareSeries.mobius σ w) =
      σ • UpperHalfPlane.ofComplex w := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hw]
    exact (PoincareSeries.coe_smul_eq_mobius σ ⟨w, hw⟩).symm
  rw [hh]
  exact ModularHeightCutoff.invariant Y σ _

/-- Transfer of the Laplacian and the gradient along an invariance under a Möbius map. -/
lemma transfer (σ : SL2) (ψ : ℂ → ℂ) {z : ℂ} (hz : z ∈ CompactPoincareSeries.upper)
    (hψ : ContDiffAt ℝ 2 ψ (PoincareSeries.mobius σ z))
    (hinv : ψ ∘ PoincareSeries.mobius σ =ᶠ[𝓝 z] ψ) :
    hypLap ψ z = hypLap ψ (PoincareSeries.mobius σ z) ∧
    z.im * ‖fderiv ℝ ψ z‖ ≤
      (PoincareSeries.mobius σ z).im * ‖fderiv ℝ ψ (PoincareSeries.mobius σ z)‖ := by
  constructor
  · rw [← hypLap_mobius σ hz hψ]
    exact (hypLap_congr hinv).symm
  · have hder := ((hasDerivAt_mobius σ hz).hasFDerivAt).restrictScalars ℝ
    have hc := (hψ.differentiableAt (by norm_num)).hasFDerivAt.comp z hder
    set m' : ℂ := 1 / ((σ 1 0 : ℂ) * z + (σ 1 1 : ℂ)) ^ 2 with hm'
    have hf : fderiv ℝ ψ z = (fderiv ℝ ψ (PoincareSeries.mobius σ z)).comp
        ((ContinuousLinearMap.toSpanSingleton ℂ m').restrictScalars ℝ) := by
      rw [← hinv.fderiv_eq]
      exact hc.fderiv
    have hn : ‖fderiv ℝ ψ z‖ ≤ ‖fderiv ℝ ψ (PoincareSeries.mobius σ z)‖ * ‖m'‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
      rw [hf]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.toSpanSingleton_apply]
      calc ‖(fderiv ℝ ψ (PoincareSeries.mobius σ z)) (u • m')‖
          ≤ ‖fderiv ℝ ψ (PoincareSeries.mobius σ z)‖ * ‖u • m'‖ := ContinuousLinearMap.le_opNorm _ _
        _ = _ := by rw [smul_eq_mul, norm_mul]; ring
    have him : (PoincareSeries.mobius σ z).im = z.im * ‖m'‖ := by
      have hi := PoincareSeries.im_smul_eq_div_norm_sq σ (⟨z, hz⟩ : UpperHalfPlane)
      have h2 : (PoincareSeries.mobius σ z).im = z.im / ‖(σ 1 0 : ℂ) * z + (σ 1 1 : ℂ)‖ ^ 2 := by
        have := coe_mobius σ ⟨z, hz⟩
        rw [show (PoincareSeries.mobius σ z) = ((σ • (⟨z, hz⟩ : UpperHalfPlane) : UpperHalfPlane) : ℂ) from this]
        exact hi
      rw [h2]
      rw [hm']
      simp only [norm_div, norm_one, norm_pow]
      ring
    rw [him]
    calc z.im * ‖fderiv ℝ ψ z‖ ≤ z.im * (‖fderiv ℝ ψ (PoincareSeries.mobius σ z)‖ * ‖m'‖) :=
          mul_le_mul_of_nonneg_left hn (le_of_lt hz)
      _ = _ := by ring

lemma fderiv_hfun_norm_le {g : ℝ → ℝ} {u : ℂ} (hg : DifferentiableAt ℝ g u.im) :
    ‖fderiv ℝ (hfun g) u‖ ≤ |deriv g u.im| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v => ?_
  have h := D_hfun hg v
  change ‖D (hfun g) v u‖ ≤ _
  rw [h, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  have : |v.im| ≤ ‖v‖ := Complex.abs_im_le_norm v
  nlinarith [abs_nonneg (deriv g u.im)]

lemma fd_im_ge {w : UpperHalfPlane} (hw : w ∈ ModularGroup.fd) : 1 / 2 ≤ w.im := by
  have h := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hw
  nlinarith [w.im_pos]

/-- Near a point of the fundamental domain, the cutoff is the explicit height profile. -/
lemma cc_eventually_hfun {Y : ℝ} (hY : 3 ≤ Y) {w : UpperHalfPlane} (hw : w ∈ ModularGroup.fd) :
    cc Y =ᶠ[𝓝 (w : ℂ)] hfun (prof Y) := by
  have h1 : 1 / Y < (w : ℂ).im := by
    have := fd_im_ge hw
    have h3 : 1 / Y ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hY
    change 1 / Y < w.im
    linarith
  have hopen : IsOpen {u : ℂ | 1 / Y < u.im} := isOpen_lt continuous_const Complex.continuous_im
  filter_upwards [hopen.mem_nhds h1] with u hu
  exact cc_eq_hfun (by linarith) hu

/-- **Uniform jet bounds of the modular height cutoff**: `Δ c_Y` and `y ‖∇ c_Y‖` are bounded independently of
`Y ≥ 3` and of the point. -/
theorem jet_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℝ, 3 ≤ Y → ∀ z : UpperHalfPlane,
    ‖hypLap (cc Y) z‖ ≤ C ∧ z.im * ‖fderiv ℝ (cc Y) z‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := prof_bound
  refine ⟨C, hC, fun Y hY z => ?_⟩
  have hY0 : 0 < Y := by linarith
  obtain ⟨σ, hσ⟩ := ModularGroup.exists_smul_mem_fd z
  set w : UpperHalfPlane := σ • z with hwdef
  have hwm : PoincareSeries.mobius σ (z : ℂ) = (w : ℂ) := coe_mobius σ z
  have hsm : ContDiffAt ℝ 2 (cc Y) (w : ℂ) := by
    have := ((ModularHeightCutoff.smooth hY0).contDiffAt (upper_open.mem_nhds w.im_pos))
    exact this.of_le (by simp)
  obtain ⟨h1, h2⟩ := transfer σ (cc Y) z.im_pos (by rwa [hwm]) (cc_comp_mobius Y σ z.im_pos)
  rw [hwm] at h1 h2
  have hev := cc_eventually_hfun hY hσ
  have hwim := w.im_pos
  have hprof : ContDiff ℝ ∞ (prof Y) := contDiff_prof Y
  obtain ⟨hb1, hb2, -⟩ := h Y hY0 w.im hwim
  constructor
  · rw [show hypLap (cc Y) (z : ℂ) = hypLap (hfun (prof Y)) (w : ℂ) from h1.trans (hypLap_congr hev)]
    rw [hypLap, lap_hfun hprof, norm_mul, norm_neg, norm_pow, Complex.norm_real, Complex.norm_real]
    simpa [Real.norm_eq_abs, abs_pow, sq_abs] using hb2
  · refine h2.trans ?_
    rw [hev.fderiv_eq]
    calc (w : ℂ).im * ‖fderiv ℝ (hfun (prof Y)) (w : ℂ)‖
        ≤ w.im * |deriv (prof Y) w.im| :=
          mul_le_mul_of_nonneg_left (fderiv_hfun_norm_le
            ((hprof.differentiable (by simp)).differentiableAt)) hwim.le
      _ ≤ C := hb1

/-- Once `Y` exceeds the height of a fundamental-domain representative, `c_Y` is locally constant `1`. -/
theorem eventually_one (z : UpperHalfPlane) : ∃ Y0 : ℝ, 3 ≤ Y0 ∧ ∀ Y : ℝ, Y0 ≤ Y →
    cc Y =ᶠ[𝓝 (z : ℂ)] fun _ => (1 : ℂ) := by
  obtain ⟨σ, hσ⟩ := ModularGroup.exists_smul_mem_fd z
  set w : UpperHalfPlane := σ • z with hwdef
  have hwm : PoincareSeries.mobius σ (z : ℂ) = (w : ℂ) := coe_mobius σ z
  refine ⟨max 3 (w.im + 1), le_max_left _ _, fun Y hY => ?_⟩
  have hY3 : 3 ≤ Y := (le_max_left _ _).trans hY
  have hYw : w.im + 1 ≤ Y := (le_max_right _ _).trans hY
  have hev := cc_eventually_hfun hY3 hσ
  have hone : hfun (prof Y) =ᶠ[𝓝 (w : ℂ)] fun _ => (1 : ℂ) := by
    have hopen : IsOpen {u : ℂ | u.im < Y} := isOpen_lt Complex.continuous_im continuous_const
    filter_upwards [hopen.mem_nhds (show (w : ℂ).im < Y by change w.im < Y; linarith)] with u hu
    have : Real.smoothTransition (u.im / Y - 1) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by
        have := (div_lt_one (by linarith : 0 < Y)).mpr hu; linarith)
    simp [hfun, prof, this]
  have h1 : cc Y =ᶠ[𝓝 (w : ℂ)] fun _ => (1 : ℂ) := hev.trans hone
  have hcont : ContinuousAt (PoincareSeries.mobius σ) (z : ℂ) :=
    (smooth_mobius σ z.im_pos (k := 1)).continuousAt
  have h2 : ∀ᶠ u in 𝓝 (z : ℂ), cc Y (PoincareSeries.mobius σ u) = 1 := by
    have := hcont.eventually (by rw [hwm]; exact h1 : ∀ᶠ u in 𝓝 (PoincareSeries.mobius σ (z : ℂ)),
      cc Y u = 1)
    exact this
  filter_upwards [h2, cc_comp_mobius Y σ z.im_pos] with u hu1 hu2
  exact (hu2.symm.trans hu1)

/-! ### The cutoff error term -/

/-- The hyperbolic gradient norm `y ‖∇F‖` of `F : ℍ → ℂ` (in the coordinates `coord F` on the upper half plane). -/
def _root_.DirichletWeylBound.POS.hypGradNorm (F : ℍ → ℂ) (z : ℍ) : ℂ := ((z.im * ‖fderiv ℝ (coord F) (z : ℂ)‖ : ℝ) : ℂ)

lemma norm_D_le (f : ℂ → ℂ) (v z : ℂ) : ‖D f v z‖ ≤ ‖fderiv ℝ f z‖ * ‖v‖ :=
  (fderiv ℝ f z).le_opNorm v

lemma coord_mul (c F : ℍ → ℂ) : coord (fun w => c w * F w) = fun u => coord c u * coord F u := by
  funext u; rfl

lemma contDiffAt_two_of {F : ℍ → ℂ} (hsm : ContDiffOn ℝ ∞ (coord F) CompactPoincareSeries.upper)
    (z : ℍ) : ContDiffAt ℝ 2 (coord F) (z : ℂ) :=
  ((hsm.contDiffAt (upper_open.mem_nhds z.im_pos)).of_le (by simp))

/-- Exact product formula for the cutoff error. -/
lemma cutoff_error_eq {Y : ℝ} (hY : 3 ≤ Y) {F : ℍ → ℂ}
    (hsm : ContDiffOn ℝ ∞ (coord F) CompactPoincareSeries.upper) (z : ℍ) :
    Delta (fun w => cutoff Y w * F w) z - cutoff Y z * Delta F z =
      hypLap (cc Y) z * F z - 2 * (z.im : ℂ) ^ 2 *
        (D (cc Y) 1 z * D (coord F) 1 z + D (cc Y) Complex.I z * D (coord F) Complex.I z) := by
  have hcc : ContDiffAt ℝ 2 (cc Y) (z : ℂ) := by
    have := ((ModularHeightCutoff.smooth (by linarith : 0 < Y)).contDiffAt
      (upper_open.mem_nhds z.im_pos))
    exact this.of_le (by simp)
  have hF := contDiffAt_two_of hsm z
  rw [Delta, coord_mul, hypLap, lap_mul hcc hF]
  simp only [Delta, hypLap, cc, coord_coe, UpperHalfPlane.coe_im]
  ring

/-- **Bound of the cutoff error** by the function and its hyperbolic gradient, uniformly in `Y ≥ 3`. -/
theorem cutoff_error_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℝ, 3 ≤ Y → ∀ F : ℍ → ℂ,
    ContDiffOn ℝ ∞ (coord F) CompactPoincareSeries.upper → ∀ z : ℍ,
    ‖Delta (fun w => cutoff Y w * F w) z - cutoff Y z * Delta F z‖ ≤
      C * (‖F z‖ + ‖hypGradNorm F z‖) := by
  obtain ⟨C, hC, h⟩ := jet_bound
  refine ⟨4 * C + C, by positivity, fun Y hY F hsm z => ?_⟩
  rw [cutoff_error_eq hY hsm]
  obtain ⟨h1, h2⟩ := h Y hY z
  set a := ‖fderiv ℝ (cc Y) (z : ℂ)‖
  set b := ‖fderiv ℝ (coord F) (z : ℂ)‖
  have hy := z.im_pos
  have hg : ‖hypGradNorm F z‖ = z.im * b := by
    rw [hypGradNorm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hD (v : ℂ) (hv : ‖v‖ = 1) : ‖D (cc Y) v z * D (coord F) v z‖ ≤ a * b := by
    rw [norm_mul]
    have := norm_D_le (cc Y) v z
    have := norm_D_le (coord F) v z
    rw [hv, mul_one] at *
    exact mul_le_mul ‹_› ‹_› (norm_nonneg _) (by positivity)
  have hs : ‖D (cc Y) 1 z * D (coord F) 1 z + D (cc Y) Complex.I z * D (coord F) Complex.I z‖ ≤ 2 * (a * b) := by
    refine (norm_add_le _ _).trans ?_
    linarith [hD 1 (by simp), hD Complex.I (by simp)]
  have hab : z.im ^ 2 * (a * b) ≤ C * (z.im * b) := by
    have : z.im ^ 2 * (a * b) = (z.im * a) * (z.im * b) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  calc _ ≤ ‖hypLap (cc Y) (z : ℂ) * F z‖ + ‖2 * (z.im : ℂ) ^ 2 *
        (D (cc Y) 1 z * D (coord F) 1 z + D (cc Y) Complex.I z * D (coord F) Complex.I z)‖ :=
        norm_sub_le _ _
    _ ≤ C * ‖F z‖ + 4 * (C * (z.im * b)) := by
        gcongr
        · rw [norm_mul]; exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        · rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy]
          have : ‖(2 : ℂ)‖ = 2 := by simp
          rw [this]
          calc 2 * z.im ^ 2 * ‖_‖ ≤ 2 * z.im ^ 2 * (2 * (a * b)) :=
                mul_le_mul_of_nonneg_left hs (by positivity)
            _ = 4 * (z.im ^ 2 * (a * b)) := by ring
            _ ≤ _ := by linarith
    _ ≤ _ := by rw [hg]; nlinarith [norm_nonneg (F z), mul_nonneg hy.le (norm_nonneg (fderiv ℝ (coord F) (z : ℂ)))]

/-- Eventually (in `Y`) the cutoff does not affect `Δ (c_Y F)` at a given point. -/
theorem cutoff_error_eventually_zero {F : ℍ → ℂ} (z : ℍ) :
    ∃ Y0 : ℝ, 3 ≤ Y0 ∧ ∀ Y : ℝ, Y0 ≤ Y →
      cutoff Y z = 1 ∧ Delta (fun w => cutoff Y w * F w) z = Delta F z := by
  obtain ⟨Y0, h3, h⟩ := eventually_one z
  refine ⟨Y0, h3, fun Y hY => ?_⟩
  have h1 := h Y hY
  refine ⟨?_, ?_⟩
  · simpa [cc, coord] using h1.self_of_nhds
  · rw [Delta, Delta]
    refine hypLap_congr ?_
    rw [coord_mul]
    filter_upwards [h1] with u hu
    simp [hu]

end DirichletWeylBound.POS.CutoffJet
