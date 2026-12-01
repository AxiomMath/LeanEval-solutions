module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.CuspSplit
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.CuspGradFar
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.CuspHessMain
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineProjectedKernelDifferential
public import LeanEval.DirichletWeyl.WeylBoundDraft.MobiusLaplacian
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.MobiusKernelDeriv

set_option maxSynthPendingDepth 3

/-!
# EQ-D2c leaf A: the gradient cusp split of the theta kernel (abstract machinery)

`GradSplitFn f A B C c Y` is the shape of `IsCuspGradSplit` (fixed exponent `k = 4`) for the `z`-derivative
`gradD f z τ` (in `ℂ`-coordinates) of a kernel `f z τ`; `HasGradSplit f` is its existential closure together with
differentiability in `z`, and is closed under finite linear combinations.  The analytic input is the `z`-derivative
of the Poisson split of the abstract lattice sum `CuspParam.thetaAbs` (`thetaAbs_grad_near`, `thetaAbs_grad_far`).
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS
open UpperHalfPlane Complex MeasureTheory Set Filter
open scoped MatrixGroups

namespace CuspSplit

/-- The `z`-derivative (in `ℂ`-coordinates) of a kernel `f z τ` on `ℍ × ℍ`. -/
def gradD (f : ℍ → ℍ → ℂ) (z τ : ℍ) : ℂ →L[ℝ] ℂ :=
  fderiv ℝ (fun x : ℂ => f (UpperHalfPlane.ofComplex x) τ) (z : ℂ)

/-- Gradient cusp-split shape (exponent `k = 4`). -/
def GradSplitFn (f : ℍ → ℍ → ℂ) (A B : ℍ → (ℂ →L[ℝ] ℂ)) (C c Y : ℝ) : Prop :=
  0 ≤ C ∧ 0 < c ∧
  (∀ τ ∈ ModularGroup.fdo, ‖A τ‖ ≤ C * τ.im ^ 4) ∧
  (∀ τ ∈ ModularGroup.fdo, ‖B τ‖ ≤ C * τ.im ^ 4) ∧
  (∀ z : ℍ, Y ≤ z.im → ∀ τ ∈ ModularGroup.fdo, τ.im ≤ z.im →
    z.im * ‖gradD f z τ - A τ - z.im • B τ‖ ≤ C * τ.im ^ 4 * Real.exp (-c * z.im)) ∧
  (∀ z : ℍ, Y ≤ z.im → ∀ τ ∈ ModularGroup.fdo, z.im < τ.im →
    z.im * ‖gradD f z τ‖ ≤ C * (z.im * τ.im) ^ 4)

/-- Differentiable in `z` and admits a gradient cusp split. -/
def HasGradSplit (f : ℍ → ℍ → ℂ) : Prop :=
  (∀ τ z : ℍ, DifferentiableAt ℝ (fun x : ℂ => f (UpperHalfPlane.ofComplex x) τ) (z : ℂ)) ∧
  ∃ A B C c Y, GradSplitFn f A B C c Y

theorem GradSplitFn.mono {f A B C c Y} (h : GradSplitFn f A B C c Y) {C' c' Y' : ℝ}
    (hC : C ≤ C') (hc' : 0 < c') (hc : c' ≤ c) (hY : Y ≤ Y') : GradSplitFn f A B C' c' Y' := by
  obtain ⟨h0, hc0, hA, hB, hn, hf⟩ := h
  refine ⟨h0.trans hC, hc', fun τ hτ => (hA τ hτ).trans ?_, fun τ hτ => (hB τ hτ).trans ?_,
    fun z hz τ hτ hle => (hn z (hY.trans hz) τ hτ hle).trans ?_,
    fun z hz τ hτ hlt => (hf z (hY.trans hz) τ hτ hlt).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right hC (by positivity)
  · exact mul_le_mul_of_nonneg_right hC (by positivity)
  · have : Real.exp (-c * z.im) ≤ Real.exp (-c' * z.im) :=
      Real.exp_le_exp.mpr (by nlinarith [z.im_pos])
    have hp : 0 ≤ τ.im ^ 4 := by positivity
    calc C * τ.im ^ 4 * Real.exp (-c * z.im) ≤ C' * τ.im ^ 4 * Real.exp (-c * z.im) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hp) (Real.exp_pos _).le
      _ ≤ C' * τ.im ^ 4 * Real.exp (-c' * z.im) :=
          mul_le_mul_of_nonneg_left this (mul_nonneg (h0.trans hC) hp)
  · exact mul_le_mul_of_nonneg_right hC (by positivity)

theorem gradD_add {f g : ℍ → ℍ → ℂ} (hf : ∀ τ z : ℍ, DifferentiableAt ℝ (fun x : ℂ => f (UpperHalfPlane.ofComplex x) τ) (z : ℂ))
    (hg : ∀ τ z : ℍ, DifferentiableAt ℝ (fun x : ℂ => g (UpperHalfPlane.ofComplex x) τ) (z : ℂ)) (z τ : ℍ) :
    gradD (fun z τ => f z τ + g z τ) z τ = gradD f z τ + gradD g z τ :=
  fderiv_add (hf τ z) (hg τ z)

theorem gradD_smul {f : ℍ → ℍ → ℂ} (a : ℂ)
    (hf : ∀ τ z : ℍ, DifferentiableAt ℝ (fun x : ℂ => f (UpperHalfPlane.ofComplex x) τ) (z : ℂ)) (z τ : ℍ) :
    gradD (fun z τ => a * f z τ) z τ = a • gradD f z τ :=
  fderiv_const_mul (hf τ z) a

theorem HasGradSplit.add {f g : ℍ → ℍ → ℂ} (hf : HasGradSplit f) (hg : HasGradSplit g) :
    HasGradSplit (fun z τ => f z τ + g z τ) := by
  obtain ⟨df, A, B, C, c, Y, h⟩ := hf
  obtain ⟨dg, A', B', C', c', Y', h'⟩ := hg
  refine ⟨fun τ z => (df τ z).add (dg τ z), ?_⟩
  have h1 := h.mono (C' := C + C') (c' := min c c') (Y' := max Y Y') (by linarith [h'.1])
    (lt_min h.2.1 h'.2.1) (min_le_left _ _) (le_max_left _ _)
  have h2 := h'.mono (C' := C + C') (c' := min c c') (Y' := max Y Y') (by linarith [h.1])
    (lt_min h.2.1 h'.2.1) (min_le_right _ _) (le_max_right _ _)
  obtain ⟨h0, hc0, hA, hB, hn, hf⟩ := h1
  obtain ⟨-, -, hA', hB', hn', hf'⟩ := h2
  refine ⟨fun τ => A τ + A' τ, fun τ => B τ + B' τ, 2 * (C + C'), min c c', max Y Y',
    by linarith, hc0, ?_, ?_, ?_, ?_⟩
  · intro τ hτ
    exact (norm_add_le _ _).trans (by linarith [hA τ hτ, hA' τ hτ])
  · intro τ hτ
    exact (norm_add_le _ _).trans (by linarith [hB τ hτ, hB' τ hτ])
  · intro z hz τ hτ hle
    have e : gradD (fun z τ => f z τ + g z τ) z τ - (A τ + A' τ) - z.im • (B τ + B' τ) =
        (gradD f z τ - A τ - z.im • B τ) + (gradD g z τ - A' τ - z.im • B' τ) := by
      rw [gradD_add df dg]; simp only [smul_add]; abel
    rw [e]
    have := norm_add_le (gradD f z τ - A τ - z.im • B τ) (gradD g z τ - A' τ - z.im • B' τ)
    have hy := z.im_pos
    calc z.im * ‖_ + _‖ ≤ z.im * (‖gradD f z τ - A τ - z.im • B τ‖ + ‖gradD g z τ - A' τ - z.im • B' τ‖) :=
          mul_le_mul_of_nonneg_left this hy.le
      _ ≤ _ := by nlinarith [hn z hz τ hτ hle, hn' z hz τ hτ hle]
  · intro z hz τ hτ hlt
    rw [gradD_add df dg]
    have := norm_add_le (gradD f z τ) (gradD g z τ)
    have hy := z.im_pos
    calc z.im * ‖gradD f z τ + gradD g z τ‖ ≤ z.im * (‖gradD f z τ‖ + ‖gradD g z τ‖) :=
          mul_le_mul_of_nonneg_left this hy.le
      _ ≤ _ := by nlinarith [hf z hz τ hτ hlt, hf' z hz τ hτ hlt]

theorem HasGradSplit.zero : HasGradSplit (fun _ _ => (0 : ℂ)) := by
  refine ⟨fun _ _ => differentiableAt_const _, fun _ => 0, fun _ => 0, 0, 1, 0, le_rfl, one_pos,
    ?_, ?_, ?_, ?_⟩
  · intros; simp
  · intros; simp
  · intros z _ τ _ _
    have : gradD (fun _ _ => (0 : ℂ)) z τ = 0 := by simp [gradD]
    simp [this]
  · intros z _ τ _ _
    have : gradD (fun _ _ => (0 : ℂ)) z τ = 0 := by simp [gradD]
    simp [this]

theorem HasGradSplit.smul {f : ℍ → ℍ → ℂ} (a : ℂ) (hf : HasGradSplit f) :
    HasGradSplit (fun z τ => a * f z τ) := by
  obtain ⟨df, A, B, C, c, Y, h⟩ := hf
  obtain ⟨h0, hc0, hA, hB, hn, hf⟩ := h
  have ha : 0 ≤ ‖a‖ := norm_nonneg _
  refine ⟨fun τ z => (df τ z).const_mul a, fun τ => a • A τ, fun τ => a • B τ, ‖a‖ * C, c, Y,
    mul_nonneg ha h0, hc0, ?_, ?_, ?_, ?_⟩
  · intro τ hτ
    rw [norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hA τ hτ) ha
  · intro τ hτ
    rw [norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hB τ hτ) ha
  · intro z hz τ hτ hle
    have e : gradD (fun z τ => a * f z τ) z τ - a • A τ - z.im • a • B τ =
        a • (gradD f z τ - A τ - z.im • B τ) := by
      rw [gradD_smul a df, smul_sub, smul_sub, smul_comm]
    rw [e, norm_smul, mul_left_comm]
    calc ‖a‖ * (z.im * ‖gradD f z τ - A τ - z.im • B τ‖) ≤ ‖a‖ * (C * τ.im ^ 4 * Real.exp (-c * z.im)) :=
          mul_le_mul_of_nonneg_left (hn z hz τ hτ hle) ha
      _ = _ := by ring
  · intro z hz τ hτ hlt
    rw [gradD_smul a df, norm_smul, mul_left_comm]
    calc ‖a‖ * (z.im * ‖gradD f z τ‖) ≤ ‖a‖ * (C * (z.im * τ.im) ^ 4) :=
          mul_le_mul_of_nonneg_left (hf z hz τ hτ hlt) ha
      _ = _ := by ring

theorem HasGradSplit.sum {ι : Type*} (s : Finset ι) {f : ι → ℍ → ℍ → ℂ} (h : ∀ i ∈ s, HasGradSplit (f i)) :
    HasGradSplit (fun z τ => ∑ i ∈ s, f i z τ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasGradSplit.zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem HasGradSplit.congr {f g : ℍ → ℍ → ℂ} (hf : HasGradSplit f) (h : ∀ z τ, f z τ = g z τ) :
    HasGradSplit g := by
  have : f = g := funext fun z => funext fun τ => h z τ
  exact this ▸ hf

/-! ### Analytic input: the `z`-derivative of the Poisson split -/

/-- The `ℝ`-linear map `v ↦ Im v • w`; the `z`-derivative of `z ↦ (Im z) • w`. -/
def imMul (w : ℂ) : ℂ →L[ℝ] ℂ := ContinuousLinearMap.smulRight Complex.imCLM w

theorem norm_imMul_le (w : ℂ) : ‖imMul w‖ ≤ ‖w‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  simp only [imMul, ContinuousLinearMap.smulRight_apply, Complex.imCLM_apply, norm_smul,
    Real.norm_eq_abs]
  have := Complex.abs_im_le_norm v
  nlinarith [norm_nonneg w]

/-- Interpolation along a segment: if `g` is `C²`-like on `[0, h]` with `‖g''‖ ≤ B` and `‖g‖ ≤ M` at the
endpoints, then `h ‖g'(0)‖ ≤ 2 M + B h²`. -/
theorem landau_segment (g g' g'' : ℝ → ℂ) {h B M : ℝ} (hh : 0 < h)
    (hg : ∀ t ∈ Icc 0 h, HasDerivAt g (g' t) t) (hg' : ∀ t ∈ Icc 0 h, HasDerivAt g' (g'' t) t)
    (hB : ∀ t ∈ Icc 0 h, ‖g'' t‖ ≤ B) (h0 : ‖g 0‖ ≤ M) (h1 : ‖g h‖ ≤ M) :
    h * ‖g' 0‖ ≤ 2 * M + B * h ^ 2 := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, hh.le⟩)
  have hd : ∀ t ∈ Icc 0 h, ‖g' t - g' 0‖ ≤ B * t := by
    intro t ht
    have := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := t) (f := g') (f' := g'')
      (C := B) (fun x hx => (hg' x ⟨hx.1, hx.2.trans ht.2⟩).hasDerivWithinAt)
      (fun x hx => hB x ⟨hx.1, hx.2.le.trans ht.2⟩) t ⟨ht.1, le_rfl⟩
    simpa using this
  have hk := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := h)
    (f := fun t : ℝ => g t - (t : ℂ) * g' 0) (f' := fun t => g' t - g' 0) (C := B * h)
    (fun x hx => by
      have := (hg x hx).sub ((Complex.ofRealCLM.hasDerivAt (x := x)).mul_const (g' 0))
      exact (by simpa using this.hasDerivWithinAt : HasDerivWithinAt (g - fun y : ℝ => (y : ℂ) * g' 0) (g' x - g' 0) (Icc 0 h) x))
    (fun x hx => (hd x ⟨hx.1, hx.2.le⟩).trans (mul_le_mul_of_nonneg_left hx.2.le hB0)) h ⟨hh.le, le_rfl⟩
  simp only [Complex.ofReal_zero, zero_mul, sub_zero, sub_self, Complex.ofReal_zero] at hk
  have e : (h : ℂ) * g' 0 = g h - g 0 - (g h - (h : ℂ) * g' 0 - g 0) := by ring
  have : ‖(h : ℂ) * g' 0‖ ≤ 2 * M + B * h ^ 2 := by
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have := norm_sub_le (g h) (g 0)
    nlinarith [hk]
  rwa [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh] at this

/-- **(Crude Hessian bound, leaf)** The theta kernel is `C²` in `z` with polynomially bounded Hessian
(uniformly in `Re z`) in the region `Im z ≥ Y`, `Im τ ≤ Im z`, `τ ∈ fdo`.  (Proof route: termwise
differentiation twice of the lattice sum with Gaussian row bounds with polynomial weights.) -/
theorem thetaAbs_hess_crude (D : CuspParam) (ε : Bool) :
    ∃ (C Y : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ w : ℍ, Y ≤ w.im → ∀ τ ∈ ModularGroup.fdo, τ.im ≤ w.im →
      ContDiffAt ℝ 2 (fun x : ℂ => D.thetaAbs ε (UpperHalfPlane.ofComplex x) τ) (w : ℂ) ∧
      ‖fderiv ℝ (fderiv ℝ (fun x : ℂ => D.thetaAbs ε (UpperHalfPlane.ofComplex x) τ)) (w : ℂ)‖ ≤
        C * w.im ^ N :=
  thetaAbs_hess_crude_main D ε

/-- **(I.near, gradient)** The `z`-derivative of the Poisson split of `thetaAbs`: for `v ≤ y`,
`y · ‖∂_z Θ - Kmain(τ) d(Im)‖ ≪ v² e^{-c y}`.  Proof: Landau-type interpolation between the sup bound
`thetaAbs_near` (on a segment of length `e^{-c y/2}`) and the crude Hessian bound. -/
theorem thetaAbs_grad_near (D : CuspParam) (ε : Bool) :
    ∃ C c Y : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ z : ℍ, Y ≤ z.im → ∀ τ ∈ ModularGroup.fdo, τ.im ≤ z.im →
      z.im * ‖gradD (fun z τ => D.thetaAbs ε z τ) z τ - imMul (D.Kmain ε τ)‖ ≤
        C * τ.im ^ 2 * Real.exp (-c * z.im) := by
  obtain ⟨Cn, c, Yn, hCn, hc, hn⟩ := thetaAbs_near D ε
  obtain ⟨CH, YH, N, hCH, hH⟩ := thetaAbs_hess_crude D ε
  obtain ⟨C2, hC2, h2⟩ := poly_exp_absorb 1 (half_pos hc)
  obtain ⟨C3, hC3, h3⟩ := poly_exp_absorb (N + 1) (half_pos hc)
  refine ⟨2 * Cn * C2 + 4 / 3 * CH * 2 ^ N * C3, c / 2 / 2, max (max Yn YH) 1, by positivity,
    by positivity, fun z hz τ hτ hle => ?_⟩
  have hy1 : 1 ≤ z.im := (le_max_right _ _).trans hz
  have hYn : Yn ≤ z.im := ((le_max_left _ _).trans (le_max_left _ _)).trans hz
  have hYH : YH ≤ z.im := ((le_max_right _ _).trans (le_max_left _ _)).trans hz
  have hy0 : 0 < z.im := by linarith
  set y := z.im with hy
  set K := D.Kmain ε τ with hK
  set Φ : ℂ → ℂ := fun x : ℂ => D.thetaAbs ε (UpperHalfPlane.ofComplex x) τ with hΦ
  set hh := Real.exp (-(c / 2) * y) with hhh
  have hhpos : 0 < hh := Real.exp_pos _
  have hh1 : hh ≤ 1 := by
    rw [hhh]; apply Real.exp_le_one_iff.mpr; nlinarith
  have hhh2 : Real.exp (-c * y) = hh ^ 2 := by
    rw [hhh, sq, ← Real.exp_add]; congr 1; ring
  set B := CH * (2 * y) ^ N with hBdef
  have hv2 : 3 / 4 ≤ τ.im ^ 2 := by
    have := ModularGroup.three_lt_four_mul_im_sq_of_mem_fdo hτ
    linarith
  -- the pointwise estimate in a unit direction pointing upwards
  have key : ∀ v : ℂ, ‖v‖ = 1 → 0 ≤ v.im →
      ‖fderiv ℝ Φ z v - (v.im : ℝ) • K‖ ≤ (2 * (Cn * τ.im ^ 2) + B) * hh := by
    intro v hv hvim
    have hvim1 : v.im ≤ 1 := hv ▸ Complex.abs_im_le_norm v |>.trans' (le_abs_self _)
    have hpos : ∀ t : ℝ, 0 ≤ t → 0 < ((z : ℂ) + (t : ℂ) * v).im := by
      intro t ht
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      have : 0 ≤ t * v.im := mul_nonneg ht hvim
      have := z.im_pos
      linarith [UpperHalfPlane.coe_im z]
    let W : ∀ t : ℝ, 0 ≤ t → ℍ := fun t ht => ⟨(z : ℂ) + (t : ℂ) * v, hpos t ht⟩
    have hWim : ∀ t (ht : 0 ≤ t), (W t ht).im = y + t * v.im := by
      intro t ht
      show ((z : ℂ) + (t : ℂ) * v).im = _
      rw [hy, ← UpperHalfPlane.coe_im]
      simp [Complex.mul_im]
    have hWge : ∀ t (ht : 0 ≤ t), y ≤ (W t ht).im := by
      intro t ht; rw [hWim t ht]; nlinarith [mul_nonneg ht hvim]
    have hWle : ∀ t (ht : 0 ≤ t), t ≤ 1 → (W t ht).im ≤ 2 * y := by
      intro t ht ht1; rw [hWim t ht]; nlinarith [mul_le_mul ht1 hvim1 hvim zero_le_one]
    set g : ℝ → ℂ := fun t => Φ ((z : ℂ) + (t : ℂ) * v) - (((z : ℂ) + (t : ℂ) * v).im : ℝ) • K with hg
    set g' : ℝ → ℂ := fun t => fderiv ℝ Φ ((z : ℂ) + (t : ℂ) * v) v - (v.im : ℝ) • K with hg'
    set g'' : ℝ → ℂ := fun t => fderiv ℝ (fderiv ℝ Φ) ((z : ℂ) + (t : ℂ) * v) v v with hg''
    have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (z : ℂ) + (t : ℂ) * v) v t := by
      intro t
      have := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const v).const_add (z : ℂ)
      simpa using this
    have hh1' : 0 < hh := hhpos
    have hsub : ∀ t ∈ Icc 0 hh, 0 ≤ t := fun t ht => ht.1
    have hdiffΦ : ∀ t ∈ Icc 0 hh, ContDiffAt ℝ 2 Φ ((z : ℂ) + (t : ℂ) * v) := by
      intro t ht
      have := (hH (W t ht.1) ((hYH).trans (hWge t ht.1)) τ hτ (hle.trans (hWge t ht.1))).1
      simpa [W] using this
    have hder : ∀ t ∈ Icc 0 hh, HasDerivAt g (g' t) t := by
      intro t ht
      have h1 : HasFDerivAt Φ (fderiv ℝ Φ ((z : ℂ) + (t : ℂ) * v)) ((z : ℂ) + (t : ℂ) * v) :=
        ((hdiffΦ t ht).differentiableAt (by norm_num)).hasFDerivAt
      have h2 := h1.comp_hasDerivAt t (hline t)
      have h3 : HasDerivAt (fun t : ℝ => (((z : ℂ) + (t : ℂ) * v).im : ℝ)) v.im t := by
        have e : (fun t : ℝ => (((z : ℂ) + (t : ℂ) * v).im : ℝ)) = fun t : ℝ => z.im + t * v.im := by
          funext t; simp [Complex.mul_im]
        rw [e]
        simpa using ((hasDerivAt_id t).mul_const v.im).const_add z.im
      have h4 := h2.sub (h3.smul_const K)
      exact h4
    have hder2 : ∀ t ∈ Icc 0 hh, HasDerivAt g' (g'' t) t := by
      intro t ht
      have h1 : HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) ((z : ℂ) + (t : ℂ) * v))
          ((z : ℂ) + (t : ℂ) * v) :=
        (((hdiffΦ t ht).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
      have h2 := h1.comp_hasDerivAt t (hline t)
      have h3 := (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp_hasDerivAt t h2
      have h4 := h3.sub_const ((v.im : ℝ) • K)
      simpa [g', g''] using h4
    have hbd : ∀ t ∈ Icc 0 hh, ‖g'' t‖ ≤ B := by
      intro t ht
      have hH' := (hH (W t ht.1) ((hYH).trans (hWge t ht.1)) τ hτ (hle.trans (hWge t ht.1))).2
      have hnn : ‖g'' t‖ ≤ ‖fderiv ℝ (fderiv ℝ Φ) ((z : ℂ) + (t : ℂ) * v)‖ := by
        simp only [g'']
        calc _ ≤ ‖fderiv ℝ (fderiv ℝ Φ) ((z : ℂ) + (t : ℂ) * v) v‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖fderiv ℝ (fderiv ℝ Φ) ((z : ℂ) + (t : ℂ) * v)‖ * ‖v‖ * ‖v‖ := by
              gcongr; exact ContinuousLinearMap.le_opNorm _ _
          _ = _ := by rw [hv]; ring
      refine hnn.trans ((show _ ≤ CH * (W t ht.1).im ^ N from by simpa [W] using hH').trans ?_)
      rw [hBdef]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hy0.le.trans (hWge t ht.1))
        (hWle t ht.1 (ht.2.trans hh1)) N) hCH
    have hend : ∀ t (ht : 0 ≤ t), ‖g t‖ ≤ Cn * τ.im ^ 2 * hh ^ 2 := by
      intro t ht
      have := hn (W t ht) ((hYn).trans (hWge t ht)) τ hτ (hle.trans (hWge t ht))
      have e : g t = D.thetaAbs ε (W t ht) τ - 0 - (((W t ht).im : ℝ) : ℂ) * K := by
        simp only [g, Φ, sub_zero, Complex.real_smul]
        rw [show UpperHalfPlane.ofComplex ((z : ℂ) + (t : ℂ) * v) = W t ht from
          UpperHalfPlane.ofComplex_apply_of_im_pos (hpos t ht)]
        simp [W]
      rw [e]
      refine this.trans ?_
      rw [← hhh2]
      have : Real.exp (-c * (W t ht).im) ≤ Real.exp (-c * y) :=
        Real.exp_le_exp.mpr (by nlinarith [hWge t ht])
      gcongr
    have hL := landau_segment g g' g'' hhpos hder hder2 hbd (by simpa using hend 0 le_rfl) (hend hh hhpos.le)
    have hg0 : g' 0 = fderiv ℝ Φ z v - (v.im : ℝ) • K := by simp [g']
    rw [← hg0]
    have : hh * ‖g' 0‖ ≤ (2 * (Cn * τ.im ^ 2) + B) * hh * hh := by nlinarith
    exact le_of_mul_le_mul_left (by nlinarith) hhpos
  have hB0 : 0 ≤ B := by rw [hBdef]; positivity
  have hR0 : 0 ≤ (2 * (Cn * τ.im ^ 2) + B) * hh := by positivity
  have hL : ‖fderiv ℝ Φ (z : ℂ) - imMul K‖ ≤ (2 * (Cn * τ.im ^ 2) + B) * hh := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm hR0 fun v hv => ?_
    have e : ∀ w : ℂ, (fderiv ℝ Φ (z : ℂ) - imMul K) w = fderiv ℝ Φ z w - (w.im : ℝ) • K := by
      intro w; simp [imMul]
    rcases le_total 0 v.im with h | h
    · rw [e]; exact key v hv h
    · have := key (-v) (by simpa using hv) (by simpa using h)
      have h' : -(fderiv ℝ Φ (z : ℂ) v - (v.im : ℝ) • K) =
          fderiv ℝ Φ (z : ℂ) (-v) - ((-v).im : ℝ) • K := by
        simp only [map_neg, Complex.neg_im]; module
      rw [e, ← norm_neg, h']; exact this
  have hgrad : gradD (fun z τ => D.thetaAbs ε z τ) z τ = fderiv ℝ Φ (z : ℂ) := rfl
  rw [hgrad]
  have a2 := h2 y hy0.le
  have a3 := h3 y hy0.le
  rw [pow_one] at a2
  have hτ2 : 1 ≤ 4 / 3 * τ.im ^ 2 := by linarith
  have hBy : y * B ≤ 4 / 3 * (CH * 2 ^ N) * τ.im ^ 2 * y ^ (N + 1) := by
    have : 0 ≤ CH * 2 ^ N * y ^ N * y := by positivity
    calc y * B = (CH * 2 ^ N * y ^ N * y) * 1 := by rw [hBdef, mul_pow]; ring
      _ ≤ (CH * 2 ^ N * y ^ N * y) * (4 / 3 * τ.im ^ 2) := mul_le_mul_of_nonneg_left hτ2 this
      _ = _ := by ring
  have hexp : Real.exp (-(c / 2 / 2) * y) = Real.exp (-(c / 2 / 2) * y) := rfl
  calc y * ‖fderiv ℝ Φ (z : ℂ) - imMul K‖ ≤ y * ((2 * (Cn * τ.im ^ 2) + B) * hh) :=
        mul_le_mul_of_nonneg_left hL hy0.le
    _ = 2 * Cn * τ.im ^ 2 * (y * hh) + (y * B) * hh := by ring
    _ ≤ 2 * Cn * τ.im ^ 2 * (C2 * Real.exp (-(c / 2 / 2) * y)) +
          (4 / 3 * (CH * 2 ^ N) * τ.im ^ 2 * y ^ (N + 1)) * hh := by
        gcongr
    _ = 2 * Cn * τ.im ^ 2 * (C2 * Real.exp (-(c / 2 / 2) * y)) +
          4 / 3 * (CH * 2 ^ N) * τ.im ^ 2 * (y ^ (N + 1) * hh) := by ring
    _ ≤ 2 * Cn * τ.im ^ 2 * (C2 * Real.exp (-(c / 2 / 2) * y)) +
          4 / 3 * (CH * 2 ^ N) * τ.im ^ 2 * (C3 * Real.exp (-(c / 2 / 2) * y)) := by
        gcongr
    _ = _ := by ring

/-- **(I.far, gradient)** Crude majorant for `Im τ > Im z`: `y ‖∂_z Θ‖ ≤ C (y v)⁴`. -/
theorem thetaAbs_grad_far (D : CuspParam) (ε : Bool) :
    ∃ C Y : ℝ, 0 ≤ C ∧ ∀ z : ℍ, Y ≤ z.im → ∀ τ ∈ ModularGroup.fdo, z.im < τ.im →
      z.im * ‖gradD (fun z τ => D.thetaAbs ε z τ) z τ‖ ≤ C * (z.im * τ.im) ^ 4 := by
  obtain ⟨K, hK0, hK⟩ := GradFar.fderiv_thetaAbs_far D ε
  refine ⟨K, 1, hK0, fun z hz τ _ hlt => ?_⟩
  have h := hK z τ hz hlt
  have hv : 1 ≤ τ.im := hz.trans hlt.le
  have hy : 0 < z.im := z.im_pos
  have h1 : z.im * ‖gradD (fun z τ => D.thetaAbs ε z τ) z τ‖ ≤ z.im * (K * (τ.im ^ 3 * z.im)) :=
    mul_le_mul_of_nonneg_left h hy.le
  refine h1.trans ?_
  have h2 : z.im ^ 2 * τ.im ^ 3 ≤ z.im ^ 4 * τ.im ^ 4 := by
    have a : z.im ^ 2 ≤ z.im ^ 4 := pow_le_pow_right₀ hz (by norm_num)
    have b : τ.im ^ 3 ≤ τ.im ^ 4 := pow_le_pow_right₀ hv (by norm_num)
    calc _ ≤ z.im ^ 4 * τ.im ^ 3 := mul_le_mul_of_nonneg_right a (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left b (by positivity)
  calc z.im * (K * (τ.im ^ 3 * z.im)) = K * (z.im ^ 2 * τ.im ^ 3) := by ring
    _ ≤ K * (z.im ^ 4 * τ.im ^ 4) := mul_le_mul_of_nonneg_left h2 hK0
    _ = _ := by ring

theorem sq_le_four_pow_four_of_fdo {τ : ℍ} (hτ : τ ∈ ModularGroup.fdo) : τ.im ^ 2 ≤ 4 * τ.im ^ 4 := by
  have h := RapidPeterssonPairing.fdo_height hτ
  have : (1 : ℝ) / 4 ≤ τ.im ^ 2 := by nlinarith
  nlinarith [sq_nonneg τ.im]

theorem CuspParam.hasGradSplit (D : CuspParam) (ε : Bool)
    (hd : ∀ τ z : ℍ, DifferentiableAt ℝ (fun x : ℂ => D.thetaAbs ε (UpperHalfPlane.ofComplex x) τ) (z : ℂ)) :
    HasGradSplit (fun z τ => D.thetaAbs ε z τ) := by
  obtain ⟨Cn, c, Yn, hCn, hc, hn⟩ := thetaAbs_grad_near D ε
  obtain ⟨hK, CK, hCK, hKbd⟩ := Kmain_cont_bound D ε
  obtain ⟨Cf, Yf, hCf, hf⟩ := thetaAbs_grad_far D ε
  refine ⟨hd, fun τ => imMul (D.Kmain ε τ), fun _ => 0, 4 * (Cn + CK + Cf), c, max Yn Yf,
    by positivity, hc, ?_, ?_, ?_, ?_⟩
  · intro τ hτ
    refine (norm_imMul_le _).trans ((hKbd τ hτ).trans ?_)
    have := sq_le_four_pow_four_of_fdo hτ
    have h4 : 0 ≤ τ.im ^ 4 := by positivity
    nlinarith
  · intro τ hτ; simp; positivity
  · intro z hz τ hτ hle
    simp only [smul_zero, sub_zero]
    refine (hn z ((le_max_left _ _).trans hz) τ hτ hle).trans ?_
    have := sq_le_four_pow_four_of_fdo hτ
    have e := (Real.exp_pos (-c * z.im)).le
    have h4 : 0 ≤ τ.im ^ 4 := by positivity
    have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hCn) e
    have h6 : 0 ≤ (CK + Cf) * τ.im ^ 4 * Real.exp (-c * z.im) := by positivity
    nlinarith
  · intro z hz τ hτ hlt
    refine (hf z ((le_max_right _ _).trans hz) τ hτ hlt).trans ?_
    have h4 : 0 ≤ (z.im * τ.im) ^ 4 := by have := z.im_pos; have := τ.im_pos; positivity
    nlinarith [mul_nonneg hCn h4, mul_nonneg hCK h4, mul_nonneg hCf h4]

theorem rectNorm_diff (M N : ℕ) [NeZero M] [NeZero N] (ε : Bool)
    (s : TernaryThetaRectangularDiscriminant.Residues M N) (σ : SL(2,ℤ)) (τ z : ℍ) :
    DifferentiableAt ℝ (fun x : ℂ => rectNorm M N ε s
      (TernaryThetaSelectedDilation.halfSource (σ • UpperHalfPlane.ofComplex x)) τ) (z : ℂ) := by
  have hup : IsOpen CompactPoincareSeries.upper := isOpen_lt continuous_const Complex.continuous_im
  have hzu : (z : ℂ) ∈ CompactPoincareSeries.upper := z.im_pos
  have hm := mobius_mem_upper' σ hzu
  have h1 : DifferentiableAt ℝ (CompactQuotientGreen.coord
      (fun w => TernaryThetaHalfSummandDifferential.normalized ε M N s w τ)) (PoincareSeries.mobius σ (z : ℂ)) :=
    (((TernaryThetaAffineProjectedKernelDifferential.half_smooth ε M N s τ).contDiffAt
      (hup.mem_nhds hm)).differentiableAt (by simp))
  have h2 : DifferentiableAt ℝ (PoincareSeries.mobius σ) (z : ℂ) :=
    ((MobiusLaplacian.hasDerivAt_mobius σ hzu).differentiableAt).restrictScalars ℝ
  have h3 := h1.comp (z : ℂ) h2
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [hup.mem_nhds hzu] with x hx
  have hxe : (UpperHalfPlane.ofComplex x : ℂ) = x := by
    simp [UpperHalfPlane.ofComplex_apply_of_im_pos hx]
  simp only [Function.comp_apply, CompactQuotientGreen.coord]
  have : σ • UpperHalfPlane.ofComplex x = UpperHalfPlane.ofComplex (PoincareSeries.mobius σ x) := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (mobius_mem_upper' σ hx),
      ← MobiusLaplacian.coe_mobius, hxe]
  rw [this]
  cases ε <;> rfl

theorem kernelB_hasGradSplit {q : ℕ} [NeZero q] (b : Bool) (r : VecIndex q) (σ : SL(2,ℤ)) :
    HasGradSplit (fun z τ => kernelB b r (σ • z) τ) := by
  classical
  have key : ∀ z τ : ℍ, kernelB b r (σ • z) τ =
      ∑ h : TernaryThetaAffineSourceSpace.image (q*q),
        ((Fintype.card (TernaryThetaAffineSourceSpace.image (q*q)) : ℂ)⁻¹) *
          rectNorm (TernaryThetaAffineCoordinates.width (q*q)) (TernaryThetaAffineCoordinates.period (q*q))
            b (h.val r) (TernaryThetaSelectedDilation.halfSource (σ • z)) τ := by
    intro z τ
    cases b <;>
    · simp only [kernelB, rectNorm, TernaryThetaAffineProjectedKernels.even,
        TernaryThetaAffineProjectedKernels.odd, TernaryThetaAffineSourceSpace.project,
        FinitePermutationProjector.linear, FinitePermutationProjector.project]
      unfold FinitePermutationProjector.project
      exact Finset.mul_sum _ _ _
  refine HasGradSplit.congr (HasGradSplit.sum Finset.univ fun h _ => ?_) fun z τ => (key z τ).symm
  obtain ⟨D, hD⟩ := exists_cuspParam (TernaryThetaAffineCoordinates.width (q*q))
    (TernaryThetaAffineCoordinates.period (q*q)) b (h.val r) σ
  have hd : ∀ τ z : ℍ, DifferentiableAt ℝ (fun x : ℂ => D.thetaAbs b (UpperHalfPlane.ofComplex x) τ) (z : ℂ) := by
    intro τ z
    have := rectNorm_diff (TernaryThetaAffineCoordinates.width (q*q))
      (TernaryThetaAffineCoordinates.period (q*q)) b (h.val r) σ τ z
    simpa only [hD] using this
  exact (D.hasGradSplit b hd).smul _ |>.congr fun z τ => by rw [hD]

end CuspSplit
end DirichletWeylBound.POS
