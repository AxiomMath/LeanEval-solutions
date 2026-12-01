module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ConformalLaplacian
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactHyperbolicGreen

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.LaplacianProduct
open CompactEuclideanGreen ConformalLaplacian MobiusLaplacian Complex Filter
open scoped Topology ContDiff ComplexConjugate

/-- Actual directional product rule. -/
theorem D_mul {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (v : ℂ) :
    D (fun w => f w*g w) v z = D f v z*g z + f z*D g v z := by
  have h := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  simpa only [D, add_apply, smul_apply, smul_eq_mul, mul_comm (g z), add_comm] using! h

theorem differentiableAt_D {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) (v : ℂ) :
    DifferentiableAt ℝ (D f v) z :=
  ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num)

/-- Actual repeated derivative product rule. -/
theorem DD_mul {f g : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z)
    (hg : ContDiffAt ℝ 2 g z) (v : ℂ) :
    D (D (fun w => f w*g w) v) v z =
      D (D f v) v z*g z + 2*(D f v z*D g v z) + f z*D (D g v) v z := by
  have hfd := hf.differentiableAt (by norm_num)
  have hgd := hg.differentiableAt (by norm_num)
  have he : D (fun w => f w*g w) v =ᶠ[𝓝 z]
      (fun w => D f v w*g w+f w*D g v w) := by
    filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num)] with w hwf hwg
    exact D_mul (hwf.differentiableAt (by norm_num)) (hwg.differentiableAt (by norm_num)) v
  rw [(D_eventually he v).eq_of_nhds]
  have hadd : D (fun w => D f v w*g w+f w*D g v w) v z =
      D (fun w => D f v w*g w) v z + D (fun w => f w*D g v w) v z := by
    change fderiv ℝ ((D f v * g) + (f * D g v)) z v = _
    rw [fderiv_add ((differentiableAt_D hf v).mul hgd) (hfd.mul (differentiableAt_D hg v))]
    rfl
  rw [hadd, D_mul (differentiableAt_D hf v) hgd v, D_mul hfd (differentiableAt_D hg v) v]
  ring

theorem lap_mul {f g : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z)
    (hg : ContDiffAt ℝ 2 g z) :
    lap (fun w => f w*g w) z = lap f z*g z+f z*lap g z -
      2*(D f 1 z*D g 1 z+D f I z*D g I z) := by
  rw [lap, DD_mul hf hg 1, DD_mul hf hg I]
  simp only [lap]
  ring

theorem lap_star (f : ℂ → ℂ) (z : ℂ) : lap (fun w => conj (f w)) z = conj (lap f z) := by
  have h (v : ℂ) : D (fun w => conj (f w)) v = fun w => conj (D f v w) := funext (D_star f v)
  simp only [lap, h, D_star, map_neg, map_add]

/-- Literal product formula for the squared modulus, with the positive energy term separated. -/
theorem hypLap_mul_star {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    hypLap (fun w => f w*conj (f w)) z =
      hypLap f z*conj (f z)+f z*conj (hypLap f z) -
      2*(z.im : ℂ)^2 * ((‖D f 1 z‖^2+‖D f I z‖^2 : ℝ) : ℂ) := by
  have hc : ContDiffAt ℝ 2 (fun w => conj (f w)) z :=
    (starL' ℝ : ℂ ≃L[ℝ] ℂ).contDiff.contDiffAt.comp z hf
  rw [hypLap, lap_mul hf hc, lap_star]
  simp only [D_star, Complex.mul_conj', ← Complex.ofReal_pow, hypLap,
    map_mul, conj_ofReal, ofReal_add]
  ring

theorem D_const (c v : ℂ) : D (fun _ : ℂ => c) v = fun _ => 0 := by
  funext w
  change fderiv ℝ (fun _ : ℂ => c) w v = 0
  simp only [fderiv_fun_const, Pi.zero_apply, zero_apply]

theorem lap_const (c : ℂ) : lap (fun _ : ℂ => c) = fun _ => 0 := by
  funext z
  simp only [lap, D_const, add_zero, neg_zero]

theorem hypLap_const_mul {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) (c : ℂ) :
    hypLap (fun w => c*f w) z = c*hypLap f z := by
  rw [hypLap, lap_mul contDiffAt_const hf]
  simp only [lap_const, D_const, zero_mul, zero_add, mul_zero, sub_zero, hypLap]
  ring

end DirichletWeylBound.LaplacianProduct
