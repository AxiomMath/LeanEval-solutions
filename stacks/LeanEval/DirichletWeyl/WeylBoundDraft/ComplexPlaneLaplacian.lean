module

public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinLaplacian
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactQuotientGreen
import Mathlib

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ComplexPlaneLaplacian
open Complex Filter CompactEuclideanGreen CompactQuotientGreen
open scoped Topology ContDiff

abbrev Plane := ℝ × ℝ

def planeCoord (F : Plane → ℂ) (z : ℂ) : ℂ := F (z.re,z.im)
def onH (F : Plane → ℂ) (z : UpperHalfPlane) : ℂ := F (z.re,z.im)
def pderiv (F : Plane → ℂ) (v : Plane) (p : Plane) : ℂ := fderiv ℝ F p v

theorem contDiffOn_partial {F : Plane → ℂ}
    (hF : ContDiffOn ℝ 2 F EisensteinSpatialDerivatives.upper) (v : Plane) :
    ContDiffOn ℝ 1 (pderiv F v) EisensteinSpatialDerivatives.upper :=
  (hF.fderiv_of_isOpen EisensteinSpatialDerivatives.isOpen_upper (by norm_num)).clm_apply
    contDiffOn_const

theorem D_planeCoord {F : Plane → ℂ} {z : ℂ}
    (hF : DifferentiableAt ℝ F (z.re,z.im)) (v : ℂ) :
    D (planeCoord F) v z = pderiv F (v.re,v.im) (z.re,z.im) := by
  have h := hF.hasFDerivAt.comp z Complex.equivRealProdCLM.hasFDerivAt
  exact congrArg (fun L : ℂ →L[ℝ] ℂ => L v) h.fderiv

theorem partial_x {F : Plane → ℂ} {p : Plane} (hF : DifferentiableAt ℝ F p) :
    deriv (fun x => F (x,p.2)) p.1 = pderiv F (1,0) p := by
  have h := hF.hasFDerivAt.comp_hasDerivAt p.1
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  exact h.deriv

theorem partial_y {F : Plane → ℂ} {p : Plane} (hF : DifferentiableAt ℝ F p) :
    deriv (fun y => F (p.1,y)) p.2 = pderiv F (0,1) p := by
  have h := hF.hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
  exact h.deriv

theorem differentiableAt_of_upper {F : Plane → ℂ} {n : WithTop ℕ∞}
    (hF : ContDiffOn ℝ n F EisensteinSpatialDerivatives.upper) (hn : n ≠ 0)
    {p : Plane} (hp : 0 < p.2) : DifferentiableAt ℝ F p :=
  (hF.contDiffAt (EisensteinSpatialDerivatives.isOpen_upper.mem_nhds hp)).differentiableAt hn

theorem partial_xx {F : Plane → ℂ}
    (hF : ContDiffOn ℝ 2 F EisensteinSpatialDerivatives.upper) {p : Plane} (hp : 0 < p.2) :
    deriv (deriv (fun x => F (x,p.2))) p.1 = pderiv (pderiv F (1,0)) (1,0) p := by
  have he : deriv (fun x => F (x,p.2)) = fun x => pderiv F (1,0) (x,p.2) := by
    funext x
    exact partial_x (differentiableAt_of_upper hF (by norm_num) (p := (x,p.2)) hp)
  rw [he]
  exact partial_x (differentiableAt_of_upper (contDiffOn_partial hF (1,0)) (by norm_num) hp)

theorem partial_yy {F : Plane → ℂ}
    (hF : ContDiffOn ℝ 2 F EisensteinSpatialDerivatives.upper) {p : Plane} (hp : 0 < p.2) :
    deriv (deriv (fun y => F (p.1,y))) p.2 = pderiv (pderiv F (0,1)) (0,1) p := by
  have he : deriv (fun y => F (p.1,y)) =ᶠ[𝓝 p.2] fun y => pderiv F (0,1) (p.1,y) := by
    filter_upwards [isOpen_Ioi.mem_nhds hp] with y hy
    exact partial_y (differentiableAt_of_upper hF (by norm_num) (p := (p.1,y)) hy)
  rw [he.deriv_eq]
  exact partial_y (differentiableAt_of_upper (contDiffOn_partial hF (0,1)) (by norm_num) hp)

theorem DD_planeCoord {F : Plane → ℂ}
    (hF : ContDiffOn ℝ 2 F EisensteinSpatialDerivatives.upper) {z : ℂ} (hz : 0 < z.im)
    (v : ℂ) : D (D (planeCoord F) v) v z =
      pderiv (pderiv F (v.re,v.im)) (v.re,v.im) (z.re,z.im) := by
  have he : D (planeCoord F) v =ᶠ[𝓝 z] planeCoord (pderiv F (v.re,v.im)) := by
    filter_upwards [CompactEuclideanGreen.upper_open.mem_nhds hz] with w hw
    exact D_planeCoord (differentiableAt_of_upper hF (by norm_num) hw) v
  rw [(MobiusLaplacian.D_eventually he v).eq_of_nhds]
  exact D_planeCoord (differentiableAt_of_upper (contDiffOn_partial hF _) (by norm_num) hz) v

/-- Exact coordinate bridge to the frozen literal -y²(∂x²+∂y²). -/
theorem hypLap_planeCoord {F : Plane → ℂ}
    (hF : ContDiffOn ℝ 2 F EisensteinSpatialDerivatives.upper) {z : ℂ} (hz : 0 < z.im) :
    hypLap (planeCoord F) z = EisensteinLaplacian.hyperbolicLaplacian F (z.re,z.im) := by
  simp only [hypLap, lap, DD_planeCoord hF hz, one_re, one_im, I_re, I_im,
    EisensteinLaplacian.hyperbolicLaplacian, partial_xx hF (p := (z.re,z.im)) hz, partial_yy hF (p := (z.re,z.im)) hz]
  ring

theorem coord_onH_eq {F : Plane → ℂ} {z : ℂ} (hz : 0 < z.im) :
    coord (onH F) z = planeCoord F z := by
  simp only [coord, onH, UpperHalfPlane.ofComplex_apply_of_im_pos hz, planeCoord]
  rfl

theorem contDiffOn_coord {F : Plane → ℂ}
    (hF : ContDiffOn ℝ 2 F EisensteinSpatialDerivatives.upper) :
    ContDiffOn ℝ 2 (coord (onH F)) CompactPoincareSeries.upper := by
  have h : ContDiffOn ℝ 2 (planeCoord F) CompactPoincareSeries.upper :=
    hF.comp Complex.equivRealProdCLM.contDiff.contDiffOn (fun z hz => hz)
  exact h.congr (fun z hz => coord_onH_eq hz)

theorem Delta_onH {F : Plane → ℂ}
    (hF : ContDiffOn ℝ 2 F EisensteinSpatialDerivatives.upper) (z : UpperHalfPlane) :
    Delta (onH F) z = EisensteinLaplacian.hyperbolicLaplacian F (z.re,z.im) := by
  have he : coord (onH F) =ᶠ[𝓝 (z : ℂ)] planeCoord F := by
    filter_upwards [CompactEuclideanGreen.upper_open.mem_nhds z.im_pos] with w hw
    exact coord_onH_eq hw
  exact (MobiusLaplacian.hypLap_congr he).trans (hypLap_planeCoord hF z.im_pos)

end DirichletWeylBound.ComplexPlaneLaplacian
