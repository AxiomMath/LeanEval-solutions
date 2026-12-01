module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellPath
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhResidualPhase
public import LeanEval.DirichletWeyl.WeylBoundDraft.PartialJetNorm
public import Mathlib.Analysis.Calculus.Deriv.Inv

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Real Set Filter
open scoped ContDiff Topology
namespace DirichletWeylBound.SinhShellMellinPhase
open CoupledPoissonDomination SinhCompactification

/-- A globally smooth positive scale agreeing with sinh(r*w)/r on an open neighborhood of the shell. -/
def scale (p : ℝ×ℝ) : ℝ :=
  positiveClip (1/4) p.2*quotient (p.1*positiveClip (1/4) p.2)

lemma scale_pos (p : ℝ×ℝ) : 0<scale p := by
  have hc := positiveClip_lower (by norm_num : (0:ℝ)<1/4) p.2
  have hq := quotient_one_le (p.1*positiveClip (1/4) p.2)
  exact mul_pos (by linarith only [hc]) (by linarith only [hq])

lemma smooth_scale : ContDiff ℝ ∞ scale := by
  have hc := (contDiff_positiveClip (1/4)).comp (contDiff_snd : ContDiff ℝ ∞ (fun p : ℝ×ℝ=>p.2))
  exact hc.mul (contDiff_quotient.comp (contDiff_fst.mul hc))

lemma scale_eq {r w : ℝ}(hw : 1/4≤w) : scale (r,w)=scaled (r,w) := by
  simp only [scale,positiveClip_eq (by norm_num : (0:ℝ)<1/4) hw,scaled]

lemma hasDerivAt_scaled (r w : ℝ) : HasDerivAt (fun t=>scaled (r,t)) (Real.cosh (r*w)) w := by
  by_cases hr : r=0
  · subst r
    simp only [scaled_zero,zero_mul,Real.cosh_zero]
    exact hasDerivAt_id w
  · simp_rw [scaled_eq hr]
    refine (((Real.hasDerivAt_sinh (r*w)).comp w ((hasDerivAt_id w).const_mul r)).div_const r).congr_deriv ?_
    field_simp

lemma hasDerivAt_scale {r w : ℝ}(hw : 1/4<w) :
    HasDerivAt (fun t=>scale (r,t)) (Real.cosh (r*w)) w := by
  apply (hasDerivAt_scaled r w).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hw] with t ht
  exact scale_eq ht.le

/-- Radius-zero regularization of the actual logarithmic sinh Mellin shape. -/
def regular (p : ℝ×ℝ) : ℝ := 2*Real.log (Real.cosh (p.1*p.2))-2*Real.log (scale p)

lemma smooth_regular : ContDiff ℝ ∞ regular :=
  (contDiff_const.mul ((Real.contDiff_cosh.comp (contDiff_fst.mul contDiff_snd)).log
    (fun p=>(Real.cosh_pos (p.1*p.2)).ne'))).sub
      (contDiff_const.mul (smooth_scale.log (fun p=>(scale_pos p).ne')))

lemma original {r w : ℝ}(hr : 0<r)(hw : 1/4≤w) :
    Real.log (SinhResidualPhase.shape (r*w))=regular (r,w)-2*Real.log r := by
  have hw0 : 0<w := by linarith only [hw]
  have hs : 0<Real.sinh (r*w) := Real.sinh_pos_iff.mpr (mul_pos hr hw0)
  rw [SinhResidualPhase.shape_eq_coth_sq (mul_pos hr hw0).ne',Real.log_pow,
    Real.log_div (Real.cosh_pos _).ne' hs.ne']
  unfold regular
  rw [scale_eq hw,scaled_eq hr.ne',Real.log_div hs.ne' hr.ne']
  ring

def kernel (p : ℝ×ℝ) : ℝ := 2/(scale p*Real.cosh (p.1*p.2))

lemma kernel_pos (p : ℝ×ℝ) : 0<kernel p := by
  exact div_pos (by norm_num) (mul_pos (scale_pos p) (Real.cosh_pos _))

lemma smooth_kernel : ContDiff ℝ ∞ kernel :=
  contDiff_const.div (smooth_scale.mul (Real.contDiff_cosh.comp (contDiff_fst.mul contDiff_snd)))
    (fun p=>(mul_pos (scale_pos p) (Real.cosh_pos _)).ne')

lemma hasDerivAt_regular {r w : ℝ}(hw : 1/4<w) :
    HasDerivAt (fun t=>regular (r,t)) (-kernel (r,w)) w := by
  have hcosh := ((Real.hasDerivAt_cosh (r*w)).comp w ((hasDerivAt_id w).const_mul r)).log (Real.cosh_pos _).ne'
  have hscale := (hasDerivAt_scale (r:=r) hw).log (scale_pos (r,w)).ne'
  have he : scale (r,w)*r=Real.sinh (r*w) := by
    rw [scale_eq hw.le]
    unfold scaled
    calc w*quotient (r*w)*r=(r*w)*quotient (r*w) := by ring
         _ = _ := mul_quotient _
  refine ((hcosh.const_mul 2).sub (hscale.const_mul 2)).congr_deriv ?_
  unfold kernel
  simp only [mul_one,Function.comp_apply]
  field_simp [(scale_pos (r,w)).ne', (Real.cosh_pos (r*w)).ne']
  nlinarith only [Real.cosh_sq_sub_sinh_sq (r*w),congrArg (fun x : ℝ=>x*Real.sinh (r*w)) he]

/-- The regular phase has bounded true jets on the closed shell including radius zero. -/
lemma exists_jets (N : ℕ) : ∃C : ℝ,1≤C ∧ ∀n≤N,∀r∈Icc (0:ℝ) (1/2),∀w∈Icc (1/2:ℝ) 2,
    ‖iteratedFDeriv ℝ n (fun t=>regular (r,t)) w‖≤C := by
  obtain ⟨C,hC,hb⟩ := CompactJetBounds.exists_jet_bound smooth_regular
    (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0:ℝ) (1/2) ×ˢ Icc (1/2:ℝ) 2)) N
  exact ⟨C,hC,fun n hn r hr w hw=>(PartialJetNorm.norm_slice_snd_le smooth_regular n r w).trans (hb n hn (r,w) ⟨hr,hw⟩)⟩

/-- A fixed two-sided positive bound for the actual shell slope kernel. -/
lemma exists_kernel_bounds : ∃K : ℝ,1≤K ∧ ∀r∈Icc (0:ℝ) (1/2),∀w∈Icc (1/2:ℝ) 2,
    1/K≤kernel (r,w) ∧ kernel (r,w)≤K := by
  have hf : ContDiff ℝ ∞ (fun p : ℝ×ℝ=>(kernel p,(kernel p)⁻¹)) :=
    smooth_kernel.prodMk (smooth_kernel.inv (fun p=>(kernel_pos p).ne'))
  obtain ⟨K,hK,hb⟩ := CompactJetBounds.exists_jet_bound hf
    (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0:ℝ) (1/2) ×ˢ Icc (1/2:ℝ) 2)) 0
  refine ⟨K,hK,?_⟩
  intro r hr w hw
  have h := hb 0 le_rfl (r,w) ⟨hr,hw⟩
  simp only [norm_iteratedFDeriv_zero,Prod.norm_def,Real.norm_eq_abs,
    abs_of_pos (kernel_pos (r,w)),abs_of_pos (inv_pos.mpr (kernel_pos (r,w)))] at h
  refine ⟨?_,(le_max_left _ _).trans h⟩
  have hi := (le_max_right _ _).trans h
  have hh : 1≤K*kernel (r,w) := (div_le_iff₀ (kernel_pos (r,w))).mp (by simpa only [one_div] using hi)
  exact (div_le_iff₀ (by linarith only [hK] : 0<K)).mpr (by nlinarith only [hh])

end DirichletWeylBound.SinhShellMellinPhase
