module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspQuadraticColumnResidue
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspGaussianColumnContour
public import LeanEval.DirichletWeyl.WeylBoundDraft.StripDecayResidue

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspQuadraticGaussianContour
open Classical Complex UpperHalfPlane Set MeasureTheory AllCuspLogPackets
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

def kernel (ε : ℝ) (a : CompactSmoothL2Tests.space) (j : SingularCusp χ) (z : ℍ) (s : ℂ) : ℂ :=
  CompactGaussianMellin.value ε a s*AllCuspPoleRegularizedColumn.column χ j z s

lemma analyticAt_kernel (ε : ℝ) (a : CompactSmoothL2Tests.space)
    (j : SingularCusp χ) (z : ℍ) {s : ℂ} (hs : 1/2≤s.re) :
    AnalyticAt ℂ (kernel χ ε a j z) s :=
  ((CompactGaussianMellin.analytic_value ε a).analyticAt s).mul
    (AllCuspPoleRegularizedColumn.analyticAt_column χ j z hs)

lemma inverse_square_bound {ε : ℝ} (hε : 0<ε) (a : CompactSmoothL2Tests.space)
    (j : SingularCusp χ) (z : ℍ) : ∃ C : ℝ,0≤C ∧ ∀s : ℂ,1/2≤s.re→s.re≤3/2→
      ‖kernel χ ε a j z s‖≤C/(1+|s.im|)^2 := by
  obtain ⟨C,hC,hc⟩ := CompactGaussianMellin.strip_bound hε a (B:=1) (by norm_num)
  obtain ⟨D,hD,hd⟩ := AllCuspPoleRegularizedColumn.strip_bound χ j (K:={z}) isCompact_singleton
  obtain ⟨M,hM,hm⟩ := StripGaussianSchwartz.weighted_gaussian_bound
    (a:=1/(8*ε)) (by positivity) Real.pi 16
  refine ⟨C*D*M,by positivity,?_⟩
  intro s hs hsu
  have hc' := hc s (by rw [abs_of_nonneg (by linarith : 0≤s.re-1/2)];linarith)
  have hd' := hd z (mem_singleton z) s hs hsu
  have hnorm : ‖kernel χ ε a j z s‖≤
      C*D*((1+|s.im|)^14*Real.exp (-(1/(8*ε))*s.im^2+Real.pi*|s.im|)) := by
    unfold kernel
    rw [norm_mul]
    apply (mul_le_mul hc' hd' (norm_nonneg _) (by positivity)).trans_eq
    rw [Real.exp_add,show -s.im^2/(8*ε)=-(1/(8*ε))*s.im^2 by ring]
    ring
  apply (le_div_iff₀ (by positivity : 0<(1+|s.im|)^2)).mpr
  calc
    _ ≤ (C*D*((1+|s.im|)^14*Real.exp (-(1/(8*ε))*s.im^2+Real.pi*|s.im|)))*(1+|s.im|)^2 :=
      mul_le_mul_of_nonneg_right hnorm (sq_nonneg _)
    _ = C*D*((1+|s.im|)^16*Real.exp (-(1/(8*ε))*s.im^2+Real.pi*|s.im|)) := by
      rw [show (16:ℕ)=14+2 from rfl,pow_add]
      ring
    _ ≤ C*D*M := mul_le_mul_of_nonneg_left (hm s.im) (by positivity)

/-- Center the actual pole-regularized Gaussian kernel at the genuine pole s=1. -/
def centered (ε : ℝ) (a : CompactSmoothL2Tests.space) (j : SingularCusp χ) (z : ℍ) (s : ℂ) : ℂ :=
  kernel χ ε a j z (s+1)

lemma centered_decay {ε : ℝ} (hε : 0<ε) (a : CompactSmoothL2Tests.space)
    (j : SingularCusp χ) (z : ℍ) : ∃ C : ℝ,0<C ∧ ∀x∈uIcc (-(1/2:ℝ)) (1/2),∀t : ℝ,
      ‖centered χ ε a j z ((x:ℂ)+(t:ℂ)*Complex.I)‖≤C/(1+|t|)^2 := by
  obtain ⟨C,hC,hc⟩ := inverse_square_bound χ hε a j z
  refine ⟨C+1,by positivity,?_⟩
  intro x hx t
  rw [uIcc_of_le (by norm_num)] at hx
  apply (hc (((x:ℂ)+(t:ℂ)*Complex.I)+1) (by simp;linarith [hx.1]) (by simp;linarith [hx.2])).trans
  simp only [add_im,mul_im,ofReal_re,ofReal_im,Complex.I_im,Complex.I_re,mul_one,mul_zero,add_zero,zero_add,one_im]
  exact div_le_div_of_nonneg_right (show C≤C+1 by linarith) (sq_nonneg (1+|t|))

lemma vertical_centered (ε : ℝ) (a : CompactSmoothL2Tests.space) (j : SingularCusp χ)
    (z : ℍ) {c : ℝ} (hc : c≠0) :
    VerticalContour.verticalIntegral (fun s=>centered χ ε a j z s/s) c=
      ∫t : ℝ,AllCuspGaussianColumnContour.kernel χ ε a j z (((c+1:ℝ):ℂ)+(t:ℂ)*Complex.I) := by
  unfold VerticalContour.verticalIntegral
  apply integral_congr_ae
  filter_upwards [] with t
  have hne : ((c:ℂ)+(t:ℂ)*Complex.I)+1≠1 := by
    intro he
    have hh := congrArg Complex.re he
    simp only [add_re,mul_re,ofReal_re,ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,one_re] at hh
    exact hc (by linarith)
  rw [centered,kernel,AllCuspPoleRegularizedColumn.column_eq χ j z hne]
  have hz : (c:ℂ)+(t:ℂ)*Complex.I≠0 := by
    intro he
    exact hc (by simpa using congrArg Complex.re he)
  have he : ((c:ℂ)+(t:ℂ)*Complex.I)+1=((c+1:ℝ):ℂ)+(t:ℂ)*Complex.I := by push_cast;ring
  rw [AllCuspGaussianColumnContour.kernel,←he]
  field_simp
  ring

/-- Genuine quadratic Gaussian shift crosses the actual pole with its exact constant residue. -/
lemma shift (hχ : χ^2=1) {ε : ℝ} (hε : 0<ε) (a : CompactSmoothL2Tests.space)
    (j : SingularCusp χ) (z : ℍ) :
    (∫t : ℝ,AllCuspGaussianColumnContour.kernel χ ε a j z ((3/2:ℂ)+(t:ℂ)*Complex.I))-
      (∫t : ℝ,AllCuspGaussianColumnContour.kernel χ ε a j z ((1/2:ℂ)+(t:ℂ)*Complex.I))=
      (2*Real.pi:ℂ)*(CompactGaussianMellin.value ε a 1/(QuadraticConstantVector.covolume q:ℂ)) := by
  have hd : DifferentiableOn ℂ (centered χ ε a j z) {s | s.re∈uIcc (-(1/2:ℝ)) (1/2)} := by
    intro s hs
    rw [uIcc_of_le (by norm_num)] at hs
    exact ((analyticAt_kernel χ ε a j z (s:=s+1) (by simp;linarith [hs.1])).comp
      (f:=fun s : ℂ=>s+1) (analyticAt_id.add analyticAt_const)).differentiableAt.differentiableWithinAt
  have H := StripDecayResidue.vertical_residue_of_decay (centered χ ε a j z)
    (by norm_num : (0:ℝ)<1/2) hd (centered_decay χ hε a j z)
  rw [vertical_centered χ ε a j z (by norm_num : (1/2:ℝ)≠0),
    vertical_centered χ ε a j z (by norm_num : -(1/2:ℝ)≠0)] at H
  norm_num only [show (1/2:ℝ)+1=3/2 by norm_num,show -(1/2:ℝ)+1=1/2 by norm_num,
    Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_one] at H
  simpa only [centered,zero_add,kernel,AllCuspQuadraticColumnResidue.column_one χ hχ,div_eq_mul_inv] using H

end DirichletWeylBound.AllCuspQuadraticGaussianContour
