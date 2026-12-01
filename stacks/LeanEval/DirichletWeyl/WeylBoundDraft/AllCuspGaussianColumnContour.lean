module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactGaussianMellin
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspExtendedColumn
public import LeanEval.DirichletWeyl.WeylBoundDraft.StripGaussianSchwartz
public import LeanEval.DirichletWeyl.WeylBoundDraft.VerticalContour
public import LeanEval.DirichletWeyl.WeylBoundDraft.HorizontalContourShift

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspGaussianColumnContour
open Classical Complex UpperHalfPlane Set MeasureTheory AllCuspLogPackets

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

def kernel (ε : ℝ) (a : CompactSmoothL2Tests.space) (j : SingularCusp χ) (z : ℍ) (s : ℂ) : ℂ :=
  CompactGaussianMellin.value ε a s*AllCuspExtendedColumn.column χ j z s

lemma analyticAt_kernel (hχ : χ^2≠1) (ε : ℝ) (a : CompactSmoothL2Tests.space)
    (j : SingularCusp χ) (z : ℍ) {s : ℂ} (hs : 1/2≤s.re) :
    AnalyticAt ℂ (kernel χ ε a j z) s :=
  ((CompactGaussianMellin.analytic_value ε a).analyticAt s).mul
    (AllCuspExtendedColumn.analyticAt_column χ hχ j z hs)

lemma inverse_square_bound (hχ : χ^2≠1) {ε : ℝ} (hε : 0<ε) (a : CompactSmoothL2Tests.space)
    (j : SingularCusp χ) (z : ℍ) : ∃ C : ℝ,0≤C ∧ ∀s : ℂ,1/2≤s.re→s.re≤3/2→
      ‖kernel χ ε a j z s‖≤C/(1+|s.im|)^2 := by
  obtain ⟨C,hC,hc⟩ := CompactGaussianMellin.strip_bound hε a (B:=1) (by norm_num)
  obtain ⟨D,hD,hd⟩ := AllCuspExtendedColumn.strip_bound χ hχ j (K:={z}) isCompact_singleton
  obtain ⟨M,hM,hm⟩ := StripGaussianSchwartz.weighted_gaussian_bound
    (a:=1/(8*ε)) (by positivity) Real.pi 15
  refine ⟨C*D*M,by positivity,?_⟩
  intro s hs hsu
  have hc' := hc s (by rw [abs_of_nonneg (by linarith : 0≤s.re-1/2)];linarith)
  have hd' := hd z (mem_singleton z) s hs hsu
  have hnorm : ‖kernel χ ε a j z s‖≤
      C*D*((1+|s.im|)^13*Real.exp (-(1/(8*ε))*s.im^2+Real.pi*|s.im|)) := by
    unfold kernel
    rw [norm_mul]
    apply (mul_le_mul hc' hd' (norm_nonneg _) (by positivity)).trans_eq
    rw [Real.exp_add,show -s.im^2/(8*ε)=-(1/(8*ε))*s.im^2 by ring]
    ring
  apply (le_div_iff₀ (by positivity : 0<(1+|s.im|)^2)).mpr
  calc
    _ ≤ (C*D*((1+|s.im|)^13*Real.exp (-(1/(8*ε))*s.im^2+Real.pi*|s.im|)))*(1+|s.im|)^2 :=
      mul_le_mul_of_nonneg_right hnorm (sq_nonneg _)
    _ = C*D*((1+|s.im|)^15*Real.exp (-(1/(8*ε))*s.im^2+Real.pi*|s.im|)) := by
      rw [show (15:ℕ)=13+2 from rfl,pow_add]
      ring
    _ ≤ C*D*M := mul_le_mul_of_nonneg_left (hm s.im) (by positivity)

/-- A genuine absolutely convergent contour shift from Re(s)=3/2 to the critical line for the
original normalized columns and the exact compact-frequency Gaussian convolution. -/
lemma shift (hχ : χ^2≠1) {ε : ℝ} (hε : 0<ε) (a : CompactSmoothL2Tests.space)
    (j : SingularCusp χ) (z : ℍ) :
    VerticalContour.verticalIntegral (kernel χ ε a j z) (3/2)=
      VerticalContour.verticalIntegral (kernel χ ε a j z) (1/2) := by
  obtain ⟨C,hC,hc⟩ := inverse_square_bound χ hχ hε a j z
  obtain ⟨hi,ht,hb⟩ := HorizontalContourShift.inverse_square C
  apply VerticalContour.vertical_integral_eq_of_majorant _ (3/2) (1/2) _ _ hi _ ht hb
  · intro s hs
    change s.re∈uIcc (3/2:ℝ) (1/2) at hs
    rw [uIcc_of_ge (by norm_num : (1/2:ℝ)≤3/2),mem_Icc] at hs
    exact (analyticAt_kernel χ hχ ε a j z hs.1).differentiableAt.differentiableWithinAt
  · intro x hx t
    rw [uIcc_of_ge (by norm_num : (1/2:ℝ)≤3/2),mem_Icc] at hx
    simpa using hc ((x:ℂ)+(t:ℂ)*Complex.I) (by simpa using hx.1) (by simpa using hx.2)

end DirichletWeylBound.AllCuspGaussianColumnContour
