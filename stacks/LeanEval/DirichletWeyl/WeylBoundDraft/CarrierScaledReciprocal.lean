module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortSinhReciprocal
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierResidualPhase
public import Mathlib.Analysis.Complex.RemovableSingularity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set Filter
open scoped ContDiff Topology
namespace DirichletWeylBound.CarrierScaledReciprocal

/-- The removable sinh(x)/x quotient, including its true value at zero. -/
def sinhc (x : ℝ) : ℝ := (dslope Complex.sinh 0 (x:ℂ)).re

lemma smooth_sinhc : ContDiff ℝ ∞ sinhc := by
  have hd : Differentiable ℂ (dslope Complex.sinh 0) :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope Filter.univ_mem).mpr
      Complex.differentiable_sinh.differentiableOn)
  exact Complex.reCLM.contDiff.comp ((hd.contDiff.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff)

lemma mul_sinhc (x : ℝ) : x*sinhc x=Real.sinh x := by
  have h := congrArg Complex.re (sub_smul_dslope Complex.sinh 0 (x:ℂ))
  simpa [sinhc,smul_eq_mul,Complex.mul_re,←Complex.ofReal_sinh] using h

/-- The normalized hyperbolic slope is smooth even at the scaling parameter R=0. -/
def kernel (R u : ℝ) : ℝ := u*sinhc (R*u)/(Real.cosh (R*u))^3

def coefficient (R r c u : ℝ) : ℂ := (ShortSinhReciprocal.regularInv (r*kernel R u+c) : ℝ)

lemma kernel_identity (R u : ℝ) : R*kernel R u=Real.sinh (R*u)/(Real.cosh (R*u))^3 := by
  unfold kernel
  calc
    _ = ((R*u)*sinhc (R*u))/(Real.cosh (R*u))^3 := by ring
    _ = _ := by rw [mul_sinhc]

lemma smooth_family : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × (ℝ × ℝ)) => coefficient p.2.1 p.2.2.1 p.2.2.2 p.1) := by
  unfold coefficient kernel
  apply Complex.ofRealCLM.contDiff.comp
  apply ShortSinhReciprocal.smooth_regularInv.comp
  apply ContDiff.add _ contDiff_snd.snd.snd
  apply ContDiff.mul contDiff_snd.snd.fst
  apply ContDiff.div _ _ (fun p => pow_ne_zero 3 (Real.cosh_pos _).ne')
  · exact contDiff_fst.mul (smooth_sinhc.comp (contDiff_snd.fst.mul contDiff_fst))
  · exact (Real.contDiff_cosh.comp (contDiff_snd.fst.mul contDiff_fst)).pow 3

lemma smooth_coefficient (R r c : ℝ) : ContDiff ℝ ∞ (coefficient R r c) :=
  smooth_family.comp (contDiff_id.prodMk (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => (R,(r,c)))))

/-- Finite uniform bounds on every genuine reciprocal derivative on a compact parameter chart. -/
lemma exists_derivative_bound (n : ℕ) (B : ℝ) : ∃ D : ℝ, 1≤D ∧
    ∀ R r c : ℝ, |R|≤1 → |r|≤B → |c|≤B → ∀ j≤n, ∀ u : ℝ, |u|≤2 →
      ‖iteratedDeriv j (coefficient R r c) u‖≤D := by
  have hc : Continuous (fun p : ℝ × (ℝ × (ℝ × ℝ)) => ∑ j ∈ Finset.range (n+1),
      ‖iteratedFDeriv ℝ j (fun u => coefficient p.2.1 p.2.2.1 p.2.2.2 u) p.1‖) :=
    continuous_finsetSum _ (fun j _ => (JointSmoothIntegral.contDiff_partial_jets smooth_family j).continuous.norm)
  have hk := (isCompact_Icc : IsCompact (Icc (-2:ℝ) 2)).prod
    ((isCompact_Icc : IsCompact (Icc (-1:ℝ) 1)).prod
      ((isCompact_Icc : IsCompact (Icc (-B) B)).prod (isCompact_Icc : IsCompact (Icc (-B) B))))
  obtain ⟨D,hD⟩ := hk.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max D 1,le_max_right _ _,?_⟩
  intro R r c hR hr hcc j hj u hu
  rw [←norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  calc
    _ ≤ ∑ k ∈ Finset.range (n+1), ‖iteratedFDeriv ℝ k (fun u => coefficient R r c u) u‖ :=
      Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (by omega))
    _ ≤ |∑ k ∈ Finset.range (n+1), ‖iteratedFDeriv ℝ k (fun u => coefficient R r c u) u‖| := le_abs_self _
    _ ≤ D := hD (u,(R,(r,c))) ⟨abs_le.mp hu,abs_le.mp hR,abs_le.mp hr,abs_le.mp hcc⟩
    _ ≤ _ := le_max_left _ _

lemma coefficient_identity {R r c u : ℝ} (h : 1/2≤|r*kernel R u+c|) :
    coefficient R r c u*(r*kernel R u+c : ℝ)=1 := by
  rw [coefficient,←Complex.ofReal_mul,ShortSinhReciprocal.reciprocal_identity h,Complex.ofReal_one]

end DirichletWeylBound.CarrierScaledReciprocal
