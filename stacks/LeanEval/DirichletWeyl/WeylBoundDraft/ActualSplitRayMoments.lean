module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualSplitRayDifferentiation
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualSplitRayMoments
open Complex UpperHalfPlane MeasureTheory Set Filter
open EffectiveNebentypus AutomorphicLaplacian ActualSplitRaySmooth ActualSplitRayDomination
open scoped ContDiff Topology
variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q) (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)
  (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ)

/-- Genuine polynomially weighted upper-tail moments, retaining the original mixed jets. -/
def moment (n h k : ℕ) (s : ℝ) : ℂ :=
  ∫t : ℝ in Ioi 1,(t:ℂ)^n*tailJet χ u lam he hc h k t s

omit [NeZero q] in
lemma integrable_envelope (n : ℕ) {c : ℝ} (hc : 0<c) (B : ℝ) :
    IntegrableOn (fun t : ℝ=>t^n*(B*Real.exp (-c*t))) (Ioi 1) := by
  have H : IntegrableOn (fun t : ℝ=>t^n*Real.exp (-c*t)) (Ioi 0) := by
    simpa only [Real.rpow_natCast,Real.rpow_one] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (s:=(n:ℝ)) (p:=1)
        (by have := Nat.cast_nonneg (α:=ℝ) n;linarith) (by norm_num) hc
  simpa only [IntegrableOn,mul_left_comm] using! (H.mono_set (Ioi_subset_Ioi (by norm_num : (0:ℝ)≤1))).const_mul B

lemma continuousOn_weightedJet (n h k : ℕ) (s : ℝ) :
    ContinuousOn (fun t : ℝ=>(t:ℂ)^n*tailJet χ u lam he hc h k t s) (Ioi 0) :=
  (Complex.continuous_ofReal.pow n).continuousOn.mul (continuousOn_tailJet χ u lam he hc h k s)

lemma continuousOn_weightedDerivative (n h k : ℕ) (s : ℝ) :
    ContinuousOn (fun t : ℝ=>(t:ℂ)^n*tailDerivative χ u lam he hc h k t s) (Ioi 0) :=
  (Complex.continuous_ofReal.pow n).continuousOn.mul (continuousOn_tailDerivative χ u lam he hc h k s)

lemma integrableOn_weightedJet (n h k : ℕ) (s : ℝ) :
    IntegrableOn (fun t : ℝ=>(t:ℂ)^n*tailJet χ u lam he hc h k t s) (Ioi 1) := by
  obtain ⟨c,B,hc',hB,hbound⟩ := norm_pulledJet_exp_decay χ u lam he hc h k (isCompact_singleton (x:=s))
  apply (integrable_envelope n hc' B).mono'
    (((continuousOn_weightedJet χ u lam he hc n h k s).mono (Ioi_subset_Ioi (by norm_num))).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0<t := lt_trans zero_lt_one ht
  have hnorm : ‖(t:ℂ)⁻¹‖≤1 := by
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht0]
    exact (inv_le_one₀ ht0).mpr ht.le
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht0]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hnorm).trans
    (hbound s (mem_singleton s) t ht.le))

lemma hasDerivAt_integral (n h k : ℕ) (s : ℝ) :
    IntegrableOn (fun t : ℝ=>(t:ℂ)^n*tailDerivative χ u lam he hc h k t s) (Ioi 1) ∧
    HasDerivAt (moment χ u lam he hc n h k)
      (∫t : ℝ in Ioi 1,(t:ℂ)^n*tailDerivative χ u lam he hc h k t s) s := by
  obtain ⟨c,B,hc',hB,hbound⟩ := norm_tailDerivative_exp_decay χ u lam he hc h k
    (isCompact_Icc (a:=s-1) (b:=s+1))
  apply hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s:=Icc (s-1) (s+1)) (bound:=fun t : ℝ=>t^n*(B*Real.exp (-c*t)))
    (Icc_mem_nhds (by linarith) (by linarith))
    (Filter.Eventually.of_forall (fun x=>
      ((continuousOn_weightedJet χ u lam he hc n h k x).mono (Ioi_subset_Ioi (by norm_num))).aestronglyMeasurable measurableSet_Ioi))
    (integrableOn_weightedJet χ u lam he hc n h k s)
    (((continuousOn_weightedDerivative χ u lam he hc n h k s).mono
      (Ioi_subset_Ioi (by norm_num))).aestronglyMeasurable measurableSet_Ioi)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro x hx
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (lt_trans zero_lt_one ht)]
    exact mul_le_mul_of_nonneg_left (hbound x hx t ht.le) (pow_nonneg (le_of_lt (lt_trans zero_lt_one ht)) n)
  · exact integrable_envelope n hc' B
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact fun x _=>(hasDerivAt_tailJet χ u lam he hc h k (lt_trans zero_lt_one ht) x).const_mul ((t:ℂ)^n)

/-- Parameter differentiation raises the genuine radial moment and one actual plane-jet index. -/
lemma hasDerivAt_moment (n h k : ℕ) (s : ℝ) :
    HasDerivAt (moment χ u lam he hc n h k)
      (((deriv (direction q) s).1:ℂ)*moment χ u lam he hc (n+1) (h+1) k s+
       ((deriv (direction q) s).2:ℂ)*moment χ u lam he hc (n+1) h (k+1) s) s := by
  have H := (hasDerivAt_integral χ u lam he hc n h k s).2
  have heq : (∫t : ℝ in Ioi 1,(t:ℂ)^n*tailDerivative χ u lam he hc h k t s)=
      ((deriv (direction q) s).1:ℂ)*moment χ u lam he hc (n+1) (h+1) k s+
      ((deriv (direction q) s).2:ℂ)*moment χ u lam he hc (n+1) h (k+1) s := by
    rw [moment,moment,←integral_const_mul,←integral_const_mul,←integral_add
      ((integrableOn_weightedJet χ u lam he hc (n+1) (h+1) k s).const_mul _)
      ((integrableOn_weightedJet χ u lam he hc (n+1) h (k+1) s).const_mul _)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    rw [tailDerivative,EisensteinSpatialKernel.gradient_apply,tailJet,tailJet,pow_succ]
    have ht' : (t:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_trans zero_lt_one ht))
    field_simp
  rw [heq] at H
  exact H

lemma contDiff_moment_nat (N n h k : ℕ) : ContDiff ℝ N (moment χ u lam he hc n h k) := by
  induction N generalizing n h k with
  | zero =>
    exact contDiff_zero.mpr (show Differentiable ℝ (moment χ u lam he hc n h k) from
      fun s=>(hasDerivAt_moment χ u lam he hc n h k s).differentiableAt).continuous
  | succ N ih =>
    rw [show ((N+1:ℕ):ℕ∞ω)=(N:ℕ∞ω)+1 by simp,contDiff_succ_iff_deriv]
    refine ⟨fun s=>(hasDerivAt_moment χ u lam he hc n h k s).differentiableAt,by simp,?_⟩
    have heq : deriv (moment χ u lam he hc n h k)=(fun s=>
        ((deriv (direction q) s).1:ℂ)*moment χ u lam he hc (n+1) (h+1) k s+
        ((deriv (direction q) s).2:ℂ)*moment χ u lam he hc (n+1) h (k+1) s) :=
      funext (fun s=>(hasDerivAt_moment χ u lam he hc n h k s).deriv)
    rw [heq]
    have hd : ContDiff ℝ N (deriv (direction q)) :=
      ((contDiff_infty_iff_deriv.mp (contDiff_direction (q:=q))).2).of_le (by simp)
    exact ((Complex.ofRealCLM.contDiff.comp hd.fst).mul (ih (n+1) (h+1) k)).add
      ((Complex.ofRealCLM.contDiff.comp hd.snd).mul (ih (n+1) h (k+1)))

lemma contDiff_moment (n h k : ℕ) : ContDiff ℝ ∞ (moment χ u lam he hc n h k) :=
  contDiff_infty.mpr (fun N=>contDiff_moment_nat χ u lam he hc N n h k)

include hc in
/-- Smoothness of the literal original whole slanted period, with all interchanges proved. -/
lemma contDiff_rayPeriod (hR : OriginalReflection.operator χ u.val=u.val) :
    ContDiff ℝ ∞ (TernaryThetaRamifiedSplitPeriod.rayPeriod (OriginalGaussTwist.function χ u lam he)) := by
  have heq : TernaryThetaRamifiedSplitPeriod.rayPeriod (OriginalGaussTwist.function χ u lam he)=
      (fun s=>2*moment χ u lam he hc 0 0 0 s) := by
    funext s
    rw [ActualSplitRayTail.rayPeriod_eq_tail χ u lam he hc hR s]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    change (t:ℂ)⁻¹*ActualSplitRayTail.profile χ u lam he s t=
      (t:ℂ)^0*((t:ℂ)⁻¹*pulledJet χ u lam he hc 0 0 t s)
    rw [pow_zero,one_mul,pulledJet_zero χ u lam he hc s (lt_trans zero_lt_one ht)]
  rw [heq]
  exact contDiff_const.mul (contDiff_moment χ u lam he hc 0 0 0)

lemma basis_contDiff_rayPeriod {χ : DirichletCharacter ℂ q} (B : OriginalCubicSpectralBasis.Basis χ)
    (k : B.ι) (hk : B.parity k=1) :
    ContDiff ℝ ∞ (TernaryThetaRamifiedSplitPeriod.rayPeriod
      (OriginalGaussTwist.function χ (B.vector k) (B.lam k) (B.he k))) := by
  apply contDiff_rayPeriod χ (B.vector k) (B.lam k) (B.he k) (B.e k).property
  simpa only [OriginalCubicSpectralBasis.Basis.vector,hk,Complex.ofReal_one,one_smul] using B.reflection k

end DirichletWeylBound.ActualSplitRayMoments
