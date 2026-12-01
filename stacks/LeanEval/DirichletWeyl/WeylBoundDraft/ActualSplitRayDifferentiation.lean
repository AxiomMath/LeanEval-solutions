module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualSplitRayDomination
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualSplitRayDifferentiation
open Complex UpperHalfPlane MeasureTheory Set Filter
open EffectiveNebentypus AutomorphicLaplacian ActualSplitRaySmooth ActualSplitRayDomination
open scoped ContDiff Topology
variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q) (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)
  (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ)

lemma integrableOn_tailJet (h k : ℕ) (s : ℝ) :
    IntegrableOn (fun t=>tailJet χ u lam he hc h k t s) (Ioi 1) := by
  obtain ⟨c,B,hc',hB,hbound⟩ := norm_pulledJet_exp_decay χ u lam he hc h k (isCompact_singleton (x:=s))
  apply ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hc') 1).const_mul B).mono'
    (((continuousOn_tailJet χ u lam he hc h k s).mono (Ioi_subset_Ioi (by norm_num))).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0<t := lt_trans zero_lt_one ht
  have hnorm : ‖(t:ℂ)⁻¹‖≤1 := by
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht0]
    exact (inv_le_one₀ ht0).mpr ht.le
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hnorm).trans
    (hbound s (mem_singleton s) t ht.le))

/-- Actual differentiation under the fixed upper-tail integral: all domination and measurability
are supplied by genuine original mixed jets. -/
lemma hasDerivAt_integral_tailJet (h k : ℕ) (s : ℝ) :
    IntegrableOn (fun t=>tailDerivative χ u lam he hc h k t s) (Ioi 1) ∧
    HasDerivAt (fun x=>∫ t : ℝ in Ioi 1,tailJet χ u lam he hc h k t x)
      (∫ t : ℝ in Ioi 1,tailDerivative χ u lam he hc h k t s) s := by
  obtain ⟨c,B,hc',hB,hbound⟩ := norm_tailDerivative_exp_decay χ u lam he hc h k
    (isCompact_Icc (a:=s-1) (b:=s+1))
  apply hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s:=Icc (s-1) (s+1)) (bound:=fun t : ℝ=>B*Real.exp (-c*t))
    (Icc_mem_nhds (by linarith) (by linarith))
    (Filter.Eventually.of_forall (fun x=>
      ((continuousOn_tailJet χ u lam he hc h k x).mono (Ioi_subset_Ioi (by norm_num))).aestronglyMeasurable measurableSet_Ioi))
    (integrableOn_tailJet χ u lam he hc h k s)
    (((continuousOn_tailDerivative χ u lam he hc h k s).mono
      (Ioi_subset_Ioi (by norm_num))).aestronglyMeasurable measurableSet_Ioi)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact fun x hx=>hbound x hx t ht.le
  · exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos hc') 1).const_mul B
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact fun x _=>hasDerivAt_tailJet χ u lam he hc h k (lt_trans zero_lt_one ht) x

/-- The derivative belongs to the literal original whole-ray period of an even source. -/
lemma hasDerivAt_rayPeriod (hR : OriginalReflection.operator χ u.val=u.val) (s : ℝ) :
    HasDerivAt (TernaryThetaRamifiedSplitPeriod.rayPeriod (OriginalGaussTwist.function χ u lam he))
      (2*∫ t : ℝ in Ioi 1,tailDerivative χ u lam he hc 0 0 t s) s := by
  have hfun : TernaryThetaRamifiedSplitPeriod.rayPeriod (OriginalGaussTwist.function χ u lam he)=
      (fun x=>2*∫ t : ℝ in Ioi 1,tailJet χ u lam he hc 0 0 t x) := by
    funext x
    rw [ActualSplitRayTail.rayPeriod_eq_tail χ u lam he hc hR x]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    change (t:ℂ)⁻¹*ActualSplitRayTail.profile χ u lam he x t=
      (t:ℂ)⁻¹*pulledJet χ u lam he hc 0 0 t x
    rw [pulledJet_zero χ u lam he hc x (lt_trans zero_lt_one ht)]
  rw [hfun]
  exact (hasDerivAt_integral_tailJet χ u lam he hc 0 0 s).2.const_mul 2

lemma basis_hasDerivAt_rayPeriod {χ : DirichletCharacter ℂ q} (B : OriginalCubicSpectralBasis.Basis χ)
    (k : B.ι) (hk : B.parity k=1) (s : ℝ) :
    HasDerivAt (TernaryThetaRamifiedSplitPeriod.rayPeriod
      (OriginalGaussTwist.function χ (B.vector k) (B.lam k) (B.he k)))
      (2*∫ t : ℝ in Ioi 1,tailDerivative χ (B.vector k) (B.lam k) (B.he k) (B.e k).property 0 0 t s) s := by
  apply hasDerivAt_rayPeriod χ (B.vector k) (B.lam k) (B.he k) (B.e k).property
  simpa only [OriginalCubicSpectralBasis.Basis.vector,hk,Complex.ofReal_one,one_smul] using B.reflection k

end DirichletWeylBound.ActualSplitRayDifferentiation
