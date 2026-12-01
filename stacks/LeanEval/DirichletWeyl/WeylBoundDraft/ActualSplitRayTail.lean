module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SplitRaySymmetry
public import LeanEval.DirichletWeyl.WeylBoundDraft.MellinSelfInversionHalf

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualSplitRayTail
open UpperHalfPlane Complex MeasureTheory Set
open OriginalSplitCoordinates TernaryThetaRamifiedSplitPeriod
open EffectiveNebentypus AutomorphicLaplacian
variable {q : ℕ} [NeZero q]

/-- The actual angular Mellin scale of the original conductor-q² Fricke action. -/
def scale (q : ℕ) (s : ℝ) : ℝ := (q:ℝ)*Real.sqrt (1+s^2)

lemma scale_pos (s : ℝ) : 0<scale q s := by
  unfold scale
  have hq : (0:ℝ)<q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  positivity

omit [NeZero q] in
lemma scale_sq (s : ℝ) : scale q s^2=(q:ℝ)^2*(1+s^2) := by
  rw [scale,mul_pow,Real.sq_sqrt (by positivity)]

variable (χ : DirichletCharacter ℂ q) (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)

/-- Original Gauss twist on the angularly scaled ray; its splitting height is exactly t=1. -/
def profile (s t : ℝ) : ℂ := OriginalGaussTwist.function χ u lam he (ray s (t/scale q s))

lemma scaled_integrable (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) (s : ℝ) :
    IntegrableOn (fun t : ℝ=>(t:ℂ)⁻¹*profile χ u lam he s t) (Ioi 0) := by
  have hi : MellinConvergent (fun y : ℝ=>OriginalGaussTwist.function χ u lam he (ray s y)) 0 := by
    simpa only [MellinConvergent,zero_sub,Complex.cpow_neg_one,smul_eq_mul] using
      SplitRaySymmetry.actual_ray_integrable χ u lam he hc s
  have ht := (MellinConvergent.comp_mul_left (inv_pos.mpr (scale_pos (q:=q) s))).mpr hi
  simpa only [MellinConvergent,zero_sub,Complex.cpow_neg_one,smul_eq_mul,
    profile,div_eq_mul_inv,mul_comm] using ht

/-- The multiplicative measure has no extra q or angular factor under the actual scaling. -/
lemma scaled_integral (s : ℝ) :
    (∫ t : ℝ in Ioi 0,(t:ℂ)⁻¹*profile χ u lam he s t)=
      rayPeriod (OriginalGaussTwist.function χ u lam he) s := by
  have h := mellin_comp_mul_right (fun y : ℝ=>OriginalGaussTwist.function χ u lam he (ray s y))
    (0:ℂ) (inv_pos.mpr (scale_pos (q:=q) s))
  simpa only [mellin,zero_sub,Complex.cpow_neg_one,smul_eq_mul,neg_zero,Complex.cpow_zero,
    one_mul,profile,rayPeriod,div_eq_mul_inv] using h

lemma profile_inversion (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ)
    (hR : OriginalReflection.operator χ u.val=u.val) (s : ℝ) {t : ℝ} (ht : 0<t) :
    profile χ u lam he s (1/t)=profile χ u lam he s t := by
  have h := SplitRaySymmetry.actual_self_inversion χ u lam he hc 1
    (by simpa only [one_smul] using hR) s (div_pos ht (scale_pos (q:=q) s))
  rw [one_mul,←scale_sq s] at h
  have heq : 1/(scale q s^2*(t/scale q s))=(1/t)/scale q s := by field_simp
  simpa only [heq,profile] using h

/-- Actual original even source: the whole convergent slanted period is twice a fixed upper tail.
This identity is the source of later parameter differentiation, with no lower-end interchange assumed. -/
lemma rayPeriod_eq_tail (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ)
    (hR : OriginalReflection.operator χ u.val=u.val) (s : ℝ) :
    rayPeriod (OriginalGaussTwist.function χ u lam he) s=
      2*∫ t : ℝ in Ioi 1,(t:ℂ)⁻¹*profile χ u lam he s t := by
  rw [←scaled_integral χ u lam he s]
  exact MellinSelfInversionHalf.integral_eq_twice _ (scaled_integrable χ u lam he hc s)
    (fun t ht=>profile_inversion χ u lam he hc hR s ht)

lemma basis_rayPeriod_eq_tail {χ : DirichletCharacter ℂ q} (B : OriginalCubicSpectralBasis.Basis χ)
    (k : B.ι) (hk : B.parity k=1) (s : ℝ) :
    rayPeriod (OriginalGaussTwist.function χ (B.vector k) (B.lam k) (B.he k)) s=
      2*∫ t : ℝ in Ioi 1,(t:ℂ)⁻¹*profile χ (B.vector k) (B.lam k) (B.he k) s t := by
  apply rayPeriod_eq_tail χ (B.vector k) (B.lam k) (B.he k) (B.e k).property
  simpa only [OriginalCubicSpectralBasis.Basis.vector,hk,Complex.ofReal_one,one_smul] using B.reflection k

end DirichletWeylBound.ActualSplitRayTail
