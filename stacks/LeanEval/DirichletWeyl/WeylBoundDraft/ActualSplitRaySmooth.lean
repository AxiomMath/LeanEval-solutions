module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalGaussTwistMixedJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualSplitRayTail

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualSplitRaySmooth
open Complex UpperHalfPlane MeasureTheory Set
open EffectiveNebentypus AutomorphicLaplacian OriginalGaussTwistMixedJets EisensteinSpatialKernel
open scoped ContDiff
variable {q : ℕ} [NeZero q]

/-- The actual positive-height angular direction, with scale fixed by original Fricke inversion. -/
def direction (q : ℕ) (s : ℝ) : ℝ×ℝ :=
  (s/ActualSplitRayTail.scale q s,1/ActualSplitRayTail.scale q s)

lemma contDiff_direction : ContDiff ℝ ∞ (direction q) := by
  have hroot : ContDiff ℝ ∞ (fun s : ℝ=>Real.sqrt (1+s^2)) :=
    (contDiff_const.add (contDiff_id.pow 2)).sqrt (fun s=>(show 0<1+s^2 by positivity).ne')
  have hs : ContDiff ℝ ∞ (ActualSplitRayTail.scale q) := contDiff_const.mul hroot
  have hn : ∀s : ℝ,ActualSplitRayTail.scale q s≠0 := fun s=>(ActualSplitRayTail.scale_pos (q:=q) s).ne'
  exact (contDiff_id.div hs hn).prodMk (contDiff_const.div hs hn)

lemma direction_im_pos (s : ℝ) : 0<(direction q s).2 :=
  one_div_pos.mpr (ActualSplitRayTail.scale_pos (q:=q) s)

variable (χ : DirichletCharacter ℂ q) (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)
  (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ)

/-- True original mixed jets restricted to a positive radial coordinate. -/
def pulledJet (h k : ℕ) (t s : ℝ) : ℂ := jet χ u lam he hc h k (t • direction q s)

lemma pulledJet_zero (s : ℝ) {t : ℝ} (ht : 0<t) :
    pulledJet χ u lam he hc 0 0 t s=ActualSplitRayTail.profile χ u lam he s t := by
  have hp : 0<(t • direction q s).2 := mul_pos ht (direction_im_pos (q:=q) s)
  rw [pulledJet,jet_zero χ u lam he hc hp]
  unfold ActualSplitRayTail.profile OriginalSplitCoordinates.ray direction
  congr 2
  apply Complex.ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,one_div]
  · ring
  · ring

lemma contDiff_pulledJet (h k : ℕ) {t : ℝ} (ht : 0<t) :
    ContDiff ℝ ∞ (pulledJet χ u lam he hc h k t) := by
  have hcurve : ContDiff ℝ ∞ (fun s : ℝ=>t • direction q s) :=
    ContDiff.const_smul t (contDiff_direction (q:=q))
  have h := (contDiffOn_jet χ u lam he hc h k).comp_contDiff hcurve
    (fun s=>show 0<(t • direction q s).2 from mul_pos ht (direction_im_pos (q:=q) s))
  exact h

/-- Exact first parameter derivative: the genuine plane gradient acts on the actual direction derivative. -/
lemma hasDerivAt_pulledJet (h k : ℕ) {t : ℝ} (ht : 0<t) (s : ℝ) :
    HasDerivAt (pulledJet χ u lam he hc h k t)
      (gradient (pulledJet χ u lam he hc (h+1) k t s) (pulledJet χ u lam he hc h (k+1) t s)
        (t • deriv (direction q) s)) s := by
  have hd : HasDerivAt (fun s : ℝ=>t • direction q s) (t • deriv (direction q) s) s :=
    ((contDiff_direction (q:=q)).differentiable (by simp) s).hasDerivAt.const_smul t
  exact (hasFDerivAt_jet χ u lam he hc h k
    (show 0<(t • direction q s).2 from mul_pos ht (direction_im_pos (q:=q) s))).comp_hasDerivAt s hd

include hc in
/-- Smoothness belongs to the actual original upper-tail profile, not an independent model. -/
lemma contDiff_profile {t : ℝ} (ht : 0<t) :
    ContDiff ℝ ∞ (fun s : ℝ=>ActualSplitRayTail.profile χ u lam he s t) := by
  have heq : pulledJet χ u lam he hc 0 0 t=(fun s : ℝ=>ActualSplitRayTail.profile χ u lam he s t) :=
    funext (fun s=>pulledJet_zero χ u lam he hc s ht)
  rw [←heq]
  exact contDiff_pulledJet χ u lam he hc 0 0 ht

end DirichletWeylBound.ActualSplitRaySmooth
