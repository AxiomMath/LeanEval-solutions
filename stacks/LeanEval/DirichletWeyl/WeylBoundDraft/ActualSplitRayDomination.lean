module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualSplitRaySmooth
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactRayUniformDecay

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualSplitRayDomination
open Complex UpperHalfPlane MeasureTheory Set
open EffectiveNebentypus AutomorphicLaplacian ActualSplitRaySmooth OriginalGaussTwistMixedJets
open EisensteinSpatialKernel
open scoped ContDiff Topology
variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q) (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)
  (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ)

lemma norm_pulledJet_exp_decay (h k : ℕ) {K : Set ℝ} (hK : IsCompact K) :
    ∃c B : ℝ,0<c ∧ 0<B ∧ ∀s∈K,∀t : ℝ,1≤t →
      ‖pulledJet χ u lam he hc h k t s‖≤B*Real.exp (-c*t) := by
  obtain ⟨C,hC,hb⟩ := norm_jet_exp_decay χ u lam he hc h k
  exact CompactRayUniformDecay.bound (contDiffOn_jet χ u lam he hc h k).continuousOn
    (contDiff_direction (q:=q)).continuous (direction_im_pos (q:=q)) hK
    (by positivity : 0<Real.pi/4) hC hb

/-- Integrand of the original upper-tail ray period, including multiplicative Haar weight. -/
def tailJet (h k : ℕ) (t s : ℝ) : ℂ := (t:ℂ)⁻¹*pulledJet χ u lam he hc h k t s

/-- True angular derivative of that integrand; the radial t cancels the Haar t⁻¹ exactly. -/
def tailDerivative (h k : ℕ) (t s : ℝ) : ℂ :=
  gradient (pulledJet χ u lam he hc (h+1) k t s) (pulledJet χ u lam he hc h (k+1) t s)
    (deriv (direction q) s)

lemma hasDerivAt_tailJet (h k : ℕ) {t : ℝ} (ht : 0<t) (s : ℝ) :
    HasDerivAt (tailJet χ u lam he hc h k t) (tailDerivative χ u lam he hc h k t s) s := by
  have H := (hasDerivAt_pulledJet χ u lam he hc h k ht s).const_mul (t:ℂ)⁻¹
  have ht' : (t:ℂ)≠0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have heq : (t:ℂ)⁻¹ *
      gradient (pulledJet χ u lam he hc (h+1) k t s) (pulledJet χ u lam he hc h (k+1) t s)
        (t • deriv (direction q) s) = tailDerivative χ u lam he hc h k t s := by
    rw [map_smul,Complex.real_smul,←mul_assoc,inv_mul_cancel₀ ht',one_mul]
    rfl
  rw [heq] at H
  exact H

lemma continuousOn_pulledJet (h k : ℕ) (s : ℝ) :
    ContinuousOn (fun t=>pulledJet χ u lam he hc h k t s) (Ioi 0) := by
  apply (contDiffOn_jet χ u lam he hc h k).continuousOn.comp
    (continuous_id.smul continuous_const).continuousOn
  intro t ht
  exact mul_pos ht (direction_im_pos (q:=q) s)

lemma continuousOn_tailJet (h k : ℕ) (s : ℝ) :
    ContinuousOn (fun t=>tailJet χ u lam he hc h k t s) (Ioi 0) := by
  apply ContinuousOn.mul _ (continuousOn_pulledJet χ u lam he hc h k s)
  exact Complex.continuous_ofReal.continuousOn.inv₀ (fun t ht=>Complex.ofReal_ne_zero.mpr (ne_of_gt ht))

lemma continuousOn_tailDerivative (h k : ℕ) (s : ℝ) :
    ContinuousOn (fun t=>tailDerivative χ u lam he hc h k t s) (Ioi 0) := by
  change ContinuousOn (fun t=>(deriv (direction q) s).1*
    pulledJet χ u lam he hc (h+1) k t s+(deriv (direction q) s).2*
    pulledJet χ u lam he hc h (k+1) t s) (Ioi 0)
  exact (continuousOn_const.mul (continuousOn_pulledJet χ u lam he hc (h+1) k s)).add
    (continuousOn_const.mul (continuousOn_pulledJet χ u lam he hc h (k+1) s))

lemma norm_tailDerivative_exp_decay (h k : ℕ) {K : Set ℝ} (hK : IsCompact K) :
    ∃c B : ℝ,0<c ∧ 0<B ∧ ∀s∈K,∀t : ℝ,1≤t →
      ‖tailDerivative χ u lam he hc h k t s‖≤B*Real.exp (-c*t) := by
  obtain ⟨a,A,ha,hA,hbA⟩ := norm_pulledJet_exp_decay χ u lam he hc (h+1) k hK
  obtain ⟨b,B,hb,hB,hbB⟩ := norm_pulledJet_exp_decay χ u lam he hc h (k+1) hK
  obtain ⟨D,hD⟩ := hK.exists_bound_of_continuousOn
    ((contDiff_direction (q:=q)).continuous_deriv (by simp)).continuousOn
  let M := max D 0+1
  have hM : 0<M := by dsimp [M];positivity
  refine ⟨min a b,M*(A+B),lt_min ha hb,by positivity,?_⟩
  intro s hs t ht
  have hv : ‖deriv (direction q) s‖≤M := (hD s hs).trans (by dsimp [M];linarith [le_max_left D 0])
  have hfst : ‖(deriv (direction q) s).1‖≤M := (norm_fst_le _).trans hv
  have hsnd : ‖(deriv (direction q) s).2‖≤M := (norm_snd_le _).trans hv
  have hAe := hbA s hs t ht
  have hBe := hbB s hs t ht
  have hea : Real.exp (-a*t)≤Real.exp (-(min a b)*t) := by
    apply Real.exp_le_exp.mpr
    nlinarith [min_le_left a b]
  have heb : Real.exp (-b*t)≤Real.exp (-(min a b)*t) := by
    apply Real.exp_le_exp.mpr
    nlinarith [min_le_right a b]
  calc
    _≤‖((deriv (direction q) s).1:ℂ)*pulledJet χ u lam he hc (h+1) k t s‖+
      ‖((deriv (direction q) s).2:ℂ)*pulledJet χ u lam he hc h (k+1) t s‖ := norm_add_le _ _
    _≤M*(A*Real.exp (-(min a b)*t))+M*(B*Real.exp (-(min a b)*t)) := by
      simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs] at *
      exact add_le_add (mul_le_mul hfst (hAe.trans (mul_le_mul_of_nonneg_left hea hA.le)) (norm_nonneg _) hM.le)
        (mul_le_mul hsnd (hBe.trans (mul_le_mul_of_nonneg_left heb hB.le)) (norm_nonneg _) hM.le)
    _=M*(A+B)*Real.exp (-(min a b)*t) := by ring

end DirichletWeylBound.ActualSplitRayDomination
