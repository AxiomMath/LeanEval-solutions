module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortPacketJoint
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real
open scoped ContDiff
namespace DirichletWeylBound.ThreeVariableJetBound
open ShortPacketJoint

lemma norm_jet_add {f g : Domain → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (n : ℕ) (p : Domain) :
    ‖iteratedFDeriv ℝ n (fun x => f x+g x) p‖≤
      ‖iteratedFDeriv ℝ n f p‖+‖iteratedFDeriv ℝ n g p‖ := by
  change ‖iteratedFDeriv ℝ n (f+g) p‖≤_
  rw [iteratedFDeriv_add_apply (hf.contDiffAt.of_le (by simp)) (hg.contDiffAt.of_le (by simp))]
  exact norm_add_le _ _

lemma norm_jet_const_mul {f : Domain → ℂ} (hf : ContDiff ℝ ∞ f)
    (c : ℂ) (n : ℕ) (p : Domain) :
    ‖iteratedFDeriv ℝ n (fun x => c*f x) p‖=‖c‖*‖iteratedFDeriv ℝ n f p‖ := by
  change ‖iteratedFDeriv ℝ n (fun x => c • f x) p‖=_
  rw [iteratedFDeriv_const_smul_apply' (hf.contDiffAt.of_le (by simp)),norm_smul]

lemma norm_jet_smulRight {f : Domain → ℂ} (hf : ContDiff ℝ ∞ f)
    (c : Domain →L[ℝ] ℝ) (hc : ‖c‖≤1) (n : ℕ) (p : Domain) :
    ‖iteratedFDeriv ℝ n (fun x => c.smulRight (f x)) p‖≤‖iteratedFDeriv ℝ n f p‖ := by
  let L := ContinuousLinearMap.smulRightL ℝ Domain ℂ c
  have h := L.norm_iteratedFDeriv_comp_left (x := p) hf.contDiffAt (by simp : (n:ℕ∞ω)≤∞)
  have hn : ‖L‖≤1 := by rw [ContinuousLinearMap.norm_smulRightL]; exact hc
  exact h.trans (mul_le_of_le_one_left (norm_nonneg _) hn)

/-- The three-coordinate derivative map preserves the sum of full jet bounds. -/
lemma norm_jet_derivativeMap {f g h : Domain → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (n : ℕ) (p : Domain) :
    ‖iteratedFDeriv ℝ n (fun x => derivativeMap (f x) (g x) (h x)) p‖≤
      ‖iteratedFDeriv ℝ n f p‖+‖iteratedFDeriv ℝ n g p‖+‖iteratedFDeriv ℝ n h p‖ := by
  have h₁ := (contDiff_const (c := coord1)).smulRight hf
  have h₂ := (contDiff_const (c := coord2)).smulRight hg
  have h₃ := (contDiff_const (c := coord3)).smulRight hh
  change ‖iteratedFDeriv ℝ n
    (fun x => (coord1.smulRight (f x)+coord2.smulRight (g x))+
      coord3.smulRight (h x)) p‖≤_
  rw [fun_iteratedFDeriv_add_apply ((h₁.add h₂).contDiffAt.of_le (by simp)) (h₃.contDiffAt.of_le (by simp)),
    fun_iteratedFDeriv_add_apply (h₁.contDiffAt.of_le (by simp)) (h₂.contDiffAt.of_le (by simp))]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (norm_jet_smulRight hf coord1 norm_coords.1 n p)
      (norm_jet_smulRight hg coord2 norm_coords.2.1 n p)))
    (norm_jet_smulRight hh coord3 norm_coords.2.2 n p))

end DirichletWeylBound.ThreeVariableJetBound
