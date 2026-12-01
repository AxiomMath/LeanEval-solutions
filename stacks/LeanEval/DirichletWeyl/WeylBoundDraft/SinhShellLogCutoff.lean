module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellCutoffJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.StripTailJetBounds

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set Filter
open scoped ContDiff Topology
namespace DirichletWeylBound.SinhShellLogCutoff
open SinhShellCutoff

/-- The true nearzero cutoff in its moving logarithmic scale, with the original shell window. -/
def joint (p : ℝ×ℝ) : ℂ := SinhShellCutoffJets.joint (Real.exp p.1,p.2)

lemma smooth : ContDiff ℝ ∞ joint :=
  SinhShellCutoffJets.smooth_joint.comp ((Real.contDiff_exp.comp contDiff_fst).prodMk contDiff_snd)

lemma support : Function.support joint⊆univ ×ˢ Icc (1/2:ℝ) 2 := by
  intro p hp
  exact ⟨mem_univ _,SinhShellCutoffJets.support_joint (Real.exp p.1) hp⟩

lemma small {t : ℝ}(ht : t≤Real.log (1/2)) : (fun w=>joint (t,w))=0 := by
  funext w
  by_cases hw : window w=0
  · simp only [joint,SinhShellCutoffJets.joint,hw,zero_mul,Pi.zero_apply]
  · have hs := support_window hw
    have he : Real.exp t≤1/2 := by
      simpa only [Real.exp_log (by norm_num : (0:ℝ)<1/2)] using Real.exp_le_exp.mpr ht
    have harg : |Real.exp t*w|≤1 := by
      rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (by linarith only [hs.1]))]
      have hm := mul_le_mul he hs.2 (by linarith only [hs.1]) (by norm_num : (0:ℝ)≤1/2)
      linarith only [hm]
    simp only [joint,SinhShellCutoffJets.joint,ShortSmallCutoff.one harg,sub_self,mul_zero,Pi.zero_apply]

lemma large {t : ℝ}(ht : Real.log 5≤t) : (fun w=>joint (t,w))=window := by
  change (fun w=>SinhShellCutoffJets.joint (Real.exp t,w))=window
  apply SinhShellCutoffJets.large_parameter
  simpa only [Real.exp_log (by norm_num : (0:ℝ)<5)] using Real.exp_le_exp.mpr ht

/-- All joint log-scale and shell derivatives are bounded globally, including arbitrary positive scale ratios. -/
theorem exists_bound (N : ℕ) : ∃C : ℝ,1≤C ∧ ∀n≤N,∀p : ℝ×ℝ,
    ‖iteratedFDeriv ℝ n joint p‖≤C :=
  StripTailJetBounds.exists_bound smooth smooth_window support support_window
    (fun _ ht=>small ht) (fun _ ht=>large ht) N

end DirichletWeylBound.SinhShellLogCutoff
