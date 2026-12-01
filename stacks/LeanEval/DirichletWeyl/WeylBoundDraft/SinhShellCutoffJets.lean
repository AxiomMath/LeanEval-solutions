module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellCutoff
public import LeanEval.DirichletWeyl.WeylBoundDraft.PartialJetNorm
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactJetBounds

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
open scoped ContDiff
namespace DirichletWeylBound.SinhShellCutoffJets
open SinhShellCutoff

/-- The reciprocal nearzero scale is a genuine independent parameter. -/
def joint (p : ℝ×ℝ) : ℂ := window p.2*(1-ShortSmallCutoff.cutoff (p.1*p.2))

lemma smooth_joint : ContDiff ℝ ∞ joint :=
  (smooth_window.comp contDiff_snd).mul
    (contDiff_const.sub (ShortSmallCutoff.smooth.comp (contDiff_fst.mul contDiff_snd)))

lemma support_joint (lam : ℝ) : Function.support (fun w=>joint (lam,w))⊆Icc (1/2:ℝ) 2 := by
  intro w hw
  exact support_window (by intro hz;apply hw;simp only [joint,hz,zero_mul])

/-- Once the nearzero transition lies below the shell, the original complement is exactly one. -/
lemma large_parameter {lam : ℝ}(hlam : 5≤lam) : (fun w=>joint (lam,w))=window := by
  funext w
  by_cases hw : window w=0
  · simp only [joint,hw,zero_mul]
  · have h := support_window hw
    have hz : ShortSmallCutoff.cutoff (lam*w)=0 := by
      by_contra hn
      have hb := ShortSmallCutoff.support_subset hn
      nlinarith only [hlam,h.1,hb.2]
    simp only [joint,hz,sub_zero,mul_one]

/-- All original shell-cutoff derivatives are uniform over every positive scale ratio. -/
theorem exists_bound (N : ℕ) : ∃C : ℝ,1≤C ∧ ∀S : ℝ,0<S → ∀n≤N,∀w : ℝ,
    ‖iteratedFDeriv ℝ n (cutoff S) w‖≤C := by
  obtain ⟨C,hC,hb⟩ := CompactJetBounds.exists_jet_bound smooth_joint
    (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0:ℝ) 5 ×ˢ Icc (1/2:ℝ) 2)) N
  obtain ⟨D,hD,hd⟩ := CompactJetBounds.exists_jet_bound smooth_window
    (isCompact_Icc : IsCompact (Icc (1/2:ℝ) 2)) N
  refine ⟨max C D,hC.trans (le_max_left _ _),?_⟩
  intro S hS n hn w
  have he : cutoff S=(fun w=>joint (S⁻¹,w)) := by
    funext t
    simp only [cutoff,joint,div_eq_mul_inv,mul_comm]
  rw [he]
  by_cases hlam : S⁻¹≤5
  · apply CompactJetBounds.jet_bound_global isClosed_Icc (support_joint (S⁻¹))
      (by positivity : 0≤max C D) N _ n hn w
    intro k hk t ht
    exact ((PartialJetNorm.norm_slice_snd_le smooth_joint k (S⁻¹) t).trans
      (hb k hk (S⁻¹,t) ⟨⟨(inv_pos.mpr hS).le,hlam⟩,ht⟩)).trans (le_max_left _ _)
  · rw [large_parameter (le_of_not_ge hlam)]
    exact (CompactJetBounds.jet_bound_global isClosed_Icc support_window (by linarith only [hD]) N hd n hn w).trans (le_max_right _ _)

end DirichletWeylBound.SinhShellCutoffJets
