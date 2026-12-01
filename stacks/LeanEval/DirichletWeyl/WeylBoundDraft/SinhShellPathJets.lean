module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellPath
public import LeanEval.DirichletWeyl.WeylBoundDraft.PartialJetNorm

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
open scoped ContDiff
namespace DirichletWeylBound.SinhShellPathJets
open SinhShellPath AdmissibleShortSinhShellGaussian AdmissibleShortSinhShellIdentity

def base (p : ℝ×ℝ) : ℝ×ℝ := (logScale p,p.2)

lemma contDiff_base : ContDiff ℝ ∞ base := contDiff_logScale.prodMk contDiff_snd

def lift (V : ℝ) : (ℝ×ℝ)→L[ℝ](ℝ×Param) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (velocity V))

lemma norm_lift {V : ℝ}(hV : 0≤V) : ‖lift V‖≤1+V := by
  apply (lift V).opNorm_le_bound (by linarith only [hV])
  intro x
  change ‖(x.1,x.2 • velocity V)‖≤(1+V)*‖x‖
  rw [Prod.norm_def,norm_smul]
  apply max_le
  · exact (norm_fst_le x).trans (le_mul_of_one_le_left (norm_nonneg x) (by linarith))
  · exact (mul_le_mul (norm_snd_le x) (norm_velocity hV) (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _)

def path (L r V : ℝ)(a : Fin 3→ℝ)(w : ℝ) : ℝ×Param :=
  (Real.log L+logScale (r,w),point r w a (V*w))

lemma factorization (L r V : ℝ)(a : Fin 3→ℝ)(w : ℝ) :
    path L r V a w=lift V (base (r,w))+(Real.log L,point r 0 a 0) := by
  change (Real.log L+logScale (r,w),point r w a (V*w))=
    (logScale (r,w),w • velocity V)+(Real.log L,point r 0 a 0)
  rw [point_affine]
  ext <;> simp [add_comm]

lemma smooth (L r V : ℝ)(a : Fin 3→ℝ) : ContDiff ℝ ∞ (path L r V a) := by
  have he : path L r V a=(fun w=>lift V (base (r,w))+(Real.log L,point r 0 a 0)) := funext (factorization L r V a)
  rw [he]
  exact ((lift V).contDiff.comp (contDiff_base.comp (contDiff_const.prodMk contDiff_id))).add contDiff_const

/-- Positive-order true path jets are uniform in every stationary/logarithmic translation and at radius zero. -/
theorem exists_bound (N : ℕ) : ∃D : ℝ,1≤D ∧ ∀L r V : ℝ,∀a : Fin 3→ℝ,
    0≤V → r∈Icc (0:ℝ) (1/2) → ∀n,1≤n → n≤N → ∀w∈Icc (1/2:ℝ) 2,
      ‖iteratedFDeriv ℝ n (path L r V a) w‖≤(D*(1+V))^n := by
  obtain ⟨D,hD,hb⟩ := CompactJetBounds.exists_jet_bound contDiff_base
    (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0:ℝ) (1/2) ×ˢ Icc (1/2:ℝ) 2)) N
  refine ⟨D,hD,?_⟩
  intro L r V a hV hr n hn hnN w hw
  have hc : ContDiff ℝ ∞ (fun w=>base (r,w)) := contDiff_base.comp (contDiff_const.prodMk contDiff_id)
  have hl : ContDiff ℝ ∞ (fun w=>lift V (base (r,w))) := (lift V).contDiff.comp hc
  have he : path L r V a=(fun w=>lift V (base (r,w))+(Real.log L,point r 0 a 0)) := funext (factorization L r V a)
  have hconst : ContDiff ℝ ∞ (fun _ : ℝ => (Real.log L,point r 0 a 0)) := contDiff_const
  rw [he,fun_iteratedFDeriv_add_apply (hl.contDiffAt.of_le (by simp))
    (hconst.contDiffAt.of_le (by simp)),iteratedFDeriv_const_of_ne (by omega)]
  simp only [Pi.zero_apply,add_zero]
  have hp := (PartialJetNorm.norm_slice_snd_le contDiff_base n r w).trans (hb n hnN (r,w) ⟨hr,hw⟩)
  have hb1 : 1≤D*(1+V) := by nlinarith only [hD,hV]
  calc
    _ ≤ ‖lift V‖*‖iteratedFDeriv ℝ n (fun w=>base (r,w)) w‖ :=
      (lift V).norm_iteratedFDeriv_comp_left hc.contDiffAt (by simp)
    _ ≤ (1+V)*D := mul_le_mul (norm_lift hV) hp (norm_nonneg _) (by linarith)
    _ = (D*(1+V))^1 := by ring
    _ ≤ _ := pow_le_pow_right₀ hb1 hn

end DirichletWeylBound.SinhShellPathJets
