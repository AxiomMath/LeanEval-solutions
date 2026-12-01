module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TriplePhaseCoefficients

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace DirichletWeylBound.OffstationaryCoefficients
open CoupledPoissonDomination TriplePhaseCoefficients

abbrev Parameters := ℝ × ℝ × ℝ × ℝ

def slope (p : Parameters) : ℝ := p.1*p.2.2.1/root p.2.2.2-p.2.1

def coefficient (p : Parameters) : ℂ :=
  (slope p / positiveClip (1/256) ((slope p)^2) : ℝ)

lemma contDiff_slope : ContDiff ℝ ∞ slope := by
  unfold slope
  exact ((contDiff_fst.mul contDiff_snd.snd.fst).div
    (contDiff_root.comp contDiff_snd.snd.snd) (fun p => (root_pos _).ne')).sub contDiff_snd.fst

lemma contDiff_coefficient : ContDiff ℝ ∞ coefficient := by
  apply Complex.ofRealCLM.contDiff.comp
  exact contDiff_slope.div ((contDiff_positiveClip _).comp (contDiff_slope.pow 2))
    (fun p => ((by norm_num : (0 : ℝ)<(1/256)/2).trans_le
      (positiveClip_lower (by norm_num) _)).ne')

lemma contDiff_slice (b v A : ℝ) : ContDiff ℝ ∞ (fun u => coefficient (b,v,A,u)) :=
  contDiff_coefficient.comp (contDiff_const.prodMk
    (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)))

lemma coefficient_mul {p : Parameters} (hp : (1/16 : ℝ) ≤ |slope p|) :
    coefficient p * (slope p : ℂ) = 1 := by
  have hs : (1/256 : ℝ) ≤ (slope p)^2 := by nlinarith [sq_abs (slope p)]
  have hz : slope p ≠ 0 := by intro h; norm_num [h] at hp
  unfold coefficient
  rw [positiveClip_eq (by norm_num) hs, ← Complex.ofReal_mul]
  norm_cast
  field_simp

lemma norm_slice_deriv_le (F : Parameters → ℂ) (hF : ContDiff ℝ ∞ F)
    (b v A u : ℝ) (n : ℕ) :
    ‖iteratedDeriv n (fun t => F (b,v,A,t)) u‖ ≤ ‖iteratedFDeriv ℝ n F (b,v,A,u)‖ := by
  let L : ℝ →L[ℝ] Parameters := (0 : ℝ →L[ℝ] ℝ).prod
    ((0 : ℝ →L[ℝ] ℝ).prod ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)))
  let G : Parameters → ℂ := fun p => F ((b,v,A,0)+p)
  have hG : ContDiff ℝ ∞ G := hF.comp (contDiff_const.add contDiff_id)
  have he : (fun t => F (b,v,A,t))=G ∘ L := by funext t; simp [G,L]
  rw [he,iteratedDeriv,L.iteratedFDeriv_comp_right hG u (by simp)]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hg : iteratedFDeriv ℝ n G (L u)=iteratedFDeriv ℝ n F (b,v,A,u) := by
    dsimp [G]
    rw [iteratedFDeriv_comp_add_left]
    simp [L]
  rw [hg]
  exact ((iteratedFDeriv ℝ n F (b,v,A,u)).le_opNorm _).trans_eq (by simp [L,Prod.norm_def])

/-- Uniform jets precede all compactified signed frequency parameters. -/
theorem exists_derivative_bound (n : ℕ) : ∃ D : ℝ, 1 ≤ D ∧
    ∀ b v A u : ℝ, b ∈ Icc (-1 : ℝ) 1 → v ∈ Icc (-1 : ℝ) 1 →
      A ∈ Icc (1/2 : ℝ) 2 → u ∈ Icc (1/2 : ℝ) 2 →
      ∀ j ≤ n, ‖iteratedDeriv j (fun t => coefficient (b,v,A,t)) u‖ ≤ D := by
  let K : Set Parameters := Icc (-1,-1,1/2,1/2) (1,1,2,2)
  have hc : Continuous (fun p : Parameters => ∑ j ∈ Finset.range (n+1),
      ‖iteratedFDeriv ℝ j coefficient p‖) := by
    apply continuous_finsetSum
    intro j _
    exact (contDiff_coefficient.continuous_iteratedFDeriv (by simp)).norm
  obtain ⟨D,hD⟩ := (isCompact_Icc : IsCompact K).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 1 D,le_max_left _ _,?_⟩
  intro b v A u hb hv hA hu j hj
  have hp : (b,v,A,u) ∈ K := ⟨⟨hb.1,hv.1,hA.1,hu.1⟩,⟨hb.2,hv.2,hA.2,hu.2⟩⟩
  apply (norm_slice_deriv_le coefficient contDiff_coefficient b v A u j).trans
  have hsum : ‖iteratedFDeriv ℝ j coefficient (b,v,A,u)‖ ≤
      ∑ k ∈ Finset.range (n+1), ‖iteratedFDeriv ℝ k coefficient (b,v,A,u)‖ :=
    Finset.single_le_sum (fun k _ => norm_nonneg (iteratedFDeriv ℝ k coefficient (b,v,A,u))) (show j ∈ Finset.range (n+1) from Finset.mem_range.mpr (by omega))
  exact hsum.trans ((le_abs_self _).trans ((hD _ hp).trans (le_max_right _ _)))

end DirichletWeylBound.OffstationaryCoefficients
