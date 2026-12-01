module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierScaledReciprocal
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierTransversePhaseJets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CarrierJointReciprocal
open Complex Real Set
open scoped ContDiff
open AdmissibleShortTransverseGeometry

/-- The exact high-shell reciprocal, with z-dependent cubic ratio and fixed X*r² normalization. -/
def coefficient (r a c : ℝ)(p : Space×ℝ) : ℂ :=
  CarrierScaledReciprocal.coefficient r (a*CubicPhaseMellin.ratio (ProductMellin.expPoint p.1)) c p.2

lemma smooth_family : ContDiff ℝ ∞ (fun p : (Space×ℝ)×(ℝ×ℝ×ℝ)=>coefficient p.2.1 p.2.2.1 p.2.2.2 p.1) := by
  have hr : ContDiff ℝ ∞ (fun z : Space=>CubicPhaseMellin.ratio (ProductMellin.expPoint z)) := by
    simp_rw [CubicPhaseMellin.ratio_expPoint]
    apply Real.contDiff_exp.comp
    unfold CubicPhaseMellin.linearRatio
    exact ((((ProductMellin.contDiff_coordinate 0).add (ProductMellin.contDiff_coordinate 1)).add
      (ProductMellin.contDiff_coordinate 2)).sub (ProductMellin.contDiff_coordinate 3)).neg
  exact CarrierScaledReciprocal.smooth_family.comp
    (contDiff_fst.snd.prodMk (contDiff_snd.fst.prodMk
      ((contDiff_snd.snd.fst.mul (hr.comp contDiff_fst.fst)).prodMk contDiff_snd.snd.snd)))

lemma smooth (r a c : ℝ) : ContDiff ℝ ∞ (coefficient r a c) :=
  smooth_family.comp (contDiff_id.prodMk (contDiff_const : ContDiff ℝ ∞ (fun _ : Space×ℝ=>(r,a,c))))

/-- All genuine joint reciprocal jets are uniformly bounded, including the radius-zero limit. -/
theorem exists_bound {K : Set Space}(hK : IsCompact K)(N : ℕ)(B : ℝ) :
    ∃D : ℝ,1≤D ∧ ∀r a c : ℝ,|r|≤1 → |a|≤B → |c|≤B → ∀j≤N,∀z∈K,∀u : ℝ,|u|≤2 →
    ‖iteratedFDeriv ℝ j (coefficient r a c) (z,u)‖≤D := by
  obtain ⟨D,hD,hb⟩ := CompactJetBounds.exists_jet_bound smooth_family
    ((hK.prod (isCompact_Icc : IsCompact (Icc (-2:ℝ) 2))).prod
      ((isCompact_Icc : IsCompact (Icc (-1:ℝ) 1)).prod
        ((isCompact_Icc : IsCompact (Icc (-B) B)).prod (isCompact_Icc : IsCompact (Icc (-B) B))))) N
  refine ⟨D,hD,?_⟩
  intro r a c hr ha hc j hj z hz u hu
  exact (PartialJetNorm.norm_slice_le smooth_family j (z,u) (r,a,c)).trans
    (hb j hj ((z,u),(r,a,c)) ⟨⟨hz,abs_le.mp hu⟩,abs_le.mp hr,abs_le.mp ha,abs_le.mp hc⟩)

lemma identity {r a c : ℝ}{p : Space×ℝ}
    (h : 1/2≤|a*CubicPhaseMellin.ratio (ProductMellin.expPoint p.1)*CarrierScaledReciprocal.kernel r p.2+c|) :
    coefficient r a c p*(a*CubicPhaseMellin.ratio (ProductMellin.expPoint p.1)*CarrierScaledReciprocal.kernel r p.2+c:ℝ)=1 :=
  CarrierScaledReciprocal.coefficient_identity h

end DirichletWeylBound.CarrierJointReciprocal
