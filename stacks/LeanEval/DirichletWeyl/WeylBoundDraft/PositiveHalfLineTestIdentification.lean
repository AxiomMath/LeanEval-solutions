module

public import LeanEval.DirichletWeyl.WeylBoundDraft.StrictPositiveSmoothL2

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PositiveHalfLineTestIdentification
open Complex Set MeasureTheory
open scoped ComplexConjugate ContDiff

lemma integrable_test {f : ℝ→ℂ} (hf : ContinuousOn f (Ioi (0:ℝ)))
    (g : StrictPositiveSmoothL2.space) : Integrable (fun t=>conj (g.val.val t)*f t) := by
  have hc : ContinuousOn (fun t=>conj (g.val.val t)*f t) (tsupport g.val.val) :=
    ((CompactSmoothL2Tests.smooth g.val).continuous.star.continuousOn).mul (hf.mono g.property)
  apply (integrableOn_iff_integrable_of_support_subset (s:=tsupport g.val.val) ?_).mp
    (hc.integrableOn_compact (CompactSmoothL2Tests.compact g.val))
  intro t ht
  by_contra hn
  exact ht (by simp only [image_eq_zero_of_notMem_tsupport hn,map_zero,zero_mul])

/-- Compact tests in the true positive half-line identify the actual L2 representative locally. -/
lemma ae_eq (F : PositiveHalfLineL2.space) {f : ℝ→ℂ}
    (hf : ContinuousOn f (Ioi (0:ℝ)))
    (hp : ∀g : StrictPositiveSmoothL2.space,
      inner ℂ (StrictPositiveSmoothL2.data g).val F.val=∫t : ℝ,conj (g.val.val t)*f t) :
    ∀ᵐ t ∂volume,0<t→F.val t=f t := by
  have hF := (Lp.memLp F.val).locallyIntegrable (by norm_num : (1:ENNReal)≤2)
  have hz : ∀ᵐ t ∂volume,t∈Ioi (0:ℝ)→F.val t-f t=0 := by
    apply IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero isOpen_Ioi
      ((hF.locallyIntegrableOn _).sub (hf.locallyIntegrableOn measurableSet_Ioi))
    intro φ hφ hc hs
    let g : StrictPositiveSmoothL2.space := ⟨CompactSmoothL2Tests.ofReal φ hφ hc,by
      change closure {x | (φ x:ℂ)≠0}⊆Ioi (0:ℝ)
      simpa only [tsupport,Function.support,Complex.ofReal_ne_zero] using hs⟩
    have he := hp g
    change inner ℂ (CompactSmoothL2Tests.toLp (CompactSmoothL2Tests.ofReal φ hφ hc)) F.val=_ at he
    rw [CompactSmoothL2Tests.inner_ofReal] at he
    have he' : (∫t : ℝ,φ t • F.val t)=∫t : ℝ,φ t • f t := by
      simpa only [g,CompactSmoothL2Tests.ofReal,Complex.conj_ofReal,Complex.real_smul] using he
    have hi : Integrable (fun t : ℝ=>φ t • f t) := by
      simpa only [g,CompactSmoothL2Tests.ofReal,Complex.conj_ofReal,Complex.real_smul] using integrable_test hf g
    simp_rw [Pi.sub_apply,smul_sub]
    rw [integral_sub (hF.integrable_smul_left_of_hasCompactSupport hφ.continuous hc) hi,he',sub_self]
  filter_upwards [hz] with t ht hpos
  exact sub_eq_zero.mp (ht hpos)

end DirichletWeylBound.PositiveHalfLineTestIdentification
