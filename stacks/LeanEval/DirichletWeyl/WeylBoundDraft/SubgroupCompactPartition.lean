module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SubgroupCompactGreen
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspidalCoreCutoff
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SubgroupCompactPoincare
open HyperbolicQuotient CompactPoincareSeries CompactQuotientGreen Set Filter Complex
open scoped ContDiff Topology

/-- A smooth reciprocal on the nonnegative real axis, equal to the usual reciprocal at s>=1. -/
def regularDenom (s : ℂ) : ℂ := s + 1 - (Real.smoothTransition s.re : ℂ)

lemma regularDenom_smooth : ContDiff ℝ ∞ regularDenom := by
  exact (contDiff_id.add contDiff_const).sub
    (Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp Complex.reCLM.contDiff))

lemma regularDenom_ne_zero {s : ℂ} (hs : 0 ≤ s.re) : regularDenom s ≠ 0 := by
  have hp : 0 < (regularDenom s).re := by
    change 0 < s.re+1-Real.smoothTransition s.re
    by_cases h : 1 ≤ s.re
    · rw [Real.smoothTransition.one_of_one_le h]
      linarith
    · have ht := Real.smoothTransition.lt_one_of_lt_one (lt_of_not_ge h)
      linarith
  exact fun h => by rw [h,Complex.zero_re] at hp; exact (lt_irrefl _ hp)

lemma regularDenom_eq {s : ℂ} (hs : 1 ≤ s.re) : regularDenom s = s := by
  rw [regularDenom,Real.smoothTransition.one_of_one_le hs,Complex.ofReal_one,add_sub_cancel_right]

lemma realSeed_support {η : ℂ → ℝ} (hη : HasCompactSupport η) (hs : tsupport η ⊆ upper) :
    SeedSupport (fun w => (η w : ℂ)) := by
  refine ⟨hη.comp_left (g := Complex.ofReal) rfl,?_⟩
  exact (tsupport_comp_subset (g := Complex.ofReal) rfl η).trans hs

lemma series_real_nonneg (H : Subgroup EffectiveModular) {η : ℂ → ℝ}
    (hs : SeedSupport (fun w => (η w : ℂ))) (hn : ∀ w, 0 ≤ η w) (z : UpperHalfPlane) :
    0 ≤ (series H (fun w => (η w : ℂ)) z).re := by
  have he := Complex.reCLM.map_tsum (summable_term H hs z)
  change (series H (fun w => (η w : ℂ)) z).re = ∑' g : H, η (g • z : UpperHalfPlane) at he
  rw [he]
  exact tsum_nonneg (fun g => hn _)

lemma series_real_one_le (H : Subgroup EffectiveModular) {η : ℂ → ℝ}
    (hs : SeedSupport (fun w => (η w : ℂ))) (hn : ∀ w, 0 ≤ η w) (z : UpperHalfPlane)
    (g : H) (hg : η (g • z : UpperHalfPlane) = 1) :
    1 ≤ (series H (fun w => (η w : ℂ)) z).re := by
  have he := Complex.reCLM.map_tsum (summable_term H hs z)
  change (series H (fun w => (η w : ℂ)) z).re = ∑' g : H, η (g • z : UpperHalfPlane) at he
  rw [he,←hg]
  have hr : Summable (fun g : H => η (g • z : UpperHalfPlane)) :=
    Complex.reCLM.summable (summable_term H hs z)
  exact hr.le_tsum g (fun _ _ => hn _)

/-- Every genuinely smooth invariant function supported on a compact part of the quotient
is represented by a smooth compact upstairs seed. The denominator is globally regularized,
not divided by an unproved nonvanishing orbit sum. -/
theorem exists_seed (H : Subgroup EffectiveModular) (F : UpperHalfPlane → ℂ)
    (hF : ContDiffOn ℝ ∞ (coord F) upper)
    (hA : ∀ g : H, ∀ z, F (g • z) = F z)
    (K : Set UpperHalfPlane) (hK : IsCompact K)
    (hcov : ∀ z, F z ≠ 0 → ∃ g : H, g • z ∈ K) :
    ∃ φ : ℂ → ℂ, SeedSupport φ ∧ ContDiff ℝ ∞ φ ∧ series H φ = F := by
  obtain ⟨η,hη,hηc,hηs,hηn,hηone⟩ := CuspidalCoreCutoff.exists_cutoff K hK
  have hs := realSeed_support hηc hηs
  have hηC : ContDiff ℝ ∞ (fun w => (η w : ℂ)) := Complex.ofRealCLM.contDiff.comp hη
  let S := series H (fun w => (η w : ℂ))
  let φ : ℂ → ℂ := fun w => (η w : ℂ) * (coord F w / regularDenom (chart H (fun w => (η w : ℂ)) w))
  have ht : tsupport φ ⊆ tsupport η := by
    apply closure_minimal _ (isClosed_tsupport η)
    intro w hw
    apply subset_tsupport η
    intro he
    exact hw (by dsimp [φ];rw [he,Complex.ofReal_zero,zero_mul])
  have hφ : ContDiff ℝ ∞ φ := by
    apply contDiff_iff_contDiffAt.mpr
    intro w
    by_cases hw : w ∈ upper
    · have hd : regularDenom (chart H (fun w => (η w : ℂ)) w) ≠ 0 :=
        regularDenom_ne_zero (series_real_nonneg H hs (fun w => (hηn w).1) _)
      have hFu : ContDiffAt ℝ ∞ (coord F) w :=
        hF.contDiffAt (CompactEuclideanGreen.upper_open.mem_nhds hw)
      have hDu : ContDiffAt ℝ ∞ (fun v => regularDenom (chart H (fun w => (η w : ℂ)) v)) w :=
        regularDenom_smooth.contDiffAt.comp w ((contDiffOn_chart H hs hηC).contDiffAt
          (CompactEuclideanGreen.upper_open.mem_nhds hw))
      simpa only [φ,div_eq_mul_inv] using! hηC.contDiffAt.mul (hFu.mul (hDu.fun_inv hd))
    · have he := notMem_tsupport_iff_eventuallyEq.mp (fun h => hw (hηs h))
      apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
      filter_upwards [he] with v hv
      dsimp [φ]
      simp only [hv,Pi.zero_apply,Complex.ofReal_zero,zero_mul]
  refine ⟨φ,⟨hηc.of_isClosed_subset (isClosed_tsupport φ) ht,ht.trans hηs⟩,hφ,?_⟩
  funext z
  have he (g : H) : term H φ g z = (η (g • z : UpperHalfPlane) : ℂ) * (F z / regularDenom (S z)) := by
    dsimp only [term,φ,chart]
    rw [coord_coe,hA,UpperHalfPlane.ofComplex_apply,series_smul]
  change (∑' g : H,term H φ g z) = F z
  simp_rw [he]
  rw [tsum_mul_right]
  change S z * (F z / regularDenom (S z)) = F z
  by_cases hz : F z = 0
  · simp [hz]
  · obtain ⟨g,hg⟩ := hcov z hz
    have hS : 1 ≤ (S z).re := series_real_one_le H hs (fun w => (hηn w).1) z g (hηone _ hg)
    have hD : regularDenom (S z) ≠ 0 := regularDenom_ne_zero (zero_le_one.trans hS)
    rw [regularDenom_eq hS] at hD ⊢
    field_simp

end DirichletWeylBound.SubgroupCompactPoincare
