module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspCriticalColumnPair
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactSmoothL2Tests

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspColumnCompactIntegral
open Classical Complex UpperHalfPlane Set MeasureTheory Filter Topology
open AllCuspLogPackets AllCuspNormalizedContinuation EisensteinCriticalDomain CompactSmoothL2Tests
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- Literal compact angular integration of the actual normalized column. -/
def value (j : SingularCusp χ) (a : space) (z : ℍ) : ℂ :=
  ∫ t : ℝ,a.val t*column χ j z (criticalPoint t)

lemma continuous_amplitude (j : SingularCusp χ) (a : space) (ha : 0∉tsupport a.val) :
    Continuous (fun p : ℍ×ℝ=>a.val p.2*column χ j p.1 (criticalPoint p.2)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases ht : p.2=0
  · have ha0 : a.val=ᶠ[𝓝 p.2] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp (ht ▸ ha)
    have he : (fun p : ℍ×ℝ=>a.val p.2*column χ j p.1 (criticalPoint p.2))=ᶠ[𝓝 p] 0 := by
      filter_upwards [continuous_snd.continuousAt.eventually ha0] with u hu
      simp only [hu,Pi.zero_apply,zero_mul]
    exact continuousAt_const.congr he.symm
  · exact ((smooth a).continuous.comp continuous_snd).continuousAt.mul
      (AllCuspCriticalColumnPair.continuousAt_column χ j p.1 ht)

lemma integrable_frequency (j : SingularCusp χ) (a : space) (ha : 0∉tsupport a.val) (z : ℍ) :
    Integrable (fun t : ℝ=>a.val t*column χ j z (criticalPoint t)) :=
  ((continuous_amplitude χ j a ha).comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
    (compact a).mul_right

lemma continuous_value (j : SingularCusp χ) (a : space) (ha : 0∉tsupport a.val) :
    Continuous (value χ j a) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨K,hK,hz⟩ := exists_compact_mem_nhds z
  obtain ⟨C,hC,hbound⟩ := AllCuspCriticalColumnPair.compact_bound χ j hK (compact a)
    (fun t ht he=>ha (he ▸ ht))
  unfold value
  apply continuousAt_of_dominated (bound:=fun t : ℝ=>‖a.val t‖*C)
  · exact Filter.Eventually.of_forall (fun w=>(integrable_frequency χ j a ha w).aestronglyMeasurable)
  · filter_upwards [hz] with w hw
    filter_upwards [] with t
    rw [norm_mul]
    by_cases ht : t∈tsupport a.val
    · exact mul_le_mul_of_nonneg_left (hbound w hw t ht) (norm_nonneg _)
    · simp only [image_eq_zero_of_notMem_tsupport ht,norm_zero,zero_mul,le_refl]
  · exact ((smooth a).continuous.integrable_of_hasCompactSupport (compact a)).norm.mul_const C
  · exact Filter.Eventually.of_forall (fun t=>
      ((continuous_amplitude χ j a ha).comp (continuous_id.prodMk continuous_const)).continuousAt)

lemma automorphic (j : SingularCusp χ) (a : space)
    (g : HyperbolicQuotient.effectiveGamma0 q) (z : ℍ) :
    value χ j a (g • z)=EffectiveNebentypus.character χ g*value χ j a z := by
  unfold value
  simp_rw [column_effective]
  rw [←integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun t=>by ring)

end DirichletWeylBound.AllCuspColumnCompactIntegral
