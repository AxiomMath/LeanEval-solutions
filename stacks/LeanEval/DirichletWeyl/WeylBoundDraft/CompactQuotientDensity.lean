module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactQuotientL2
public import LeanEval.DirichletWeyl.WeylBoundDraft.OpenSetSmoothDensity
public import LeanEval.DirichletWeyl.WeylBoundDraft.EffectiveNebentypus

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CompactQuotientDensity
open HyperbolicQuotient CompactPoincareSeries WeightedCompactPoincare CompactQuotientL2
open MeasureTheory MeasureTheory.Measure Complex Function
open scoped Topology ContDiff
attribute [local instance] Measure.Subtype.measureSpace

instance domainFinite (q : ℕ) [NeZero q] : IsFiniteMeasure (volume : Measure (gamma0Domain q)) where
  measure_univ_lt_top := by
    rw [volume_set_coe_def, comap_subtype_coe_apply (measurableSet_gamma0Domain q)]
    simpa using (gamma0Domain_finite_positive_volume q).2

/-- Approximate an arbitrary actual quotient-norm function by a seed within the open domain. -/
theorem seed_approx (q : ℕ) [NeZero q] {f : UpperHalfPlane → ℂ}
    (hf : MemLp f 2 (volume.restrict (gamma0Domain q))) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ℂ → ℂ, SeedSupport φ ∧ ContDiff ℝ ∞ φ ∧
      tsupport φ ⊆ UpperHalfPlane.coe '' gamma0Domain q ∧
      eLpNorm (f - fun z : UpperHalfPlane => φ z) 2 (volume.restrict (gamma0Domain q)) ≤
        ENNReal.ofReal ε := by
  let : LocallyCompactSpace (gamma0Domain q) := (isOpen_domain q).locallyCompactSpace
  have hmap := (measurableSet_gamma0Domain q).map_coe_volume
  have hfm : MemLp (fun z : gamma0Domain q => f z) 2 volume := by
    rw [← hmap] at hf
    exact hf.comp_of_map measurable_subtype_coe.aemeasurable
  let j : gamma0Domain q → ℂ := fun z => (z.val : ℂ)
  have hj : Topology.IsOpenEmbedding j :=
    UpperHalfPlane.isOpenEmbedding_coe.comp (isOpen_domain q).isOpenEmbedding_subtypeVal
  obtain ⟨φ, hφs, hφc, hφu, hφe⟩ := OpenSetSmoothDensity.approx_on_embedding hj
    volume (by norm_num : (2 : ENNReal) ≠ ⊤) (by norm_num : (1 : ENNReal) ≤ 2) hfm hε
  have hrange : Set.range j = UpperHalfPlane.coe '' gamma0Domain q := by
    ext w
    constructor
    · rintro ⟨z, rfl⟩; exact ⟨z.val, z.property, rfl⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨⟨z,hz⟩,rfl⟩
  rw [hrange] at hφu
  refine ⟨φ, ⟨hφs, ?_⟩, hφc, hφu, ?_⟩
  · rintro w hw
    obtain ⟨z, hz, rfl⟩ := hφu hw
    exact z.im_pos
  · rw [← hmap, (MeasurableEmbedding.subtype_coe (measurableSet_gamma0Domain q)).eLpNorm_map_measure]
    exact hφe

/-- Density of the actual weighted compact smooth Poincaré tests in the true domain L² space. -/
theorem dense_tests (q : ℕ) [NeZero q] (ρ : effectiveGamma0 q →* ℂ)
    (hρ : ∀ g, ‖ρ g‖ = 1) :
    Dense {f : DomainL2 q | ∃ φ : ℂ → ℂ, ∃ hs : SeedSupport φ,
      ∃ hc : ContDiff ℝ ∞ φ, f = testClass ρ hρ hs hc.continuous} := by
  intro f
  refine (mem_closure_iff_nhds_basis Metric.nhds_basis_closedBall).2 fun ε hε => ?_
  obtain ⟨φ, hs, hc, hD, he⟩ := seed_approx q (Lp.memLp f) hε
  refine ⟨testClass ρ hρ hs hc.continuous, ⟨φ, hs, hc, rfl⟩, ?_⟩
  rw [Metric.mem_closedBall, dist_comm, Lp.dist_def,
    ← ENNReal.le_ofReal_iff_toReal_le
      ((Lp.memLp f).sub (Lp.memLp (testClass ρ hρ hs hc.continuous))).eLpNorm_ne_top hε.le]
  have ht : (testClass ρ hρ hs hc.continuous : UpperHalfPlane → ℂ) =ᵐ[
      volume.restrict (gamma0Domain q)] (fun z : UpperHalfPlane => φ z) := by
    filter_upwards [(wseries_memLp ρ hρ hs hc.continuous).coeFn_toLp,
      ae_restrict_mem (measurableSet_gamma0Domain q)] with z hz hzD
    exact hz.trans (wseries_eq_on_domain ρ hD hzD)
  exact (eLpNorm_congr_ae (Filter.EventuallyEq.sub (Filter.EventuallyEq.refl _ _) ht)).le.trans he

/-- The multiplier here is the actual descended χ⁻² nebentypus. -/
theorem dense_nebentypus (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) :
    Dense {f : DomainL2 q | ∃ φ : ℂ → ℂ, ∃ hs : SeedSupport φ,
      ∃ hc : ContDiff ℝ ∞ φ, f = testClass (EffectiveNebentypus.character χ)
        (EffectiveNebentypus.norm_character χ) hs hc.continuous} :=
  dense_tests q _ (EffectiveNebentypus.norm_character χ)

end DirichletWeylBound.CompactQuotientDensity
