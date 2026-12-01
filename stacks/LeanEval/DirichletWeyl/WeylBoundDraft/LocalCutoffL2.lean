module

public import LeanEval.DirichletWeyl.WeylBoundDraft.LocalCutoffL2Mass
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactCoordinateAE

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.LocalCutoffL2
open MeasureTheory Complex CompactPoincareSeries CompactEuclideanGreen CompactQuotientGreen
open HyperbolicQuotient CompactQuotientL2 CuspidalZeroMode WeightedGradientL2 WeightedCompactPoincare
open LocalCutoffCalculus LocalCutoffSeed LocalCutoffL2Mass EffectiveNebentypus
open scoped ENNReal Topology

/-- Actual cutoff multiplication transports hyperbolic almost-everywhere equality to flat equality. -/
theorem cut_congr (c : Cutoff) (ℓ : ℂ →L[ℝ] ℝ) {F G : UpperHalfPlane → ℂ}
    (h : F =ᵐ[volume] G) : cut c.η ℓ (coord F) =ᵐ[volume] cut c.η ℓ (coord G) := by
  have he := (ae_restrict_iff' (UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.mpr
    c.compact_chart.isClosed.measurableSet)).mp (CompactCoordinateAE.ofComplex h c.chart)
  filter_upwards [he] with z hz
  by_cases hs : z ∈ tsupport c.η
  · have hx := hz (c.coe_chart.symm.subset hs)
    simp only [cut, coord, hx]
  · have hz0 : c.η z = 0 := by
      by_contra hh
      exact hs (subset_closure hh)
    simp only [cut, hz0, zero_mul]

variable {q : ℕ} (χ : DirichletCharacter ℂ q)

/-- The canonical cutoff L2 construction is genuinely additive. -/
theorem toL2_add (c : Cutoff) (ℓ : ℂ →L[ℝ] ℝ) (f g : DomainL2 q) :
    toL2 χ c ℓ (f+g) = toL2 χ c ℓ f + toL2 χ c ℓ g := by
  apply Lp.ext
  filter_upwards [toL2_ae χ c ℓ (f+g), toL2_ae χ c ℓ f, toL2_ae χ c ℓ g,
    Lp.coeFn_add (toL2 χ c ℓ f) (toL2 χ c ℓ g), cut_congr c ℓ (representative_add χ f g)]
    with z hsum hf hg hadd he
  rw [hsum, hadd, Pi.add_apply, hf, hg]
  change cut c.η ℓ (coord (representative χ (f+g))) z = _
  rw [he]
  simp only [function, cut, coord, Pi.add_apply, map_add, mul_add]

/-- The real component projection preserves real scalar multiplication. -/
theorem toL2_smul (c : Cutoff) (ℓ : ℂ →L[ℝ] ℝ) (r : ℝ) (f : DomainL2 q) :
    toL2 χ c ℓ (r • f) = r • toL2 χ c ℓ f := by
  have hs : representative χ (r • f) =ᵐ[volume] r • representative χ f := by
    apply (EquivariantDomainL2.ae_domain_iff (character χ)
      (representative_automorphic χ (r • f)) (fun a z => by
        simp only [Pi.smul_apply, representative_automorphic, ← Complex.coe_smul, smul_eq_mul]
        ring)).mp
    filter_upwards [representative_ae_domain χ (r • f), representative_ae_domain χ f,
      Lp.coeFn_smul r f] with z hz hf he
    simpa only [Pi.smul_apply, hz, hf] using he
  apply Lp.ext
  filter_upwards [toL2_ae χ c ℓ (r • f), toL2_ae χ c ℓ f,
    Lp.coeFn_smul r (toL2 χ c ℓ f), cut_congr c ℓ hs] with z hsum hf hsmul he
  rw [hsum, hsmul, Pi.smul_apply, hf]
  change cut c.η ℓ (coord (representative χ (r • f))) z = _
  rw [he]
  simp only [function, cut, coord, Pi.smul_apply, map_smul, smul_eq_mul]
  ring

/-- A bounded real-linear map on the ORIGINAL quotient L2 space with its literal representative. -/
def map (c : Cutoff) (ℓ : ℂ →L[ℝ] ℝ) : DomainL2 q →L[ℝ] Lp ℝ 2 (volume : Measure ℂ) :=
  LinearMap.mkContinuous
    { toFun := toL2 χ c ℓ, map_add' := toL2_add χ c ℓ, map_smul' := toL2_smul χ c ℓ }
    (Classical.choose (exists_norm_bound χ c ℓ)) (Classical.choose_spec (exists_norm_bound χ c ℓ))

theorem map_ae (c : Cutoff) (ℓ : ℂ →L[ℝ] ℝ) (f : DomainL2 q) :
    map χ c ℓ f =ᵐ[volume] function χ c ℓ f := toL2_ae χ c ℓ f

/-- On every original smooth seed the canonical representative is the actual automorphic series. -/
theorem representative_test (φ : SmoothSeed) :
    representative χ (value (character χ) (norm_character χ) φ) =ᵐ[volume] wseries (character χ) φ.val := by
  apply (EquivariantDomainL2.ae_domain_iff (character χ)
    (representative_automorphic χ _) (wseries_smul (character χ) φ.val)).mp
  exact (representative_ae_domain χ _).trans
    (wseries_memLp (character χ) (norm_character χ) φ.property.1 φ.property.2.continuous).coeFn_toLp

/-- Agreement of the bounded representative map with the genuine C1c value on original tests. -/
theorem map_test (c : Cutoff) (ℓ : ℂ →L[ℝ] ℝ) (φ : SmoothSeed) :
    map χ c ℓ (value (character χ) (norm_character χ) φ) =
      RellichKondrachov.Analysis.FunctionalSpaces.Sobolev.Euclidean.toL2 (μ := (volume : Measure ℂ))
        (core (character χ) c ℓ φ) := by
  apply Lp.ext
  exact (map_ae χ c ℓ _).trans ((cut_congr c ℓ (representative_test χ φ)).trans
    (RellichKondrachov.Analysis.FunctionalSpaces.Sobolev.Euclidean.memLp_of_mem_C1c
      (μ := (volume : Measure ℂ)) (core (character χ) c ℓ φ).property).coeFn_toLp.symm)

end DirichletWeylBound.LocalCutoffL2
