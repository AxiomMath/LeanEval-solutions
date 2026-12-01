module

public import LeanEval.DirichletWeyl.WeylBoundDraft.KLHilbertAdjoint

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.KLHilbertCompactAPI
open Complex Set MeasureTheory PositiveWeightedL2Core KLHilbertMeasures KLHilbertIsometry

/-- Restriction of an actual compact continuous ambient positive test to the positive-axis core. -/
def ofAmbient (f : PositiveComplexL2Tests.space) : core := by
  refine ⟨fun x => f.val x, (PositiveComplexL2Tests.continuous f).comp continuous_subtype_val, ?_⟩
  have hK : IsCompact ((Subtype.val : Positive → ℝ) ⁻¹' tsupport f.val) :=
    Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage'
      (PositiveComplexL2Tests.compact f) (by
        simpa only [Subtype.range_val] using PositiveComplexL2Tests.positive f)
  exact HasCompactSupport.intro hK (fun x hx => image_eq_zero_of_notMem_tsupport hx)

lemma extend_ofAmbient (f : PositiveComplexL2Tests.space) : extend (ofAmbient f) = f.val := by
  funext x
  by_cases hx : 0 < x
  · exact extend_apply (ofAmbient f) ⟨x,hx⟩
  · rw [image_eq_zero_of_notMem_tsupport (fun h => hx (positive_extend _ h)),
      image_eq_zero_of_notMem_tsupport (fun h => hx (PositiveComplexL2Tests.positive f h))]

/-- Exact original forward KL integral. -/
def forwardIntegral (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ x : ℝ in Ioi 0, f x * BesselK.K (I * t) x / (x : ℂ)

lemma raw_eq_forwardIntegral (f : PositiveComplexL2Tests.space) (t : Positive) :
    KLCompactForward.raw (ofAmbient f) t = forwardIntegral f.val t := by
  rw [KLCompactForward.raw_eq_integral, extend_ofAmbient]
  rfl

/-- Synthesis on compact continuous ambient packets is exactly the original kernel integral. -/
theorem embedding_compact (f : PositiveComplexL2Tests.space) :
    (embedding (toLp spectral (ofAmbient f)) : Positive → ℂ) =ᵐ[spatial]
      fun x => KLCompactIsometry.synthesis f.val x := by
  rw [embedding_toLp]
  filter_upwards [KLCompactLinear.synthesis_ae (ofAmbient f)] with x hx
  rw [hx, KLCompactLinear.raw_eq_synthesis, extend_ofAmbient]

/-- The actual forward integral represents the Hilbert adjoint on genuine compact spatial seeds. -/
theorem forward_compact (f : PositiveComplexL2Tests.space) :
    (forward (toLp spatial (ofAmbient f)) : Positive → ℂ) =ᵐ[spectral]
      fun t => forwardIntegral f.val t := by
  filter_upwards [KLHilbertAdjoint.forward_ae (ofAmbient f)] with t ht
  exact ht.trans (raw_eq_forwardIntegral f t)

/-- The actual compact-seed forward integral belongs to the conventional spectral L² space. -/
theorem memLp_forwardIntegral (f : PositiveComplexL2Tests.space) :
    MemLp (fun t : Positive => forwardIntegral f.val t) 2 spectral :=
  (Lp.memLp (forward (toLp spatial (ofAmbient f)))).ae_eq (forward_compact f)

/-- Conventional Bessel inequality, with every measure and normalization displayed as an integral. -/
theorem bessel_compact (f : PositiveComplexL2Tests.space) :
    (2 / Real.pi ^ 2) * (∫ t : ℝ in Ioi 0,
      ‖forwardIntegral f.val t‖ ^ 2 * t * Real.sinh (Real.pi * t)) ≤
        ∫ x : ℝ in Ioi 0, ‖f.val x‖ ^ 2 / x := by
  have h := KLHilbertAdjoint.bessel (ofAmbient f)
  simp_rw [raw_eq_forwardIntegral] at h
  change (∫ t : Positive, ‖forwardIntegral f.val t‖ ^ 2 ∂spectral) ≤
    ∫ x : Positive, ‖f.val x‖ ^ 2 ∂spatial at h
  rw [integral_spectral (fun t : ℝ => ‖forwardIntegral f.val t‖ ^ 2),
    integral_spatial (fun x : ℝ => ‖f.val x‖ ^ 2)] at h
  have hl : (∫ t : ℝ in Ioi 0, spectralWeight t • ‖forwardIntegral f.val t‖ ^ 2) =
      (2 / Real.pi ^ 2) * ∫ t : ℝ in Ioi 0,
        ‖forwardIntegral f.val t‖ ^ 2 * t * Real.sinh (Real.pi * t) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    simp only [spectralWeight, smul_eq_mul]
    ring
  rw [hl] at h
  simpa only [spatialWeight, smul_eq_mul, one_div, div_eq_mul_inv, mul_comm, mul_one, one_mul] using h

end DirichletWeylBound.KLHilbertCompactAPI
