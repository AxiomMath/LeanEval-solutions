module

public import LeanEval.DirichletWeyl.WeylBoundDraft.KLHilbertIsometry
public import LeanEval.DirichletWeyl.WeylBoundDraft.KLCompactForward
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.KLHilbertAdjoint
open Complex Set MeasureTheory PositiveWeightedL2Core KLHilbertMeasures KLHilbertIsometry
open scoped Manifold ContDiff

/-- The adjoint is the actual forward integral on every continuous compact positive spatial seed.
The proof first uses absolute Fubini and local distribution uniqueness, so it does not assume
square-integrability of the forward integral. -/
theorem forward_ae (f : core) :
    (forward (toLp spatial f) : Positive → ℂ) =ᵐ[spectral] KLCompactForward.raw f := by
  have he : Topology.IsOpenEmbedding (Subtype.val : Positive → ℝ) :=
    isOpen_Ioi.isOpenEmbedding_subtypeVal
  let : ChartedSpace ℝ Positive := he.singletonChartedSpace
  let : IsManifold 𝓘(ℝ, ℝ) ∞ Positive := he.isManifold_singleton
  apply ae_eq_of_integral_contMDiff_smul_eq 𝓘(ℝ, ℝ)
    ((Lp.memLp (forward (toLp spatial f))).locallyIntegrable (by norm_num))
    (KLCompactForward.locallyIntegrable_raw f)
  intro g hg hc
  let G : core := ⟨fun t => (g t : ℂ), continuous_ofReal.comp hg.continuous,
    hc.comp_left (g := Complex.ofReal) rfl⟩
  have h := embedding.toContinuousLinearMap.adjoint_inner_right (toLp spectral G) (toLp spatial f)
  change inner ℂ (toLp spectral G) (forward (toLp spatial f)) =
    inner ℂ (embedding (toLp spectral G)) (toLp spatial f) at h
  rw [embedding_toLp, KLCompactForward.pairing, L2.inner_def] at h
  calc
    (∫ t : Positive, g t • forward (toLp spatial f) t ∂spectral) =
        ∫ t : Positive, inner ℂ (toLp spectral G t) (forward (toLp spatial f) t) ∂spectral := by
      apply integral_congr_ae
      filter_upwards [toLp_ae spectral G] with t ht
      rw [ht, RCLike.inner_apply]
      simp only [G, conj_ofReal, Complex.real_smul]
      ring
    _ = ∫ t : Positive, starRingEnd ℂ (G.val t) * KLCompactForward.raw f t ∂spectral := h
    _ = _ := by simp only [G, conj_ofReal, Complex.real_smul]

/-- Square-integrability of the genuine forward integral is now a conclusion. -/
theorem memLp_forward (f : core) : MemLp (KLCompactForward.raw f) 2 spectral :=
  (Lp.memLp (forward (toLp spatial f))).ae_eq (forward_ae f)

theorem forward_eq_toLp (f : core) :
    forward (toLp spatial f) = (memLp_forward f).toLp (KLCompactForward.raw f) := by
  apply Lp.ext
  exact (forward_ae f).trans (memLp_forward f).coeFn_toLp.symm

/-- Bessel's bound for the literal forward transform in the exact conventional measures. -/
theorem bessel (f : core) :
    (∫ t : Positive, ‖KLCompactForward.raw f t‖ ^ 2 ∂spectral) ≤
      ∫ x : Positive, ‖f.val x‖ ^ 2 ∂spatial := by
  have h := pow_le_pow_left₀ (norm_nonneg (forward (toLp spatial f)))
    (norm_forward_le (toLp spatial f)) 2
  rw [KLCompactLinear.norm_sq_integral, KLCompactLinear.norm_sq_integral] at h
  refine (le_of_eq ?_).trans (h.trans (le_of_eq ?_))
  · apply integral_congr_ae
    filter_upwards [forward_ae f] with t ht
    rw [ht]
  · apply integral_congr_ae
    filter_upwards [toLp_ae spatial f] with x hx
    rw [hx]

/-- The genuine integral transform has the adjoint's exact value on synthesized vectors. -/
theorem inverse_on_synthesis (F : Hspec) : forward (embedding F) = F := forward_embedding F

end DirichletWeylBound.KLHilbertAdjoint
