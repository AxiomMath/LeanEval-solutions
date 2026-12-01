module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspQuadraticInfiniteDensity
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspQuadraticAFETrace
public import LeanEval.DirichletWeyl.WeylBoundDraft.InfiniteWeightedAFESpectral
public import LeanEval.DirichletWeyl.WeylBoundDraft.InfiniteWeightedShortAFESpectral

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspQuadraticInfiniteTrace
open Classical Complex MeasureTheory Filter Topology OriginalCubicSpectralBasis
open AllCuspInfiniteAFEDensity AllCuspQuadraticInfiniteDensity
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2=1)

include hχ in
lemma low_term_identity (T : ℝ) (hT : 0<T) (B : Basis χ) (p : EisensteinAFE.CubicIndex q) :
    InfiniteWeightedAFEConvergence.geometry T χ p=(∑'k,InfiniteWeightedAFEConvergence.cusp T hT χ B p k)+
      ∫t : ℝ,lowTerm χ T p t := by
  rw [←InfiniteWeightedAFEConvergence.geometry_eq T hT χ p,OriginalBilinearInterchange.geometry,
    AllCuspQuadraticAFETrace.low_identity χ hχ T hT B p]
  simp only [InfiniteWeightedAFEConvergence.cusp,OriginalBilinearInterchange.cusp,OriginalWeightedAFETrace.cusp_product,
    lowTerm,integral_const_mul,tsum_mul_left,mul_add]

include hχ in
/-- Actual infinite trace before using primitivity; both arithmetic/cusp sums and Bochner Fubini are justified. -/
theorem low_identity_before_primitive (T : ℝ) (hT : 0<T) (B : Basis χ) :
    (∑'p,InfiniteWeightedAFEConvergence.geometry T χ p)=
      (∑'k,∑'p,InfiniteWeightedAFEConvergence.cusp T hT χ B p k)+∫t : ℝ,low χ T t := by
  have hc := OriginalBilinearInterchange.cusp_outer InfiniteWeightedAFEConvergence.coefficient
    (OriginalWeightedAFETrace.rightVector T hT χ) (OriginalWeightedAFETrace.leftVector T hT χ) (InfiniteWeightedAFEConvergence.norm_criterion T hT χ) B
  have hx := OriginalBilinearInterchange.cusp_exchange InfiniteWeightedAFEConvergence.coefficient
    (OriginalWeightedAFETrace.rightVector T hT χ) (OriginalWeightedAFETrace.leftVector T hT χ) (InfiniteWeightedAFEConvergence.norm_criterion T hT χ) B
  change Summable (fun p=>‖∑'k,InfiniteWeightedAFEConvergence.cusp T hT χ B p k‖) at hc
  change (∑'p,∑'k,InfiniteWeightedAFEConvergence.cusp T hT χ B p k)=∑'k,∑'p,InfiniteWeightedAFEConvergence.cusp T hT χ B p k at hx
  simp_rw [low_term_identity χ hχ T hT B]
  rw [hc.of_norm.tsum_add (AllCuspQuadraticInfiniteDensity.low_summable_integrals χ hχ T hT).of_norm,hx,AllCuspQuadraticInfiniteDensity.low_exchange χ hχ T hT]

include hχ in
/-- The literal infinite original LOW geometry has its full all-cusp continuous decomposition. -/
theorem low_identity (T : ℝ) (hT : 0<T) (B : Basis χ) (hprimitive : χ.IsPrimitive) :
    (∑'p,InfiniteWeightedAFEConvergence.geometry T χ p)=
      (∑'k,InfiniteWeightedAFESpectral.cuspMoment T χ B k)+∫t : ℝ,low χ T t := by
  rw [low_identity_before_primitive χ hχ T hT B]
  simp only [InfiniteWeightedAFESpectral.cusp_sum T hT χ B hprimitive]

include hχ in
/-- Actual finite noncompact geometric sums exhaust the same proved infinite full trace. -/
theorem low_hasSum_geometry (T : ℝ) (hT : 0<T) (B : Basis χ) (hprimitive : χ.IsPrimitive) :
    HasSum (InfiniteWeightedAFEConvergence.geometry T χ)
      ((∑'k,InfiniteWeightedAFESpectral.cuspMoment T χ B k)+∫t : ℝ,low χ T t) := by
  rw [←low_identity χ hχ T hT B hprimitive]
  exact (InfiniteWeightedAFEConvergence.summable_geometry T hT χ).of_norm.hasSum

include hχ in
lemma low_tendsto_geometry (T : ℝ) (hT : 0<T) (B : Basis χ) (hprimitive : χ.IsPrimitive)
    (s : ℕ→Finset (EisensteinAFE.CubicIndex q)) (hs : Tendsto s atTop atTop) :
    Tendsto (fun N=>∑p∈s N,InfiniteWeightedAFEConvergence.geometry T χ p) atTop
      (𝓝 ((∑'k,InfiniteWeightedAFESpectral.cuspMoment T χ B k)+∫t : ℝ,low χ T t)) :=
  (low_hasSum_geometry χ hχ T hT B hprimitive).comp hs

include hχ in
lemma short_term_identity (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) (B : Basis χ) (p : EisensteinAFE.CubicIndex q) :
    InfiniteWeightedShortAFEConvergence.geometry T Δ χ p=(∑'k,InfiniteWeightedShortAFEConvergence.cusp T Δ hΔ hT χ B p k)+
      ∫t : ℝ,shortTerm χ T Δ p t := by
  rw [←InfiniteWeightedShortAFEConvergence.geometry_eq T Δ hΔ hT χ p,OriginalBilinearInterchange.geometry,
    AllCuspQuadraticAFETrace.short_identity χ hχ T Δ hΔ hT B p]
  simp only [InfiniteWeightedShortAFEConvergence.cusp,OriginalBilinearInterchange.cusp,OriginalWeightedShortAFETrace.cusp_product,
    shortTerm,integral_const_mul,tsum_mul_left,mul_add]

include hχ in
/-- Actual infinite trace before using primitivity; both arithmetic/cusp sums and Bochner Fubini are justified. -/
theorem short_identity_before_primitive (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) (B : Basis χ) :
    (∑'p,InfiniteWeightedShortAFEConvergence.geometry T Δ χ p)=
      (∑'k,∑'p,InfiniteWeightedShortAFEConvergence.cusp T Δ hΔ hT χ B p k)+∫t : ℝ,short χ T Δ t := by
  have hc := OriginalBilinearInterchange.cusp_outer InfiniteWeightedShortAFEConvergence.coefficient
    (OriginalWeightedShortAFETrace.rightVector T Δ hΔ hT χ) (OriginalWeightedShortAFETrace.leftVector T Δ hΔ hT χ) (InfiniteWeightedShortAFEConvergence.norm_criterion T Δ hΔ hT χ) B
  have hx := OriginalBilinearInterchange.cusp_exchange InfiniteWeightedShortAFEConvergence.coefficient
    (OriginalWeightedShortAFETrace.rightVector T Δ hΔ hT χ) (OriginalWeightedShortAFETrace.leftVector T Δ hΔ hT χ) (InfiniteWeightedShortAFEConvergence.norm_criterion T Δ hΔ hT χ) B
  change Summable (fun p=>‖∑'k,InfiniteWeightedShortAFEConvergence.cusp T Δ hΔ hT χ B p k‖) at hc
  change (∑'p,∑'k,InfiniteWeightedShortAFEConvergence.cusp T Δ hΔ hT χ B p k)=∑'k,∑'p,InfiniteWeightedShortAFEConvergence.cusp T Δ hΔ hT χ B p k at hx
  simp_rw [short_term_identity χ hχ T Δ hΔ hT B]
  rw [hc.of_norm.tsum_add (AllCuspQuadraticInfiniteDensity.short_summable_integrals χ hχ T Δ hΔ hT).of_norm,hx,AllCuspQuadraticInfiniteDensity.short_exchange χ hχ T Δ hΔ hT]

include hχ in
/-- The literal infinite original SHORT geometry has its full all-cusp continuous decomposition. -/
theorem short_identity (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) (B : Basis χ) (hprimitive : χ.IsPrimitive) :
    (∑'p,InfiniteWeightedShortAFEConvergence.geometry T Δ χ p)=
      (∑'k,InfiniteWeightedShortAFESpectral.cuspMoment T Δ χ B k)+∫t : ℝ,short χ T Δ t := by
  rw [short_identity_before_primitive χ hχ T Δ hΔ hT B]
  simp only [InfiniteWeightedShortAFESpectral.cusp_sum T Δ hΔ hT χ B hprimitive]

include hχ in
/-- Actual finite noncompact geometric sums exhaust the same proved infinite full trace. -/
theorem short_hasSum_geometry (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) (B : Basis χ) (hprimitive : χ.IsPrimitive) :
    HasSum (InfiniteWeightedShortAFEConvergence.geometry T Δ χ)
      ((∑'k,InfiniteWeightedShortAFESpectral.cuspMoment T Δ χ B k)+∫t : ℝ,short χ T Δ t) := by
  rw [←short_identity χ hχ T Δ hΔ hT B hprimitive]
  exact (InfiniteWeightedShortAFEConvergence.summable_geometry T Δ hΔ hT χ).of_norm.hasSum

include hχ in
lemma short_tendsto_geometry (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) (B : Basis χ) (hprimitive : χ.IsPrimitive)
    (s : ℕ→Finset (EisensteinAFE.CubicIndex q)) (hs : Tendsto s atTop atTop) :
    Tendsto (fun N=>∑p∈s N,InfiniteWeightedShortAFEConvergence.geometry T Δ χ p) atTop
      (𝓝 ((∑'k,InfiniteWeightedShortAFESpectral.cuspMoment T Δ χ B k)+∫t : ℝ,short χ T Δ t)) :=
  (short_hasSum_geometry χ hχ T Δ hΔ hT B hprimitive).comp hs

end DirichletWeylBound.AllCuspQuadraticInfiniteTrace
