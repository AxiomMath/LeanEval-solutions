module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspInfiniteAFETrace
public import LeanEval.DirichletWeyl.WeylBoundDraft.InfiniteWeightedAFETrace
public import LeanEval.DirichletWeyl.WeylBoundDraft.InfiniteWeightedShortAFETrace

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspInfiniteAFEResidual
open Classical Complex MeasureTheory Filter Topology OriginalCubicSpectralBasis
open AllCuspInfiniteAFEDensity AllCuspInfiniteAFETrace
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The exact signed difference of full all-cusp and distinguished sixth densities. -/
def lowDensity (T : ℝ) (t : ℝ) : ℂ :=
  low χ T t-(2*Real.pi:ℂ)⁻¹*InfiniteWeightedAFESpectral.sixth T χ t

/-- The exact signed difference of full all-cusp and distinguished sixth densities. -/
def shortDensity (T Δ : ℝ) (t : ℝ) : ℂ :=
  short χ T Δ t-(2*Real.pi:ℂ)⁻¹*InfiniteWeightedShortAFESpectral.sixth T Δ χ t

variable (hχ : χ^2≠1)

include hχ in
lemma low_integrable (T : ℝ) (hT : 0<T) (hprimitive : χ.IsPrimitive) :
    Integrable (lowDensity χ T) :=
  (AllCuspInfiniteAFEDensity.low_integrable χ hχ T hT).sub
    ((InfiniteWeightedAFESpectral.integrable_sixth T hT χ hprimitive hχ).const_mul _)

include hχ in
lemma low_integral (T : ℝ) (hT : 0<T) (hprimitive : χ.IsPrimitive) :
    (∫t : ℝ,lowDensity χ T t)=
      (∫t : ℝ,low χ T t)-(2*Real.pi)⁻¹ • (∫t : ℝ,InfiniteWeightedAFESpectral.sixth T χ t) := by
  unfold lowDensity
  rw [integral_sub (AllCuspInfiniteAFEDensity.low_integrable χ hχ T hT)
    ((InfiniteWeightedAFESpectral.integrable_sixth T hT χ hprimitive hχ).const_mul _),integral_const_mul,Complex.real_smul]
  push_cast
  rfl

/-- The actual retained complex residual is exactly the full-minus-selected density integral. -/
theorem low_identity (T : ℝ) (hT : 0<T) (B : Basis χ) (hprimitive : χ.IsPrimitive) :
    (∑'p,InfiniteWeightedAFEConvergence.residual T hT χ hχ p)=∫t : ℝ,lowDensity χ T t := by
  rw [low_integral χ hχ T hT hprimitive]
  have ho := InfiniteWeightedAFETrace.identity T hT χ B hprimitive hχ
  have hn := AllCuspInfiniteAFETrace.low_identity χ hχ T hT B hprimitive
  linear_combination hn-ho

lemma low_hasSum_residual (T : ℝ) (hT : 0<T) (B : Basis χ) (hprimitive : χ.IsPrimitive) :
    HasSum (InfiniteWeightedAFEConvergence.residual T hT χ hχ) (∫t : ℝ,lowDensity χ T t) := by
  rw [←low_identity χ hχ T hT B hprimitive]
  exact (InfiniteWeightedAFEConvergence.summable_residual T hT χ B hχ).of_norm.hasSum

include hχ in
/-- The literal original localized moment exhausts geometry minus the proved explicit residual integral. -/
theorem low_tendsto_moment (T : ℝ) (hT : 0<T) (B : Basis χ) (hprimitive : χ.IsPrimitive) :
    Tendsto (fun N:ℕ=>OriginalFiniteFrickeMoment.moment B N (Nat.cast_nonneg N)
      (fun lam=>(OriginalLowSpectralWeight.weight T lam:ℂ)) (-N) N (fun t=>SpectralTest.lowTest T (t:ℂ))) atTop
      (𝓝 ((∑'p,InfiniteWeightedAFEConvergence.geometry T χ p)-(∫t : ℝ,lowDensity χ T t))) := by
  have he : (∑'k,InfiniteWeightedAFESpectral.cuspMoment T χ B k)+
      (2*Real.pi)⁻¹ • (∫t : ℝ,InfiniteWeightedAFESpectral.sixth T χ t)=
      (∑'p,InfiniteWeightedAFEConvergence.geometry T χ p)-(∫t : ℝ,lowDensity χ T t) := by
    rw [AllCuspInfiniteAFETrace.low_identity χ hχ T hT B hprimitive,
      low_integral χ hχ T hT hprimitive]
    abel
  rw [←he]
  exact InfiniteWeightedAFETrace.tendsto_moment T hT χ B hprimitive hχ

include hχ in
lemma short_integrable (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) (hprimitive : χ.IsPrimitive) :
    Integrable (shortDensity χ T Δ) :=
  (AllCuspInfiniteAFEDensity.short_integrable χ hχ T Δ hΔ hT).sub
    ((InfiniteWeightedShortAFESpectral.integrable_sixth T Δ hΔ hT χ hprimitive hχ).const_mul _)

include hχ in
lemma short_integral (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) (hprimitive : χ.IsPrimitive) :
    (∫t : ℝ,shortDensity χ T Δ t)=
      (∫t : ℝ,short χ T Δ t)-(2*Real.pi)⁻¹ • (∫t : ℝ,InfiniteWeightedShortAFESpectral.sixth T Δ χ t) := by
  unfold shortDensity
  rw [integral_sub (AllCuspInfiniteAFEDensity.short_integrable χ hχ T Δ hΔ hT)
    ((InfiniteWeightedShortAFESpectral.integrable_sixth T Δ hΔ hT χ hprimitive hχ).const_mul _),integral_const_mul,Complex.real_smul]
  push_cast
  rfl

/-- The actual retained complex residual is exactly the full-minus-selected density integral. -/
theorem short_identity (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) (B : Basis χ) (hprimitive : χ.IsPrimitive) :
    (∑'p,InfiniteWeightedShortAFEConvergence.residual T Δ hΔ hT χ hχ p)=∫t : ℝ,shortDensity χ T Δ t := by
  rw [short_integral χ hχ T Δ hΔ hT hprimitive]
  have ho := InfiniteWeightedShortAFETrace.identity T Δ hΔ hT χ B hprimitive hχ
  have hn := AllCuspInfiniteAFETrace.short_identity χ hχ T Δ hΔ hT B hprimitive
  linear_combination hn-ho

lemma short_hasSum_residual (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) (B : Basis χ) (hprimitive : χ.IsPrimitive) :
    HasSum (InfiniteWeightedShortAFEConvergence.residual T Δ hΔ hT χ hχ) (∫t : ℝ,shortDensity χ T Δ t) := by
  rw [←short_identity χ hχ T Δ hΔ hT B hprimitive]
  exact (InfiniteWeightedShortAFEConvergence.summable_residual T Δ hΔ hT χ B hχ).of_norm.hasSum

include hχ in
/-- The literal original localized moment exhausts geometry minus the proved explicit residual integral. -/
theorem short_tendsto_moment (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) (B : Basis χ) (hprimitive : χ.IsPrimitive) :
    Tendsto (fun N:ℕ=>OriginalFiniteFrickeMoment.moment B N (Nat.cast_nonneg N)
      (fun lam=>(OriginalShortSpectralWeight.weight T Δ lam:ℂ)) (-N) N (fun t=>AdmissibleShortTest.test T Δ (t:ℂ))) atTop
      (𝓝 ((∑'p,InfiniteWeightedShortAFEConvergence.geometry T Δ χ p)-(∫t : ℝ,shortDensity χ T Δ t))) := by
  have he : (∑'k,InfiniteWeightedShortAFESpectral.cuspMoment T Δ χ B k)+
      (2*Real.pi)⁻¹ • (∫t : ℝ,InfiniteWeightedShortAFESpectral.sixth T Δ χ t)=
      (∑'p,InfiniteWeightedShortAFEConvergence.geometry T Δ χ p)-(∫t : ℝ,shortDensity χ T Δ t) := by
    rw [AllCuspInfiniteAFETrace.short_identity χ hχ T Δ hΔ hT B hprimitive,
      short_integral χ hχ T Δ hΔ hT hprimitive]
    abel
  rw [←he]
  exact InfiniteWeightedShortAFETrace.tendsto_moment T Δ hΔ hT χ B hprimitive hχ

end DirichletWeylBound.AllCuspInfiniteAFEResidual
