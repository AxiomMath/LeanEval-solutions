module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalCompactModulusLimit
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalCompactGeometricLimit

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalNoncompactGeometricBound
open Real Complex MeasureTheory Set Filter UniversalKernelCubicBound
open OriginalPoincareBessel OriginalFrickeCommonBessel
open scoped Topology ComplexConjugate

/-- The full diagonal-plus-offdiagonal expression with the literal infinite modulus sum. -/
def geometry {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {κ : Type*} (s : Finset κ) (a : κ→ℂ) (n : κ→ℕ) (f : ℝ→ℂ) : ℝ :=
  HyperbolicSeedDiagonal.mass f*(∑i∈s,‖a i‖^2)+
    (OriginalCompactModulusLimit.offDiagonal χ s (fun i => a i*conj (χ (n i:ZMod q))) n f).re

/-- The actual moving-cutoff compact geometry converges to the full absolutely convergent geometry. -/
theorem tendsto_geometry (F : ℝ→ℂ) (hF : Measurable F)
    (hFm : Integrable (momentDensity F)) {CF : ℝ} (hCF : 0≤CF)
    (hFb : ∀s,‖F s‖≤CF*Real.exp s)
    (he : IntegrableOn (fun y:ℝ => ‖LogSchwartzSeed.seed F y‖^2/y^2) (Ioi 0))
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {κ : Type*} (s : Finset κ) (a : κ→ℂ) (n : κ→ℕ) (hn : ∀i∈s,0<n i)
    (N : ℕ) (hN : 0<N) :
    Tendsto (fun k:ℕ => OriginalCompactGeometricLimit.geometry χ s a n N hN (LogSchwartzSeed.seed F) k)
      atTop (𝓝 (geometry χ s a n (LogSchwartzSeed.seed F))) := by
  have hm := (OriginalCompactTransformLimit.tendsto_mass he).mul_const (∑i∈s,‖a i‖^2)
  have ho := OriginalCompactModulusLimit.tendsto_offDiagonal F hF hFm hCF hFb χ s
    (fun i => a i*conj (χ (n i:ZMod q))) n hn N hN
  exact hm.add ((Complex.continuous_re.tendsto _).comp ho)

/-- The genuine selected continuous spectrum is bounded by the full noncompact geometry.
The decay and transform hypotheses remain explicit and must be proved for the chosen test seed. -/
theorem bound (F : ℝ→ℂ) (hF : Continuous F)
    (hFm : Integrable (momentDensity F)) {CF : ℝ} (hCF : 0≤CF)
    (hFb : ∀s,‖F s‖≤CF*Real.exp s)
    (he : IntegrableOn (fun y:ℝ => ‖LogSchwartzSeed.seed F y‖^2/y^2) (Ioi 0))
    (hi : ∀t:ℝ,IntegrableOn (fun y => LogSchwartzSeed.seed F y/(y:ℂ)^2*
      conj (profile (I*(t:ℂ)) 1 y)) (Ioi 0))
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2≠1)
    {κ : Type*} (s : Finset κ) (a : κ→ℂ) (n : κ→ℕ)
    (N : ℕ) (hN : 0<N) (hn : ∀i,0<n i) (hnN : ∀i,n i≤N)
    (hinj : Set.InjOn n (s:Set κ)) :
    (∫⁻t:ℝ,ENNReal.ofReal (ActualFrickeDensity.actualDensity χ t*
      weight (LogSchwartzSeed.seed F) t*‖heckePolynomial χ s a n t‖^2)) ≤
      ENNReal.ofReal (2*Real.pi*geometry χ s a n (LogSchwartzSeed.seed F)) := by
  have H := OriginalCompactGeometricLimit.bound χ hχ s a n N hN hn hnN hinj
    (LogSchwartzSeed.continuousOn hF) hi
  have ht := (tendsto_geometry F hF.measurable hFm hCF hFb he χ s a n (fun i _ => hn i) N hN).const_mul (2*Real.pi)
  have ht' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
  exact H.trans_eq ht'.liminf_eq

end DirichletWeylBound.OriginalNoncompactGeometricBound
