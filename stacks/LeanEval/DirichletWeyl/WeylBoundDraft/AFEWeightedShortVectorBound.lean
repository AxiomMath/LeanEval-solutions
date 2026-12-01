module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AFEWeightedShortQuantitative
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalProfileNormBound

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AFEWeightedShortVectorBound
open MeasureTheory UniversalKernelCubicBound OriginalProfileNormBound

/-- The actual original weighted Poincare vectors have a summable-argument norm majorant. -/
theorem bound (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) (j : ℕ) (hj : 1≤j) (q : ℕ) [NeZero q] :
    ∃C : ℝ,0≤C ∧ ∀(χ : DirichletCharacter ℂ q)(x : ℝ)(hx : 0<x)(n : ℕ)(hn : 0<n),
      ‖OriginalWeightedShortAFEVector.vector T Δ hΔ hT χ j hj x hx n hn‖≤C*(1+(n:ℝ))*x^(-2:ℝ) := by
  obtain ⟨A,M,E,hA,hM,hE,hb⟩ := AFEWeightedShortQuantitative.bounds T Δ hΔ hT j hj
  let H : ℝ := ∫u : ℝ,horizontal u
  have hH : 0≤H := integral_nonneg horizontal_nonneg
  let K : ℝ := A*M*H*modulusSum q
  have hK : 0≤K := by dsimp [K];exact mul_nonneg (by positivity) (modulusSum_nonneg q)
  let C : ℝ := E+K+1
  have hC : 0≤C := by dsimp [C];positivity
  refine ⟨C,hC,?_⟩
  intro χ x hx n hn
  let F := OriginalWeightedShortAFEVector.profile T Δ hΔ hT χ j hj x hx
  have h := hb χ x hx
  have he : HyperbolicSeedDiagonal.mass (LogSchwartzSeed.seed F)≤E*x^(-4:ℝ) := by
    simpa only [F,←OriginalWeightedShortAFEVector.seed_eq T Δ hΔ hT χ j hj x hx] using h.2.2
  have hv := norm_sq_le F F.continuous (OriginalWeightedShortAFEVector.moment T Δ hΔ hT χ j hj x hx)
    (by positivity : 0≤A*x^(-2:ℝ)) h.1 h.2.1
    (OriginalWeightedShortAFEVector.energy T Δ hΔ hT χ j hj x hx) he χ n hn
  have hp : (x^(-2:ℝ))^2=x^(-4:ℝ) := by rw [←Real.rpow_natCast,←Real.rpow_mul hx.le];norm_num
  have ht : ‖OriginalNoncompactPoincare.vector χ n hn (LogSchwartzSeed.seed F) (LogSchwartzSeed.continuousOn F.continuous)‖^2≤
      (E+K*(n:ℝ)^2)*x^(-4:ℝ) := by
    apply hv.trans_eq
    dsimp [K,H]
    rw [←hp]
    ring
  have hc : E+K*(n:ℝ)^2≤C^2*(1+(n:ℝ))^2 := by
    have hD : E+K≤C^2 := by dsimp [C];nlinarith [sq_nonneg (E+K)]
    have he1 : 1≤(1+(n:ℝ))^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) n]
    have hn1 : (n:ℝ)^2≤(1+(n:ℝ))^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) n]
    have ha := mul_le_mul_of_nonneg_left he1 hE
    have hk := mul_le_mul_of_nonneg_left hn1 hK
    nlinarith [mul_le_mul_of_nonneg_right hD (sq_nonneg (1+(n:ℝ)))]
  have hh : ‖OriginalNoncompactPoincare.vector χ n hn (LogSchwartzSeed.seed F) (LogSchwartzSeed.continuousOn F.continuous)‖≤
      C*(1+(n:ℝ))*x^(-2:ℝ) := by
    have hh := ht.trans (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hx.le (-4)))
    have heq : C^2*(1+(n:ℝ))^2*x^(-4:ℝ)=(C*(1+(n:ℝ))*x^(-2:ℝ))^2 := by rw [←hp];ring
    rw [heq] at hh
    have hr : 0≤C*(1+(n:ℝ))*x^(-2:ℝ) := by positivity
    nlinarith [norm_nonneg (OriginalNoncompactPoincare.vector χ n hn (LogSchwartzSeed.seed F) (LogSchwartzSeed.continuousOn F.continuous))]
  unfold OriginalWeightedShortAFEVector.vector OriginalProfileCoefficients.vector
  rw [norm_smul,Complex.norm_conj]
  exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans hh

end DirichletWeylBound.AFEWeightedShortVectorBound
