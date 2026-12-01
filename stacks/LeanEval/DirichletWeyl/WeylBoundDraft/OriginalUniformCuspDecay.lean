module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickeSmoothRepresentative
public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickeHorizontalDerivative

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalUniformCuspDecay
open Complex UpperHalfPlane MeasureTheory
open EffectiveNebentypus AutomorphicLaplacian FrickeSmoothRepresentative
open CompactEuclideanGreen CompactQuotientGreen KloostermanCosets
variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q) (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)

/-- Every horizontal derivative of the actual physical original representative has uniform exponential decay. -/
lemma horizontal (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) (n : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ x y : ℝ, 1≤y →
      ‖iteratedDeriv n (fun a : ℝ => function χ u lam he (ofComplex (⟨a,y⟩:ℂ))) x‖≤
        C*Real.exp (-(Real.pi/4)*y) := by
  obtain ⟨a,ha⟩ := infinity_shift χ u lam he hc
  obtain ⟨C,hC,hb⟩ := OriginalCuspExponentialDecay.norm_mixed_iteratedDeriv_exp_decay
    χ u lam he (index q) (singular χ) n 0
  refine ⟨C,hC,fun x y hy => ?_⟩
  rw [funext (ha y (by linarith)),iteratedDeriv_const_mul_field]
  have hshift := congrFun (iteratedDeriv_comp_add_const n
    (fun x : ℝ => OriginalCuspBesselSmooth.function χ u lam he (index q) (singular χ) (x,y)) a) x
  rw [hshift,norm_mul,norm_nebentypus,one_mul]
  simpa only [iteratedDeriv_zero] using hb (x+a) y hy

/-- Uniform literal directional-derivative decay, compatible with the actual Fricke chain-rule API. -/
lemma directional (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) :
    ∃ C : ℝ, 0<C ∧ ∀ x y : ℝ, 1≤y →
      ‖D (coord (function χ u lam he)) 1 (⟨x,y⟩:ℂ)‖≤C*Real.exp (-(Real.pi/4)*y) := by
  obtain ⟨C,hC,hb⟩ := horizontal χ u lam he hc 1
  refine ⟨C,hC,fun x y hy => ?_⟩
  rw [FrickeHorizontalDerivative.D_horizontal (smooth χ u lam he) x y (by linarith)]
  simpa only [iteratedDeriv_one] using hb x y hy

include lam he in
/-- The uniform physical cusp bounds belong to any genuine continuous original representative. -/
lemma representative (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) {F : ℍ → ℂ}
    (hF : Continuous F) (hrep : CuspidalZeroMode.representative χ u.val =ᵐ[volume] F) :
    (∃ C : ℝ, 0<C ∧ ∀ x y : ℝ, 1≤y →
      ‖F (ofComplex (⟨x,y⟩:ℂ))‖≤C*Real.exp (-(Real.pi/4)*y)) ∧
    (∀ n : ℕ, ∃ C : ℝ, 0<C ∧ ∀ x y : ℝ, 1≤y →
      ‖iteratedDeriv n (fun a : ℝ => F (ofComplex (⟨a,y⟩:ℂ))) x‖≤
        C*Real.exp (-(Real.pi/4)*y)) := by
  rw [←unique χ u lam he hc hF hrep]
  exact ⟨norm_exp_decay χ u lam he hc,horizontal χ u lam he hc⟩

end DirichletWeylBound.OriginalUniformCuspDecay
