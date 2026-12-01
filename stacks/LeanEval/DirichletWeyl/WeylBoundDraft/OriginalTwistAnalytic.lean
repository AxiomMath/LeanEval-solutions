module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalTwistCompletion
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalGaussTwistSymmetry
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharacterMellinParity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalTwistAnalytic
open Complex UpperHalfPlane MeasureTheory Set
open EffectiveNebentypus AutomorphicLaplacian OriginalTwistCompletion
variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q) (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)
  (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ)

include hc in
/-- Absolute Mellin convergence for both actual finite-twist profiles at every complex s. -/
lemma integrable (δ : Bool) (s : ℂ) : IntegrableOn (fun y : ℝ =>
    SelfFrickeCompletion.profile (OriginalGaussTwist.function χ u lam he) δ y*(y:ℂ)^(s-3/2)) (Ioi 0) := by
  have hχ : χ (-1)≠0 := by
    intro hz
    have hh := CharacterMellinParity.square χ
    simp [hz] at hh
  obtain ⟨ha,hD⟩ := OriginalGaussTwist.decay χ u lam he hc
  exact (SelfFrickeCompletion.completion hχ (OriginalGaussTwist.smooth χ u lam he)
    (OriginalGaussTwistSymmetry.fricke χ u lam he hc) (by positivity : 0<Real.pi/4) ha hD δ).1 s

include hc in
/-- All analytic inputs are constructed from the original eigenvector and its actual finite Gauss twist. -/
theorem analytic (c : ℂ) (hcsq : c^2=1) :
    Differentiable ℂ (completed χ u lam he c) ∧
    (∀ s : ℂ, completed χ u lam he c (1-s)=c*completed χ u lam he c s) ∧
    (∀ a b : ℝ, ∃ C : ℝ, 0<C ∧ ∀ s : ℂ, a≤s.re → s.re≤b → ‖completed χ u lam he c s‖≤C) ∧
    (c=-1 → completed χ u lam he c (1/2)=0) := by
  obtain ⟨ha,hD⟩ := OriginalGaussTwist.decay χ u lam he hc
  exact SelectedFrickeCompletion.analytic (CharacterMellinParity.square χ) hcsq
    (OriginalGaussTwist.smooth χ u lam he) (OriginalGaussTwistSymmetry.fricke χ u lam he hc)
    (by positivity : 0<Real.pi/4) ha hD (OriginalHeckeCoefficients.coefficient χ u lam he 1)

include hc in
lemma completed_differentiable (c : ℂ) (hcsq : c^2=1) :
    Differentiable ℂ (completed χ u lam he c) := (analytic χ u lam he hc c hcsq).1

include hc in
lemma functional_equation (c : ℂ) (hcsq : c^2=1) (s : ℂ) :
    completed χ u lam he c (1-s)=c*completed χ u lam he c s :=
  (analytic χ u lam he hc c hcsq).2.1 s

include hc in
lemma strip_bound (c : ℂ) (hcsq : c^2=1) :
    ∀ a b : ℝ, ∃ C : ℝ, 0<C ∧ ∀ s : ℂ, a≤s.re → s.re≤b → ‖completed χ u lam he c s‖≤C :=
  (analytic χ u lam he hc c hcsq).2.2.1

include hc in
/-- The actual parity-selected L-function is entire, including exceptional spectral orders. -/
lemma LFunction_differentiable (c : ℂ) (hcsq : c^2=1) :
    Differentiable ℂ (LFunction χ u lam he c) :=
  SelectedGammaUncompletion.differentiable q _ _ (completed_differentiable χ u lam he hc c hcsq)

include hc in
/-- Original odd parity gives central zero of both the actual completion and its correctly shifted uncompletion. -/
lemma central_zero : completed χ u lam he (-1) (1/2)=0 ∧ LFunction χ u lam he (-1) (1/2)=0 := by
  have h := (analytic χ u lam he hc (-1) (by norm_num)).2.2.2 rfl
  exact ⟨h,SelectedGammaUncompletion.zero_of_completed_zero _ _ _ _ _ h⟩

end DirichletWeylBound.OriginalTwistAnalytic
