module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalGaussTwist
public import LeanEval.DirichletWeyl.WeylBoundDraft.GaussTwistParity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalGaussTwistSymmetry
open Complex UpperHalfPlane
open EffectiveNebentypus AutomorphicLaplacian OriginalGaussTwist
variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q) (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)
  (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ)

include hc in
/-- The literal original finite Gauss twist has its genuine conductor-q² Fricke identity. -/
lemma fricke (z : ℍ) :
    function χ u lam he (FrickeMatrix.W (q*q) • z)=χ (-1)*function χ u lam he z := by
  exact GaussTwistFricke.apply_fricke χ _ (FrickeSmoothRepresentative.automorphic χ u lam he hc) z

include hc in
/-- Actual axis inversion at Mellin scale Q=q. -/
lemma axis_inversion {y : ℝ} (hy : 0<y) :
    SelfFrickeProfiles.axis (function χ u lam he) (1/((q:ℝ)^2*y))=
      χ (-1)*SelfFrickeProfiles.axis (function χ u lam he) y :=
  SelfFrickeProfiles.axis_inversion (fricke χ u lam he hc) hy

include hc in
/-- The actual y*Dx profile has the opposite Fricke sign, with its exact differential minus sign. -/
lemma oddAxis_inversion {y : ℝ} (hy : 0<y) :
    SelfFrickeProfiles.oddAxis (function χ u lam he) (1/((q:ℝ)^2*y))=
      (-χ (-1))*SelfFrickeProfiles.oddAxis (function χ u lam he) y :=
  SelfFrickeProfiles.oddAxis_inversion (smooth χ u lam he) (fricke χ u lam he hc) hy

include hc in
/-- The actual original reflection eigenvalue is multiplied by chi(-1) under the genuine twist. -/
lemma parity (c : ℂ) (hR : OriginalReflection.operator χ u.val=c • u.val) (z : ℍ) :
    function χ u lam he (UpperHalfPlane.J • z)=(χ (-1)*c)*function χ u lam he z :=
  GaussTwistParity.apply_parity χ _ (FrickeSmoothRepresentative.automorphic χ u lam he hc) c
    (OriginalFiniteTranslation.parity χ u lam he hc c hR) z

end DirichletWeylBound.OriginalGaussTwistSymmetry
