module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalSmoothAutomorphy
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalCuspExponentialDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalInfinityZeroMode
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspScalingTransition

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FrickeSmoothRepresentative
open Complex MeasureTheory Set Filter Asymptotics UpperHalfPlane
open CompactQuotientL2 EffectiveNebentypus AutomorphicLaplacian CuspNebentypus
open Matrix.SpecialLinearGroup CuspStabilizer CuspTailEnergy KloostermanCosets
open scoped Topology ContDiff
variable {q : ℕ} [NeZero q]

/-- The actual atlas cusp equivalent to literal infinity. -/
def index (q : ℕ) [NeZero q] : RationalCuspAtlas.Orbits q :=
  (CuspCompactCore.integral_cusp_complete (q := q) 1).choose

def gamma (q : ℕ) [NeZero q] : CongruenceSubgroup.Gamma0 q :=
  (CuspCompactCore.integral_cusp_complete (q := q) 1).choose_spec.choose

lemma cusp_eq : mapGL ℝ (gamma q).val • cusp (RationalCuspAtlas.matrix (index q))=cusp 1 :=
  (CuspCompactCore.integral_cusp_complete (q := q) 1).choose_spec.choose_spec

lemma singular (χ : DirichletCharacter ℂ q) : Singular χ (RationalCuspAtlas.matrix (index q)) :=
  CuspIntegralTransition.singular χ _ 1 (gamma q) cusp_eq (OriginalInfinityZeroMode.singular_one χ)

variable (χ : DirichletCharacter ℂ q) (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)

/-- Genuine globally smooth original representative, with its cusp chosen by actual infinity equivalence. -/
def function : ℍ → ℂ := OriginalSmoothAutomorphy.function χ u lam he (index q) (singular χ)

lemma continuous : Continuous (function χ u lam he) :=
  OriginalSmoothAutomorphy.continuous χ u lam he (index q) (singular χ)

lemma smooth : ContDiffOn ℝ ∞ (CompactQuotientGreen.coord (function χ u lam he)) CompactPoincareSeries.upper :=
  OriginalSmoothAutomorphy.contDiffOn_coord χ u lam he (index q) (singular χ)

lemma ae_eq (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) :
    CuspidalZeroMode.representative χ u.val =ᵐ[volume] function χ u lam he :=
  OriginalSmoothAutomorphy.ae_eq χ u lam he (index q) (singular χ) hc

lemma automorphic (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ)
    (g : HyperbolicQuotient.effectiveGamma0 q) (z : ℍ) :
    function χ u lam he (g • z)=character χ g*function χ u lam he z :=
  OriginalSmoothAutomorphy.automorphic χ u lam he (index q) (singular χ) hc g z

lemma infinity_shift (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) :
    ∃ a : ℝ, ∀ y : ℝ, 0<y → ∀ x : ℝ,
      function χ u lam he (ofComplex (⟨x,y⟩:ℂ))=nebentypus χ (gamma q)*
        OriginalCuspBesselSmooth.function χ u lam he (index q) (singular χ) (x+a,y) := by
  have hauto (g : CongruenceSubgroup.Gamma0 q) (z : ℍ) :
      function χ u lam he (g • z)=nebentypus χ g*function χ u lam he z := by
    rw [←HyperbolicQuotient.gamma0Projection_smul,automorphic χ u lam he hc,character_projection]
  obtain ⟨a,ha⟩ := CuspScalingTransition.exists_slice_shift χ hauto
    (RationalCuspAtlas.matrix (index q)) 1 (gamma q) cusp_eq
  refine ⟨a,fun y hy x => ?_⟩
  have h := ha y hy x
  simpa only [slice,OriginalInfinityZeroMode.scaling_one,one_smul,function,
    OriginalSmoothAutomorphy.function,SmoothCuspUnscale.unscale_smul,ComplexPlaneLaplacian.onH,
    ofComplex_apply_of_im_pos (z := (⟨x+a,y⟩:ℂ)) hy,UpperHalfPlane.mk_re,UpperHalfPlane.mk_im] using h

/-- True literal-infinity exponential decay, uniform in the actual horizontal coordinate. -/
lemma norm_exp_decay (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) :
    ∃ C : ℝ, 0<C ∧ ∀ x y : ℝ, 1≤y →
      ‖function χ u lam he (ofComplex (⟨x,y⟩:ℂ))‖≤C*Real.exp (-(Real.pi/4)*y) := by
  obtain ⟨a,ha⟩ := infinity_shift χ u lam he hc
  obtain ⟨C,hC,hb⟩ := OriginalCuspExponentialDecay.norm_function_exp_decay χ u lam he (index q) (singular χ)
  refine ⟨C,hC,fun x y hy => ?_⟩
  rw [ha y (by linarith) x,norm_mul,norm_nebentypus,one_mul]
  exact hb (x+a) y hy

/-- Actual physical imaginary-axis values used in the completed Mellin integral. -/
def axis : ℝ → ℂ := fun y => function χ u lam he (ofComplex (Complex.I*y))

lemma continuousOn_axis : ContinuousOn (axis χ u lam he) (Ioi 0) :=
  (continuous χ u lam he).comp_continuousOn continuousOn_ofComplex_I_mul

lemma isBigO_axis (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) :
    axis χ u lam he =O[atTop] (fun y : ℝ => Real.exp (-(Real.pi/4)*y)) := by
  obtain ⟨C,_hC,hb⟩ := norm_exp_decay χ u lam he hc
  apply IsBigO.of_bound C
  filter_upwards [eventually_ge_atTop (1:ℝ)] with y hy
  have heq : (⟨0,y⟩:ℂ)=Complex.I*y := by apply Complex.ext <;> simp
  simpa only [axis,heq,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using hb 0 y hy

/-- The canonical Fricke representative equals any continuous representative of the same original class. -/
lemma unique (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) {F : ℍ → ℂ}
    (hF : Continuous F) (hrep : CuspidalZeroMode.representative χ u.val =ᵐ[volume] F) :
    function χ u lam he=F :=
  PlaneHyperbolicAE.eq_of_ae ((ae_eq χ u lam he hc).symm.trans hrep) (continuous χ u lam he) hF

end DirichletWeylBound.FrickeSmoothRepresentative
