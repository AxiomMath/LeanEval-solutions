module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FourierBesselCuspDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalCuspSmoothRepresentative

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalCuspExponentialDecay

open Complex Set Filter Asymptotics MeasureTheory
open EffectiveNebentypus AutomorphicLaplacian CuspNebentypus OriginalCuspBesselSeries
open FourierBesselSmoothSynthesis OriginalCuspBesselSmooth
open scoped Topology ContDiff

variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q) (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : laplacian (character χ) (norm_character χ) u = (lam:ℂ) • u.val)
  (i : RationalCuspAtlas.Orbits q) (hs : Singular χ (RationalCuspAtlas.matrix i))

/-- Every genuine mixed partial of the canonical original cusp function decays exponentially,
with no coefficient bound among the hypotheses and including every exceptional eigenvalue. -/
theorem norm_mixed_iteratedDeriv_exp_decay (h k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 1 ≤ y →
      ‖iteratedDeriv h (fun a => iteratedDeriv k
        (fun b => function χ u lam he i hs (a,b)) y) x‖ ≤ C*Real.exp (-(Real.pi/4)*y) :=
  FourierBesselCuspDecay.norm_mixed_iteratedDeriv_exp_decay _
    (coefficient_subexponential χ u lam he i hs) h k

/-- The original cusp function itself has a uniform horizontal exponential bound. -/
theorem norm_function_exp_decay :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 1 ≤ y →
      ‖function χ u lam he i hs (x,y)‖ ≤ C*Real.exp (-(Real.pi/4)*y) :=
  FourierBesselCuspDecay.norm_seriesJet_exp_decay _
    (coefficient_subexponential χ u lam he i hs) 0 0

/-- The actual original canonical function is continuous on each positive vertical axis. -/
theorem continuousOn_axis (x : ℝ) :
    ContinuousOn (fun y => function χ u lam he i hs (x,y)) (Ioi 0) :=
  FourierBesselCuspDecay.continuousOn_seriesJet_axis _
    (coefficient_subexponential χ u lam he i hs) 0 0 x

/-- Actual exponential-decay input for the Maass Mellin integral; inversion is a separate theorem. -/
theorem isBigO_axis (x : ℝ) :
    (fun y => function χ u lam he i hs (x,y)) =O[atTop]
      (fun y : ℝ => Real.exp (-(Real.pi/4)*y)) :=
  FourierBesselCuspDecay.isBigO_seriesJet_axis _
    (coefficient_subexponential χ u lam he i hs) 0 0 x

/-- Positive-axis continuity for every actual mixed derivative, needed for derivative Mellin transforms. -/
theorem continuousOn_mixed_axis (h k : ℕ) (x : ℝ) :
    ContinuousOn (fun y => iteratedDeriv h (fun a => iteratedDeriv k
      (fun b => function χ u lam he i hs (a,b)) y) x) (Ioi 0) := by
  apply (FourierBesselCuspDecay.continuousOn_seriesJet_axis _
    (coefficient_subexponential χ u lam he i hs) h k x).congr
  intro y hy
  exact mixed_iteratedDeriv_synthesis _ (coefficient_subexponential χ u lam he i hs) h k x hy

/-- Every actual mixed derivative has exponential decay on each vertical axis. -/
theorem isBigO_mixed_axis (h k : ℕ) (x : ℝ) :
    (fun y => iteratedDeriv h (fun a => iteratedDeriv k
      (fun b => function χ u lam he i hs (a,b)) y) x) =O[atTop]
      (fun y : ℝ => Real.exp (-(Real.pi/4)*y)) := by
  obtain ⟨C,_hC,hb⟩ := norm_mixed_iteratedDeriv_exp_decay χ u lam he i hs h k
  apply IsBigO.of_bound C
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
  simpa only [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using hb x y hy

/-- Genuine original cuspidal eigenvectors have an AE smooth cusp representative with all-order
uniform exponential decay and the exact canonical Fourier–Bessel series at every singular cusp. -/
theorem exists_smooth_decay_representative (hc : u.val ∈ CuspidalZeroModeClosed.closedSubmodule χ) :
    ∃ F : ℝ × ℝ → ℂ,
      ContDiffOn ℝ ∞ F {p : ℝ × ℝ | 0 < p.2} ∧
      (CuspBandRestriction.pull (q := q) (CuspidalZeroMode.representative χ u.val)
        (RationalCuspAtlas.matrix i) =ᵐ[volume.restrict {p : ℝ × ℝ | 0 < p.2}] F) ∧
      (∀ p : ℝ × ℝ, 0 < p.2 → F p =
        ∑' n : ℤ, profile χ u lam he i hs n p.2*CuspFourierPhase.phase n p.1) ∧
      (∀ h k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 1 ≤ y →
        ‖iteratedDeriv h (fun a => iteratedDeriv k (fun b => F (a,b)) y) x‖ ≤
          C*Real.exp (-(Real.pi/4)*y)) :=
  ⟨function χ u lam he i hs,contDiffOn_function χ u lam he i hs,
    OriginalCuspSmoothRepresentative.ae_eq χ u lam he i hs hc,
    fun _p hp => function_eq_tsum χ u lam he i hs hp,
    norm_mixed_iteratedDeriv_exp_decay χ u lam he i hs⟩

end DirichletWeylBound.OriginalCuspExponentialDecay
