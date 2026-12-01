module

public import LeanEval.DirichletWeyl.WeylBoundDraft.WeakEigenCuspRealization
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspMixedDecayTransfer
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalCuspidalTwistConsumer

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ClassicalTwistCuspDecay
open Complex UpperHalfPlane MeasureTheory CompactQuotientL2 CuspidalZeroMode
open CuspTailEnergy CuspNebentypus EffectiveNebentypus HyperbolicQuotient KloostermanCosets
open scoped ContDiff
variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q)
  (u : AutomorphicLaplacian.Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : AutomorphicLaplacian.laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)
  (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ)
include hc

/-- At every integral cusp the actual twist is a horizontal translate of a genuine decaying synthesis. -/
lemma exists_synthesis (σ : KloostermanCosets.SL2) :
    ∃S : ℝ×ℝ→ℂ,
      (∀x y : ℝ,0<y → slice (q:=q*q) (OriginalGaussTwist.function χ u lam he) σ y x=S (x,y)) ∧
      (∀h k : ℕ,∃C : ℝ,0<C ∧ ∀x y : ℝ,1≤y →
        ‖iteratedDeriv h (fun a => iteratedDeriv k (fun b => S (a,b)) y) x‖≤
          C*Real.exp (-(Real.pi/4)*y)) := by
  let f := (ClassicalTwistL2.actual χ u lam he hc).toLp (OriginalGaussTwist.function χ u lam he)
  let hw := ClassicalSeedEigenEquation.actual_twist χ u lam he hc
  let ψ : DirichletCharacter ℂ (q*q) := 1
  have hf : f∈CuspidalZeroModeClosed.closedSubmodule ψ := ClassicalTwistCuspidal.cusp_vector χ u lam he hc
  have hrep : representative ψ f=ᵐ[volume] OriginalGaussTwist.function χ u lam he := by
    apply (EquivariantDomainL2.ae_domain_iff _ (representative_automorphic _ _)
      (ClassicalTwistCuspidal.automorphic χ u lam he hc)).mp
    exact (representative_ae_domain _ _).trans (MemLp.coeFn_toLp _)
  have hauto (g : CongruenceSubgroup.Gamma0 (q*q)) (z : ℍ) :
      OriginalGaussTwist.function χ u lam he (g•z)=nebentypus ψ g*OriginalGaussTwist.function χ u lam he z := by
    rw [ClassicalTwistCuspMeans.trivial_nebentypus,one_mul]
    exact ClassicalTwistCuspidal.level χ u lam he hc g z
  obtain ⟨i,g,hg⟩ := CuspCompactCore.integral_cusp_complete (q:=q*q) σ
  obtain ⟨a,ha⟩ := CuspScalingTransition.exists_slice_shift ψ hauto (RationalCuspAtlas.matrix i) σ g hg
  let hs : Singular ψ (RationalCuspAtlas.matrix i) := ClassicalTwistCuspidal.singular _
  let S := WeakEigenCuspBesselSmooth.function ψ f lam hw i hs
  refine ⟨fun p => S (p.1+a,p.2),?_,?_⟩
  · intro x y hy
    rw [ha y hy x,ClassicalTwistCuspMeans.trivial_nebentypus,one_mul]
    exact WeakEigenCuspRealization.cusp_eq ψ f lam hw hf _
      (OriginalGaussTwist.continuous χ u lam he) hrep i hs (x+a) y hy
  · intro h k
    obtain ⟨C,hC,hb⟩ := WeakEigenCuspExponentialDecay.norm_mixed_iteratedDeriv_exp_decay ψ f lam hw i hs h k
    refine ⟨C,hC,fun x y hy => ?_⟩
    rw [CuspMixedDecayTransfer.shift S a h k x y]
    exact hb (x+a) y hy

/-- Every literal mixed cusp derivative of the actual twist decays exponentially. -/
lemma mixed_exp_decay (σ : KloostermanCosets.SL2) (h k : ℕ) :
    ∃C : ℝ,0<C ∧ ∀x y : ℝ,1≤y →
      ‖iteratedDeriv h (fun a => iteratedDeriv k (fun b =>
        slice (q:=q*q) (OriginalGaussTwist.function χ u lam he) σ b a) y) x‖≤
          C*Real.exp (-(Real.pi/4)*y) := by
  obtain ⟨S,hS,hb⟩ := exists_synthesis χ u lam he hc σ
  obtain ⟨C,hC,hb⟩ := hb h k
  refine ⟨C,hC,fun x y hy => ?_⟩
  exact (congrArg norm (CuspMixedDecayTransfer.mixed_eq
    (F:=fun p => slice (q:=q*q) (OriginalGaussTwist.function χ u lam he) σ p.2 p.1)
    hS h k x (lt_of_lt_of_le zero_lt_one hy))).trans_le (hb x y hy)

/-- The actual smooth twist has exponential decay at every genuine integral cusp. -/
lemma norm_exp_decay (σ : KloostermanCosets.SL2) :
    ∃C : ℝ,0<C ∧ ∀x y : ℝ,1≤y →
      ‖slice (q:=q*q) (OriginalGaussTwist.function χ u lam he) σ y x‖≤
        C*Real.exp (-(Real.pi/4)*y) := by
  obtain ⟨S,hS,hb⟩ := exists_synthesis χ u lam he hc σ
  obtain ⟨C,hC,h⟩ := hb 0 0
  refine ⟨C,hC,fun x y hy => ?_⟩
  rw [hS x y (by linarith)]
  simpa only [iteratedDeriv_zero] using h x y hy

end DirichletWeylBound.ClassicalTwistCuspDecay
