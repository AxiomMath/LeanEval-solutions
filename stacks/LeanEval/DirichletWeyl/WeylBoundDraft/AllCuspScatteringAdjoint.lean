module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspConvergentAdjoint
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspThresholdGerm
public import Mathlib.Analysis.Calculus.Deriv.Star

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspScatteringAdjoint
open Complex Set Filter Topology AllCuspLogPackets AllCuspScatteringPole
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The true pole-one regularization has the adjoint relation throughout its analytic half-plane. -/
lemma completed_adjoint (i j : SingularCusp χ) {s : ℂ} (hs : 1/2<s.re) :
    completed χ j i (conj s)=conj (completed χ i j s) := by
  let U : Set ℂ := {z | (1/2:ℝ)<z.re}
  have ho : IsOpen U := isOpen_Ioi.preimage Complex.continuous_re
  have hc : IsPreconnected U := (convex_halfSpace_gt Complex.reLm.isLinear (1/2)).isPreconnected
  have hf : AnalyticOnNhd ℂ (completed χ i j) U := fun z hz=>analyticAt_completed χ i j hz
  have hd : DifferentiableOn ℂ (conj ∘ completed χ j i ∘ conj) U := by
    intro z hz
    have he := (analyticAt_completed χ j i (s:=conj z) (by simpa [U] using hz)).differentiableAt.conj_conj
    simpa only [conj_conj] using he.differentiableWithinAt (s:=U)
  have hg : AnalyticOnNhd ℂ (conj ∘ completed χ j i ∘ conj) U := hd.analyticOnNhd ho
  have he : completed χ i j s=(conj ∘ completed χ j i ∘ conj) s := by
    apply AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hf hg hc (z₀:=2) (by norm_num [U]) ?_ hs
    refine eventually_of_mem ((isOpen_Ioi.preimage Complex.continuous_re).mem_nhds
      (by norm_num : 1<(2:ℂ).re)) (fun z (hz : 1<z.re)=>?_)
    have h := congrArg conj (AllCuspConvergentAdjoint.completed_adjoint χ i j hz)
    simpa only [conj_conj,Function.comp_apply] using h.symm
  simpa only [conj_conj,Function.comp_apply] using (congrArg conj he).symm

lemma continued_adjoint_interior (i j : SingularCusp χ) {s : ℂ} (hs : 1/2<s.re) (hs1 : s≠1) :
    AllCuspScatteringContinuation.continued χ j i (conj s)=
      conj (AllCuspScatteringContinuation.continued χ i j s) := by
  have hcs1 : conj s≠1 := by
    intro he
    apply hs1
    simpa only [conj_conj,map_one] using congrArg conj he
  have he := completed_adjoint χ i j hs
  rw [completed_eq χ j i hcs1,completed_eq χ i j hs1,map_mul,map_sub,map_one] at he
  exact mul_left_cancel₀ (sub_ne_zero.mpr hcs1) he

/-- Adjoint symmetry at the actual regularized pole value; this is not a positivity assertion. -/
lemma completed_one_adjoint (i j : SingularCusp χ) :
    completed χ j i 1=conj (completed χ i j 1) := by
  simpa only [map_one] using completed_adjoint χ i j (s:=1) (by norm_num)

end DirichletWeylBound.AllCuspScatteringAdjoint
