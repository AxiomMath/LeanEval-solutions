module
public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.Pow

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.HolomorphicSquareRoot
open Set Complex Filter
open scoped Topology

/-- A continuous square root of a nonvanishing holomorphic function is holomorphic. -/
theorem differentiableOn_of_sq {U : Set ℂ} (hU : IsOpen U) {f g : ℂ→ℂ}
    (hg : ContinuousOn g U) (hf : DifferentiableOn ℂ f U)
    (hf0 : ∀z∈U,f z≠0) (heq : ∀z∈U,g z^2=f z) : DifferentiableOn ℂ g U := by
  intro z hz
  have hg0 : g z≠0 := by intro h; have := heq z hz; rw [h,zero_pow (by norm_num)] at this; exact hf0 z hz this.symm
  have hpow : HasDerivAt (fun w : ℂ => w^2) (2*g z) (g z) := by
    simpa using hasDerivAt_pow 2 (g z)
  have hcomp : (fun w : ℂ => w^2) ∘ g =ᶠ[𝓝 z] f := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact heq w hw
  exact (HasDerivAt.of_comp_left (hg.continuousAt (hU.mem_nhds hz)) hpow
    ((hf z hz).differentiableAt (hU.mem_nhds hz)).hasDerivAt
    (mul_ne_zero (by norm_num) hg0) hcomp).differentiableAt.differentiableWithinAt

/-- Genuine square-root existence; the continuous branch theorem and inverse derivative produce
holomorphy, with no chosen-branch assumption. -/
theorem exists_square_root {U : Set ℂ} (hUc : IsSimplyConnected U) (hUo : IsOpen U)
    {f : ℂ→ℂ} (hf : DifferentiableOn ℂ f U) (hf0 : ∀z∈U,f z≠0) :
    ∃g : ℂ→ℂ, DifferentiableOn ℂ g U ∧ (∀z∈U,g z≠0) ∧ (∀z,g z^2=f z) := by
  obtain ⟨g,hgc,hg⟩ := Complex.exists_continuousOn_pow_eq hUc hUo hf.continuousOn
    (by rintro ⟨z,hz,he⟩; exact hf0 z hz he) (by norm_num : (2:ℕ)≠0)
  refine ⟨g,differentiableOn_of_sq hUo hgc hf hf0 (fun z _ => hg z),?_,hg⟩
  intro z hz he
  have h := hg z
  rw [he,zero_pow (by norm_num)] at h
  exact hf0 z hz h.symm

/-- Nonzero continuous square roots on a connected set are fixed by one value. -/
theorem eqOn_of_sq_eq {X : Type*} [TopologicalSpace X] {U : Set X} (hU : IsPreconnected U)
    {f g : X→ℂ} (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (hg0 : ∀z∈U,g z≠0) (heq : ∀z∈U,f z^2=g z^2) {a : X} (ha : a∈U) (he : f a=g a) :
    EqOn f g U := by
  have hc : ContinuousOn (fun z => f z/g z) U := hf.div hg hg0
  have hm : MapsTo (fun z => f z/g z) U ({1,-1}:Set ℂ) := by
    intro z hz
    rcases (sq_eq_sq_iff_eq_or_eq_neg).mp (heq z hz) with h | h
    · simp [h,hg0 z hz]
    · simp [h,hg0 z hz]
  intro z hz
  have h := hU.constant_of_mapsTo ((Set.finite_singleton (-1:ℂ)).insert 1).isDiscrete hc hm hz ha
  rw [he,div_self (hg0 a ha)] at h
  exact (div_eq_one_iff_eq (hg0 z hz)).mp h

end DirichletWeylBound.HolomorphicSquareRoot
