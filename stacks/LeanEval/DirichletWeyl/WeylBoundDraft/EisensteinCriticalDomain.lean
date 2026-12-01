module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.EisensteinCriticalDomain

open Complex
open scoped Topology

/-- An explicit domain defined using the actual nonvanishing denominator.
The central quadratic point is excluded until its reciprocal-L pole is removed. -/
@[expose] def goodDomain {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : Set ℂ :=
  {s | 0 < s.re ∧ s ≠ 1 ∧ (χ^2 ≠ 1 ∨ s ≠ 1/2) ∧ (χ^2).LFunction (2*s) ≠ 0}

theorem L_regular {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : s∈goodDomain χ) : 2*s ≠ 1 ∨ χ^2 ≠ 1 := by
  rcases hs.2.2.1 with hχ | hs
  · exact .inr hχ
  · left
    intro h
    apply hs
    linear_combination h/2

theorem differentiableAt_denominator {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : s∈goodDomain χ) :
    DifferentiableAt ℂ (fun u : ℂ => (χ^2).LFunction (2*u)) s :=
  (DirichletCharacter.differentiableAt_LFunction (χ^2) (2*s) (L_regular χ hs)).comp s
    ((differentiableAt_const (2 : ℂ)).mul differentiableAt_id)

theorem isOpen_goodDomain {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : IsOpen (goodDomain χ) := by
  apply isOpen_iff_mem_nhds.mpr
  intro s hs
  have hpos : ∀ᶠ u : ℂ in nhds s, 0 < u.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs.1
  have hone : ∀ᶠ u : ℂ in nhds s, u ≠ 1 := continuousAt_id.eventually_ne hs.2.1
  have hhalf : ∀ᶠ u : ℂ in nhds s, χ^2 ≠ 1 ∨ u ≠ 1/2 := by
    rcases hs.2.2.1 with hχ | h
    · exact Filter.Eventually.of_forall (fun _ => .inl hχ)
    · exact (continuousAt_id.eventually_ne h).mono (fun _ h => .inr h)
  have hL := (differentiableAt_denominator χ hs).continuousAt.eventually_ne hs.2.2.2
  filter_upwards [hpos,hone,hhalf,hL] with u hu hu1 hu2 huL
  exact ⟨hu,hu1,hu2,huL⟩

@[expose] def criticalPoint (t : ℝ) : ℂ := 1/2+I*(t : ℂ)

@[simp] theorem criticalPoint_re (t : ℝ) : (criticalPoint t).re = 1/2 := by simp [criticalPoint]
@[simp] theorem criticalPoint_im (t : ℝ) : (criticalPoint t).im = t := by simp [criticalPoint]

/-- The actual zero-free line theorem supplies the required critical-point denominator. -/
theorem critical_denominator_ne_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (t : ℝ) (ht : t ≠ 0 ∨ χ^2 ≠ 1) : (χ^2).LFunction (2*criticalPoint t) ≠ 0 := by
  apply DirichletCharacter.LFunction_ne_zero_of_re_eq_one (χ^2) (by simp)
  rcases ht with ht | hχ
  · right
    intro h
    have he := congrArg Complex.im h
    simp at he
    exact ht (by linarith)
  · exact .inl hχ

theorem criticalPoint_mem {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (t : ℝ) (ht : t ≠ 0 ∨ χ^2 ≠ 1) : criticalPoint t∈goodDomain χ := by
  refine ⟨by simp,?_,?_,critical_denominator_ne_zero χ t ht⟩
  · intro h
    have he := congrArg Complex.re h
    norm_num at he
  · rcases ht with ht | hχ
    · right
      intro h
      have he := congrArg Complex.im h
      simp at he
      exact ht he
    · exact .inl hχ

/-- The critical-point extension has an actual open ball as its spectral neighborhood. -/
theorem exists_critical_ball {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (t : ℝ) (ht : t ≠ 0 ∨ χ^2 ≠ 1) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball (criticalPoint t) r ⊆ goodDomain χ :=
  Metric.isOpen_iff.mp (isOpen_goodDomain χ) _ (criticalPoint_mem χ t ht)

end DirichletWeylBound.EisensteinCriticalDomain
