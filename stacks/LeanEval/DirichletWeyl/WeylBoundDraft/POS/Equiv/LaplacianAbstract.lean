module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap

set_option maxSynthPendingDepth 3

/-!
# Abstract core argument for commuting a bounded symmetric operator with a self-adjoint operator

(Used by `POS/EquivDelta.lean`.)  If `A` is self-adjoint, `T` bounded symmetric, and `f` is a graph-norm limit of
`s n ∈ dom A` with `T (s n) ∈ dom A` and `A (T (s n)) = T (A (s n))`, then `T f ∈ dom A` and `A (T f) = T (A f)`.
-/

@[expose] public section

namespace DirichletWeylBound.POS.Equiv
open Filter Topology LinearPMap
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Maximality of a self-adjoint operator: if `⟪w, x⟫ = ⟪y, A x⟫` for all `x ∈ dom A`, then `y ∈ dom A`
and `A y = w`. -/
theorem exists_of_inner {A : E →ₗ.[ℂ] E} (hA : IsSelfAdjoint A) (y w : E)
    (h : ∀ x : A.domain, inner ℂ w (x : E) = inner ℂ y (A x)) :
    ∃ hy : y ∈ A.domain, A ⟨y, hy⟩ = w := by
  have hA' : A† = A := hA
  have hy : y ∈ A†.domain := mem_adjoint_domain_of_exists y ⟨w, h⟩
  have hdense : Dense (A.domain : Set E) := hA.dense_domain
  have hdom : A†.domain = A.domain := by rw [hA']
  refine ⟨hdom ▸ hy, ?_⟩
  have h1 : A† ⟨y, hy⟩ = w := adjoint_apply_eq hdense ⟨y, hy⟩ h
  have h2 : A† ⟨y, hy⟩ = A ⟨y, hdom ▸ hy⟩ := by
    have := (LinearPMap.ext_iff.1 hA').2 (x := y) (hf := hy) (hg := hdom ▸ hy)
    exact this
  rw [← h2, h1]

/-- Symmetry of a self-adjoint operator on its domain. -/
theorem symm_of_selfAdjoint {A : E →ₗ.[ℂ] E} (hA : IsSelfAdjoint A) (x y : A.domain) :
    inner ℂ (A x) (y : E) = inner ℂ (x : E) (A y) := by
  have hA' : A† = A := hA
  have hdense : Dense (A.domain : Set E) := hA.dense_domain
  have hdom : A†.domain = A.domain := by rw [hA']
  have hx : (x : E) ∈ A†.domain := hdom.symm ▸ x.2
  have h := adjoint_isFormalAdjoint hdense ⟨x, hx⟩ y
  have h2 : A† ⟨x, hx⟩ = A x := by
    have := (LinearPMap.ext_iff.1 hA').2 (x := (x : E)) (hf := hx) (hg := x.2)
    exact this
  rw [← h2]
  exact h

/-- **Core argument.** -/
theorem apply_of_core {A : E →ₗ.[ℂ] E} (hA : IsSelfAdjoint A) (T : E →L[ℂ] E)
    (hT : ∀ x y, inner ℂ (T x) y = inner ℂ x (T y)) (f w : E) (s : ℕ → A.domain)
    (hs : Tendsto (fun n => (s n : E)) atTop (𝓝 f))
    (hAs : Tendsto (fun n => A (s n)) atTop (𝓝 w))
    (hTs : ∀ n, ∃ h : T (s n) ∈ A.domain, A ⟨T (s n), h⟩ = T (A (s n))) :
    ∃ h : T f ∈ A.domain, A ⟨T f, h⟩ = T w := by
  apply exists_of_inner hA
  intro x
  -- ⟪T w, x⟫ = lim ⟪T (A s_n), x⟫ = lim ⟪A (T s_n), x⟫ = lim ⟪T s_n, A x⟫ = ⟪T f, A x⟫
  have h1 : Tendsto (fun n => inner ℂ (T (A (s n))) (x : E)) atTop (𝓝 (inner ℂ (T w) (x : E))) :=
    ((continuous_id.inner continuous_const).tendsto _).comp (T.continuous.tendsto _ |>.comp hAs)
  have h2 : Tendsto (fun n => inner ℂ (T (s n)) (A x)) atTop (𝓝 (inner ℂ (T f) (A x))) :=
    ((continuous_id.inner continuous_const).tendsto _).comp (T.continuous.tendsto _ |>.comp hs)
  have h3 : ∀ n, inner ℂ (T (A (s n))) (x : E) = inner ℂ (T (s n)) (A x) := by
    intro n
    obtain ⟨hm, he⟩ := hTs n
    rw [← he]
    exact symm_of_selfAdjoint hA ⟨T (s n), hm⟩ x
  have h2' : Tendsto (fun n => inner ℂ (T (A (s n))) (x : E)) atTop (𝓝 (inner ℂ (T f) (A x))) := by
    simpa only [h3] using h2
  exact tendsto_nhds_unique h1 h2'

end DirichletWeylBound.POS.Equiv
