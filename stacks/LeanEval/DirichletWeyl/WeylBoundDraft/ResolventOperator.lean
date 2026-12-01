module
public import Mathlib.Analysis.InnerProductSpace.LinearPMap

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.ResolventOperator
open scoped Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (R : H →L[ℂ] H) (hR : Function.Injective R)

@[expose] def domain : Submodule ℂ H := R.range

@[expose] def parametrization : H ≃ₗ[ℂ] domain R := LinearEquiv.ofInjective R.toLinearMap hR

/-- The actual partial operator with domain equal to the resolvent range. -/
@[expose] def operator : H →ₗ.[ℂ] H :=
  ⟨domain R, (parametrization R hR).symm.toLinearMap - (domain R).subtype⟩

@[simp] theorem parametrization_val (f : H) : (parametrization R hR f).val = R f := rfl

@[simp] theorem apply_parametrization (f : H) :
    operator R hR (parametrization R hR f) = f - R f := by
  change (parametrization R hR).symm (parametrization R hR f) - R f = _
  rw [LinearEquiv.symm_apply_apply]

/-- Applying R to A u + u recovers u exactly. -/
theorem inverse_identity (u : (operator R hR).domain) :
    R (operator R hR u + u.val) = u.val := by
  change R ((parametrization R hR).symm u - u.val + u.val) = _
  rw [sub_add_cancel]
  exact LinearEquiv.ofInjective_symm_apply R.toLinearMap u

/-- An equation R f = u determines both domain membership and the operator value. -/
theorem apply_of_resolvent_eq {f u : H} (h : R f = u) (hu : u ∈ (operator R hR).domain) :
    operator R hR ⟨u,hu⟩ = f - u := by
  have he : (⟨u,hu⟩ : (operator R hR).domain) = parametrization R hR f := Subtype.ext h.symm
  rw [he, apply_parametrization, h]

variable (hsym : ∀ x y : H, inner ℂ (R x) y = inner ℂ x (R y))

include hsym in
theorem symmetric : (operator R hR).IsFormalAdjoint (operator R hR) := by
  intro u v
  obtain ⟨f,rfl⟩ := (parametrization R hR).surjective u
  obtain ⟨g,rfl⟩ := (parametrization R hR).surjective v
  simp only [apply_parametrization, parametrization_val, inner_sub_left, inner_sub_right]
  rw [hsym f g]

include hsym in
/-- Maximal adjoint relation: every adjoint vector belongs to the actual operator domain. -/
theorem adjoint_relation (u f : H) :
    (∀ v : (operator R hR).domain, inner ℂ f v.val = inner ℂ u (operator R hR v)) ↔
      ∃ hu : u ∈ (operator R hR).domain, operator R hR ⟨u,hu⟩ = f := by
  constructor
  · intro h
    have he : R (f+u) = u := by
      apply ext_inner_right ℂ
      intro g
      rw [hsym]
      have hh := h (parametrization R hR g)
      simp only [parametrization_val, apply_parametrization, inner_sub_right] at hh
      rw [inner_add_left, hh]
      ring
    have hu : u ∈ (operator R hR).domain := ⟨f+u,he⟩
    refine ⟨hu, ?_⟩
    rw [apply_of_resolvent_eq R hR he hu]
    exact add_sub_cancel_right f u
  · rintro ⟨hu,rfl⟩
    exact symmetric R hR hsym ⟨u,hu⟩

variable [CompleteSpace H]

include hsym in
theorem dense_domain : Dense ((operator R hR).domain : Set H) := by
  have hker : R.ker = ⊥ := R.ker_eq_bot.mpr hR
  have ho : (domain R).topologicalClosureᗮ = ⊥ := by
    rw [Submodule.orthogonal_closure]
    exact (show R.toLinearMap.IsSymmetric from hsym).orthogonal_range.trans hker
  have ht : (domain R).topologicalClosure = ⊤ := Submodule.orthogonal_eq_bot_iff.mp ho
  apply dense_iff_closure_eq.mpr
  change ((domain R).topologicalClosure : Set H) = Set.univ
  rw [ht]
  rfl

include hsym in
/-- True selfadjointness for Mathlib's unbounded-operator adjoint. -/
theorem selfAdjoint : IsSelfAdjoint (operator R hR) := by
  apply LinearPMap.isSelfAdjoint_def.mpr
  apply le_antisymm
  · refine ⟨?_, ?_⟩
    · intro u hu
      exact ((adjoint_relation R hR hsym u ((operator R hR).adjoint ⟨u,hu⟩)).mp
        (LinearPMap.adjoint_isFormalAdjoint (dense_domain R hR hsym) ⟨u,hu⟩)).choose
    · intro u v huv
      obtain ⟨hv,hvval⟩ := (adjoint_relation R hR hsym u.val ((operator R hR).adjoint u)).mp
        (LinearPMap.adjoint_isFormalAdjoint (dense_domain R hR hsym) u)
      have he : (⟨u.val,hv⟩ : (operator R hR).domain) = v := Subtype.ext huv
      exact hvval.symm.trans (congrArg (operator R hR) he)
  · exact (symmetric R hR hsym).le_adjoint (dense_domain R hR hsym)

include hsym in
theorem isClosed : (operator R hR).IsClosed := (selfAdjoint R hR hsym).isClosed

end DirichletWeylBound.ResolventOperator
