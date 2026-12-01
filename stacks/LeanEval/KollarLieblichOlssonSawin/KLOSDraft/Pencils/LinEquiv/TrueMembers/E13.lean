module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.TrueMembers.Scheme

set_option maxSynthPendingDepth 3

/-!
# E13: two true members of a linear pencil are linearly equivalent
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.TrueMembers

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsProper f]

/-- For a true member `S` of `F = k(t)` there is `h ∈ F^×` with `1_S = div h + (poles of t)`. -/
theorem exists_indicator_eq (hX : NPVar X k f) :
    letI := functionFieldAlgebra f
    ∀ (t : X.functionField), Transcendental k t → ∀ S, IsTrueMember (IntermediateField.adjoin k {t}) S →
      ∃ h : X.functionField, h ≠ 0 ∧ ∀ y : CodimOne X,
        Div.ofSet S y = X.ord h y.1 + max 0 (- X.ord t y.1) := by
  letI := functionFieldAlgebra f
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  have hconst := algebraMap_mem_range_stalk (f := f)
  intro t ht S ⟨y, hyv, hkr, hSeq, hred⟩
  obtain ⟨h, -, hh0, hh⟩ := exists_div_eq_of_true_member (k := k) (v := fun (y : CodimOne X) (g : X.functionField) => X.ord g y.1)
    ht (fun y => isOrd_ord hconst y) y ((isVertical_iff y).1 hyv) (kRational_aux hconst y hkr) S
    (fun j => by
      rw [hSeq]
      show (IsVertical _ j ∧ _) ↔ _
      rw [isVertical_iff, sameRing_iff])
    (fun j hj => hred j hj)
  exact ⟨h, hh0, fun j => hh j⟩

theorem linEquiv_aux (hX : NPVar X k f) :
    letI := functionFieldAlgebra f
    ∀ F : IntermediateField k X.functionField, IsLinearPencil F → ∀ S₁ S₂,
      IsTrueMember F S₁ → IsTrueMember F S₂ → LinEquiv X (Div.ofSet S₁) (Div.ofSet S₂) := by
  letI := functionFieldAlgebra f
  intro F ⟨t, ht, hF⟩ S₁ S₂ h₁ h₂
  subst hF
  obtain ⟨g₁, hg₁, e₁⟩ := exists_indicator_eq hX t ht S₁ h₁
  obtain ⟨g₂, hg₂, e₂⟩ := exists_indicator_eq hX t ht S₂ h₂
  refine ⟨g₁ / g₂, div_ne_zero hg₁ hg₂, fun y => ?_⟩
  rw [div_eq_mul_inv, Scheme.ord_mul hg₁ (inv_ne_zero hg₂), KLOS.ord_inv hg₂]
  have := e₁ y
  have := e₂ y
  simp only [Pi.sub_apply] at *
  omega

end KLOS.TrueMembers

end
