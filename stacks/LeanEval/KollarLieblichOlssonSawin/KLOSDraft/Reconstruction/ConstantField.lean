module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.Basic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.Projective
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.ConstantFieldClosed
public import StacksFrontier.AlgebraicGeometry.NormalExtension.Basic

set_option maxSynthPendingDepth 3

/-!
# The constant field (statement used by the reconstruction; proof: worker W-kappa)

A normal integral scheme projective over a field `K` of characteristic zero has a constant field
`κ` (`Γ(X, 𝒪_X)`, a finite extension of `K`) in the sense of `KLOS.IsConstantField`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry KLOS.LeanEvalDefs

universe u

namespace KLOS

theorem isConstantField_constantField (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X]
    (hX : IsNormalScheme X) {K : Type u} [Field K] (f : X ⟶ Spec (.of K)) [IsProper f] :
    IsConstantField X (constantField f) := by
  intro g
  constructor
  · rintro (h | rfl)
    · by_cases hg : g = 0
      · exact ⟨0, by simp [hg]⟩
      obtain ⟨s, hs⟩ := AlgebraicGeometry.exists_germ_top_eq_of_forall_zero_le_ord
        (isIntegrallyClosed_affineOpen hX) hg fun z _ => h ⟨z, ‹_›⟩
      exact ⟨s, hs⟩
    · exact ⟨0, by simp⟩
  · rintro ⟨s, rfl⟩
    by_cases hs : s = 0
    · exact Or.inr (by simp [hs])
    refine Or.inl fun y => ?_
    have := Scheme.ord_le_smul (X := X) (U := ⊤) (x := y.1) trivial hs 1
    have e : ((s : Γ(X, ⊤)) • (1 : X.functionField)) =
        algebraMap (constantField f) X.functionField s := by
      rw [Algebra.smul_def, mul_one]
    rw [ord_one] at this
    exact le_of_le_of_eq this (congrArg (fun g => X.ord g y.1) e)

theorem exists_constantField (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X]
    (hX : IsNormalScheme X) {K : Type u} [Field K] [CharZero K] (f : X ⟶ Spec (.of K))
    (hf : IsProjectiveHom f) :
    ∃ (κ : Type u) (_ : Field κ) (_ : CharZero κ) (_ : Algebra κ X.functionField),
      IsConstantField X κ := by
  have : IsProper f := isProper_of_isProjectiveHom hf
  exact ⟨constantField f, inferInstance,
    charZero_of_injective_algebraMap (algebraMap K (constantField f)).injective, inferInstance,
    isConstantField_constantField X hX f⟩

end KLOS

end
