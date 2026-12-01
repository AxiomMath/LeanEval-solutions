module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.SquareInput
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.KernelClosedAux

set_option maxSynthPendingDepth 3

/-!
# `K(N)` is the set of rational points of a closed subset of `A` (C-b.1)

The locus of points `z ∈ A` over which `Λ(N) = m^*N ⊗ p₁^*N⁻¹ ⊗ p₂^*N⁻¹` is trivial on the fibre
`A × {z}` is closed (seesaw closedness, `KLOS.AV.Seesaw.isClosed_kernelLocus`); at a rational
point `x` the fibre class is `[t_x^*N] - [N]`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.AV

variable {L : Type u} [Field L]

variable (A : Ob L) [GrpObj A] [IsCommMonObj A] [IsAbelianVariety L A]

/-- The class of `Λ(N)` restricted to `A × {x}` for a rational point `x` is `[t_x^*N] - [N]`. -/
theorem lam_face (N : LineBundle A) (x : 𝟙_ (Ob L) ⟶ A) :
    KLOS.AV.Poincare.lam N.M N.inv
        (CartesianMonoidalCategory.lift (𝟙 A) (CartesianMonoidalCategory.toUnit A ≫ x)) =
      N.pbClass (translation A x) - N.cls := by
  have c : N.pbClass (CartesianMonoidalCategory.toUnit A ≫ x) = 0 := N.pbClass_const x
  unfold KLOS.AV.Poincare.lam
  have e : CartesianMonoidalCategory.lift (𝟙 A) (CartesianMonoidalCategory.toUnit A ≫ x) ≫
      (CartesianMonoidalCategory.fst A A * CartesianMonoidalCategory.snd A A) =
      translation A x := by
    simp [MonObj.comp_mul, translation]
  have p : ∀ f : A ⟶ A, KLOS.AV.Poincare.pc N.M N.inv f = N.pbClass f := fun f => rfl
  simp only [p, e, CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd, c,
    LineBundle.pbClass_id, sub_zero]

theorem exists_isClosed_translation_invariant [IsAlgClosed L] (N : LineBundle A) :
    ∃ T : Set A.left, IsClosed T ∧ ∀ x : 𝟙_ (Ob L) ⟶ A,
      N.pbClass (translation A x) = N.cls ↔ Set.range x.left ⊆ T := by
  obtain ⟨Λ, hΛ, hΛc⟩ := KLOS.AV.Poincare.exists_lambda N.M N.inv
  haveI : IsLocallyNoetherian A.left := LocallyOfFiniteType.isLocallyNoetherian A.hom
  refine ⟨Seesaw.kernelLocus A.hom A.hom Λ, Seesaw.isClosed_kernelLocus A.hom A.hom Λ hΛ,
    fun x => ?_⟩
  obtain ⟨p₀⟩ : Nonempty (Spec (.of L)) := inferInstance
  have hr : Set.range x.left ⊆ Seesaw.kernelLocus A.hom A.hom Λ ↔
      x.left p₀ ∈ Seesaw.kernelLocus A.hom A.hom Λ := by
    constructor
    · intro h; exact h ⟨p₀, rfl⟩
    · rintro h _ ⟨p, rfl⟩
      have : p = p₀ := Subsingleton.elim (α := Spec (.of L)) p p₀
      rwa [this]
  rw [hr, Seesaw.mem_kernelLocus_iff A.hom A.hom Λ x.left (Over.w x) p₀]
  set φ : A ⟶ A ⊗ A :=
    CartesianMonoidalCategory.lift (𝟙 A) (CartesianMonoidalCategory.toUnit A ≫ x) with hφ
  have hface : Seesaw.face A.hom A.hom x.left (Over.w x) = φ.left := rfl
  rw [hface]
  have h1 := Stacks.SheafOfModules.pullbackPicardClass_eq_zero_iff φ.left Λ hΛ
  rw [hΛc φ, hφ, lam_face A N x, sub_eq_zero] at h1
  rw [h1]
  rfl

end KLOS.AV

end
