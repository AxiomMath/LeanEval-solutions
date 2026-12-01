module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.ComplementRho
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.Seesaw.Over
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.KernelClosed

set_option maxSynthPendingDepth 3

/-!
# C1, step 2: `Z = {x : ρ x = 0}` is the set of rational points of a closed subset

Seesaw closedness on `B × A` for `Λ = f^*N ⊗ (p₁ ≫ i)^*N⁻¹`, `f = (p₁ ≫ i) * p₂`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.AV.Complement

open KLOS.AV

variable {L : Type u} [Field L] [IsAlgClosed L] {A B : Ob L} [GrpObj A] [IsCommMonObj A]
  [IsAbelianVariety L A] [GrpObj B] [IsAbelianVariety L B]

theorem exists_isClosed_rho_eq_zero (i : B ⟶ A) [IsMonHom i] (N : LineBundle A) :
    ∃ T : Set A.left, IsClosed T ∧ ∀ x : 𝟙_ (Ob L) ⟶ A, rho i N x = 0 ↔ Set.range x.left ⊆ T := by
  open CartesianMonoidalCategory in
  obtain ⟨Λ, hΛ⟩ := exists_lineBundle_sub N ((fst B A ≫ i) * snd B A) (fst B A ≫ i)
  haveI : IsLocallyNoetherian A.left := LocallyOfFiniteType.isLocallyNoetherian A.hom
  haveI : IsProper B.hom := (inferInstance : IsAbelianVariety L B).toIsProperVariety.toIsProper
  haveI : GeometricallyIntegral B.hom := (inferInstance : IsAbelianVariety L B).toGeometricallyIntegral
  refine ⟨Seesaw.kernelLocus B.hom A.hom Λ.M,
    Seesaw.isClosed_kernelLocus B.hom A.hom Λ.M Λ.inv, fun x => ?_⟩
  obtain ⟨p₀⟩ : Nonempty (Spec (.of L)) := inferInstance
  have hr : Set.range x.left ⊆ Seesaw.kernelLocus B.hom A.hom Λ.M ↔
      x.left p₀ ∈ Seesaw.kernelLocus B.hom A.hom Λ.M := by
    constructor
    · intro h; exact h ⟨p₀, rfl⟩
    · rintro h _ ⟨p, rfl⟩
      have : p = p₀ := Subsingleton.elim (α := Spec (.of L)) p p₀
      rwa [this]
  rw [hr, Seesaw.mem_kernelLocus_iff B.hom A.hom Λ.M x.left (Over.w x) p₀]
  set φ : B ⟶ B ⊗ A :=
    CartesianMonoidalCategory.lift (𝟙 B) (CartesianMonoidalCategory.toUnit B ≫ x) with hφ
  have hface : Seesaw.face B.hom A.hom x.left (Over.w x) = φ.left := rfl
  rw [hface]
  have h1 := Stacks.SheafOfModules.pullbackPicardClass_eq_zero_iff φ.left Λ.M Λ.inv
  have h2 : Λ.pbClass φ = rho i N x := by
    rw [hΛ φ]
    unfold rho P
    have e1 : φ ≫ ((fst B A ≫ i) * snd B A) = i ≫ translation A x := by
      simp [hφ, MonObj.comp_mul, translation]
    have e2 : φ ≫ fst B A ≫ i = i := by simp [hφ]
    rw [e1, e2]
  have h3 : Stacks.SheafOfModules.pullbackPicardClass φ.left Λ.M Λ.inv = rho i N x := h2
  rw [h3] at h1
  exact h1

theorem exists_isRatSubgroup_rho (i : B ⟶ A) [IsMonHom i] (N : LineBundle A) :
    ∃ T : Set A.left, Poincare.IsRatSubgroup A T ∧
      ∀ x : 𝟙_ (Ob L) ⟶ A, rho i N x = 0 ↔ Set.range x.left ⊆ T := by
  obtain ⟨T, hT, hTx⟩ := exists_isClosed_rho_eq_zero i N
  exact ⟨T, ⟨hT, (hTx 1).1 (rho_one i N),
    fun x y hx hy => (hTx _).1 (by rw [rho_mul, (hTx x).2 hx, (hTx y).2 hy, add_zero]),
    fun x hx => (hTx _).1 (by rw [rho_inv, (hTx x).2 hx, neg_zero])⟩, hTx⟩

end KLOS.AV.Complement

end
