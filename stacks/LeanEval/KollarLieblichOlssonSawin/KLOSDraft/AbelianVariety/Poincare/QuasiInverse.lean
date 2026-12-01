module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.InverseIsogeny
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Isogeny
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Hom

set_option maxSynthPendingDepth 3

/-!
# Two-sided quasi-inverse of an isogeny (AV-B B4, both sides)

`InverseIsogeny` gives `ψ` with `φ ≫ ψ = [n]`; since `B` is reduced and separated and `φ` is
surjective, `ψ ≫ φ = [n]` follows from `φ ≫ ψ ≫ φ = [n] ≫ φ = φ ≫ [n]`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry MonObj

universe u

namespace KLOS.AV

variable {L : Type u} [Field L]

theorem exists_quasiInverse_of_charZero [CharZero L] {A B : Ob L} [GrpObj A] [GrpObj B]
    [IsAbelianVariety L A] [IsAbelianVariety L B] (φ : A ⟶ B) [IsIsogeny φ] :
    ∃ (ψ : B ⟶ A) (_ : IsMonHom ψ) (n : ℤ), n ≠ 0 ∧ φ ≫ ψ = mulN A n ∧ ψ ≫ φ = mulN B n := by
  haveI : IsProper A.hom := (inferInstance : IsAbelianVariety L A).toIsProperVariety.toIsProper
  haveI : GeometricallyIntegral A.hom := (inferInstance : IsAbelianVariety L A).toGeometricallyIntegral
  haveI : IsCommMonObj A := isCommMonObj_of_isProper_of_geometricallyIntegral A
  haveI : IsProper B.hom := (inferInstance : IsAbelianVariety L B).toIsProperVariety.toIsProper
  haveI : GeometricallyIntegral B.hom := (inferInstance : IsAbelianVariety L B).toGeometricallyIntegral
  haveI : IsCommMonObj B := isCommMonObj_of_isProper_of_geometricallyIntegral B
  obtain ⟨d, hd, ψ, hψ, h⟩ := exists_inverse_isogeny φ
  refine ⟨ψ, hψ, d, by exact_mod_cast hd, h, ?_⟩
  haveI := IsIsogeny.toIsMonHom (φ := φ)
  have hcomm : φ ≫ mulN B (d : ℤ) = mulN A (d : ℤ) ≫ φ := by
    have h1 := AbHom.zsmul_toHom (d : ℤ) (AbHom.mk' φ)
    have h2 := congrArg AbHom.toHom (AbHom.mulHom_comp (d : ℤ) (AbHom.mk' φ))
    rw [AbHom.toHom_comp, toHom_mulHom] at h2
    exact h1.symm.trans h2.symm
  have h3 : φ ≫ (ψ ≫ φ) = φ ≫ mulN B (d : ℤ) := by
    rw [← Category.assoc, h, hcomm]
  apply Over.OverMorphism.ext
  haveI : IsReduced B.left := inferInstance
  haveI : IsSeparated B.hom := inferInstance
  haveI : Surjective φ.left := ⟨IsIsogeny.surjective⟩
  exact ext_of_isDominant_of_isSeparated B.hom (by simp) φ.left
    (by simpa using congrArg Over.Hom.left h3)

end KLOS.AV
end
