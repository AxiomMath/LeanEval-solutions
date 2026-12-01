module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.QuasiSection
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.InverseIsogeny

set_option maxSynthPendingDepth 3

/-!
# Quasi-sections of surjective homomorphisms of abelian varieties (corollary of Poincaré C1)

`exists_quasi_section`: for a surjective homomorphism `f : J ⟶ B` of abelian varieties over an
algebraically closed field of characteristic `0` there are `g : B ⟶ J` and `n > 0` with
`g ≫ f = [n]`.  Proof: `exists_quasiSection` (from C1) gives an abelian subvariety `c' : C' ↪ J`
with `c' ≫ f` an isogeny; `exists_inverse_isogeny` gives `ψ` with `(c' ≫ f) ≫ ψ = [d]`; then
`g = ψ ≫ c'` and `g ≫ f = [d]` after cancelling the epimorphism `c' ≫ f`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry MonObj

universe u

namespace KLOS.AV

variable {L : Type u} [Field L]

/-- **Quasi-section** of a surjective homomorphism of abelian varieties: `f ∘ g = [n]`. -/
theorem exists_quasi_section [IsAlgClosed L] [CharZero L] {J B : Ob L} [GrpObj J] [GrpObj B]
    [IsAbelianVariety L J] [IsAbelianVariety L B] (f : J ⟶ B) [IsMonHom f]
    (hs : Function.Surjective f.left) :
    ∃ (g : B ⟶ J) (_ : IsMonHom g) (n : ℕ), 0 < n ∧ g ≫ f = mulN B n := by
  haveI : IsProper J.hom := (inferInstance : IsAbelianVariety L J).toIsProperVariety.toIsProper
  haveI : GeometricallyIntegral J.hom := (inferInstance : IsAbelianVariety L J).toGeometricallyIntegral
  haveI : IsCommMonObj J := isCommMonObj_of_isProper_of_geometricallyIntegral J
  haveI : IsProper B.hom := (inferInstance : IsAbelianVariety L B).toIsProperVariety.toIsProper
  haveI : GeometricallyIntegral B.hom := (inferInstance : IsAbelianVariety L B).toGeometricallyIntegral
  haveI : IsCommMonObj B := isCommMonObj_of_isProper_of_geometricallyIntegral B
  obtain ⟨C', _, hC', c', _, hφ⟩ := exists_quasiSection f hs
  haveI := hφ
  haveI : IsProper C'.hom := hC'.toIsProperVariety.toIsProper
  haveI : GeometricallyIntegral C'.hom := hC'.toGeometricallyIntegral
  haveI : IsCommMonObj C' := isCommMonObj_of_isProper_of_geometricallyIntegral C'
  obtain ⟨d, hd, ψ, hψ, hψφ⟩ := exists_inverse_isogeny (c' ≫ f)
  refine ⟨ψ ≫ c', inferInstance, d, Nat.pos_of_ne_zero hd, ?_⟩
  set φ := c' ≫ f with hφdef
  have h1 : φ ≫ ψ ≫ φ = φ ≫ mulN B d := by
    rw [← Category.assoc, hψφ, mulN, mulN, GrpObj.zpow_comp, GrpObj.comp_zpow, Category.comp_id,
      Category.id_comp]
  haveI : IsReduced B.left := inferInstance
  haveI : IsDominant φ.left := ⟨(IsIsogeny.surjective (φ := φ)).denseRange⟩
  have h2 : ψ ≫ φ = mulN B d := by
    refine Over.OverMorphism.ext ?_
    exact ext_of_isDominant_of_isSeparated B.hom (by rw [Over.w, Over.w]) φ.left
      (by simpa using congrArg Over.Hom.left h1)
  rw [Category.assoc, ← h2]

end KLOS.AV

end
