module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.ReducedSub
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.SubGrpObj

set_option maxSynthPendingDepth 3

/-!
# An abelian subvariety from a maximal irreducible closed subset through `0`

If `C ⊆ T ⊆ A` is an irreducible closed subset through `0`, maximal among irreducible subsets of
`T`, where `T` is a closed subset whose rational points form a subgroup, then the reduced
subscheme on `C` is a closed subgroup scheme of `A`, hence an abelian variety.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.AV.Poincare

variable {L : Type u} [Field L] [IsAlgClosed L] {A : Ob L} [GrpObj A] [IsCommMonObj A]
  [IsAbelianVariety L A] {T C : Set A.left}

theorem exists_abelianSubvariety_of_maxIrr (hT : IsRatSubgroup A T) (hC : MaxIrr A T C)
    (hne : ∃ c ∈ C, c ≠ ratPt A 1) :
    ∃ (Y : Ob L) (_ : GrpObj Y) (_ : IsCommMonObj Y) (_ : IsAbelianVariety L Y) (j : Y ⟶ A)
      (_ : IsMonHom j), IsClosedImmersion j.left ∧ Nontrivial Y.left ∧ Set.range j.left ⊆ T := by
  set Y := redSub C hC.isClosed with hY
  set j := redSubι C hC.isClosed with hj
  obtain ⟨zY, hzY⟩ := exists_zero hC
  obtain ⟨ψ, hψ⟩ := exists_div hT hC
  haveI : Mono j.left := inferInstanceAs (Mono (redIdeal A C hC.isClosed).subschemeι)
  haveI : Mono j := Over.mono_of_mono_left j
  have hone : ∀ X : Ob L, ∃ c : X ⟶ Y, c ≫ j = 1 := fun X =>
    ⟨toUnit X ≫ zY, by rw [Category.assoc, hzY]; simp⟩
  have hdiv : ∀ (X : Ob L) (a b : X ⟶ Y), ∃ c : X ⟶ Y, c ≫ j = (a ≫ j) * (b ≫ j)⁻¹ :=
    fun X a b => ⟨lift a b ≫ ψ, by
      rw [Category.assoc, hψ]; simp only [MonObj.comp_mul, GrpObj.comp_inv, Category.assoc]
      rw [lift_fst_assoc, lift_snd_assoc]⟩
  have hinv : ∀ (X : Ob L) (a : X ⟶ Y), ∃ c : X ⟶ Y, c ≫ j = (a ≫ j)⁻¹ := fun X a => by
    obtain ⟨c, hc⟩ := hdiv X (toUnit X ≫ zY) a
    exact ⟨c, by rw [hc, Category.assoc, hzY]; simp⟩
  have hmul : ∀ (X : Ob L) (a b : X ⟶ Y), ∃ c : X ⟶ Y, c ≫ j = (a ≫ j) * (b ≫ j) := by
    intro X a b
    obtain ⟨b', hb'⟩ := hinv X b
    obtain ⟨c, hc⟩ := hdiv X a b'
    exact ⟨c, by rw [hc, hb']; simp⟩
  obtain ⟨hgrp, hmon⟩ := exists_grpObj_isMonHom j hmul hone hinv
  letI := hgrp
  haveI := hmon
  haveI hcomm : IsCommMonObj Y := ⟨by
    rw [← cancel_mono j, Category.assoc, IsMonHom.mul_hom, ← Category.assoc,
      ← BraidedCategory.braiding_naturality, Category.assoc, IsCommMonObj.mul_comm]⟩
  haveI hav : IsAbelianVariety L Y :=
    { toIsProperVariety := isProperVariety_redSub hC.isClosed hC.isIrreducible
      toGeometricallyIntegral := geometricallyIntegral_redSub hC.isClosed hC.isIrreducible }
  refine ⟨Y, hgrp, hcomm, hav, j, hmon, inferInstanceAs (IsClosedImmersion
    (redIdeal A C hC.isClosed).subschemeι), ?_, ?_⟩
  · obtain ⟨c, hc, hne'⟩ := hne
    rw [← range_redSubι C hC.isClosed] at hc
    have h0 := hC.zero_mem
    rw [← range_redSubι C hC.isClosed] at h0
    obtain ⟨z1, rfl⟩ := hc
    obtain ⟨z2, hz2⟩ := h0
    exact ⟨⟨z1, z2, fun h => hne' (by rw [← hz2, h])⟩⟩
  · rw [range_redSubι]
    exact hC.subset

end KLOS.AV.Poincare

end
