module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.SectionOrd
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.HyperplaneVal

set_option maxSynthPendingDepth 3

/-!
# `ordAt` of a section with respect to a non-vanishing section
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical KLOS.Lsim

universe u

namespace KLOS.Ji.V2

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {L : X.Modules}
  [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]

/-- `ordAt` of a section vanishes at a point where the section does not vanish. -/
theorem ordAt_genVal_eq_zero {t : Γ(L, ⊤)} {i : X} (hnv : i ∉ zeroSetOf L t) :
    ordAt L (genVal L t) i = 0 := by
  obtain ⟨a, ha⟩ := exists_coordinate_genVal t i
  have hu : IsUnit a := by
    by_contra hna
    exact hnv ((mem_zeroSetOf_iff_of_coordinate ha).mpr hna)
  rw [ordAt_eq ha]
  exact ord_eq_zero_of_isUnitAt
    ((isUnitAt_algebraMap_iff hu.ne_zero).mpr hu)

/-- If `σ' = r • σ` generically and `σ'` does not vanish at the codimension-one point `i`,
then `ordAt σ i = - ord_i r`. -/
theorem ordAt_genVal_eq_neg_ord {t t' : Γ(L, ⊤)} {r : X.functionField}
    (hr : genVal L t' = r • genVal L t) (ht : genVal L t ≠ 0) {i : X}
    (hnv : i ∉ zeroSetOf L t') :
    ordAt L (genVal L t) i = - X.ord r i := by
  have h0 := ordAt_genVal_eq_zero hnv
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact genVal_ne_zero_of_notMem_zeroSetOf hnv (by rw [hr, zero_smul])
  rw [hr, ordAt_smul hr0 ht] at h0
  omega

end KLOS.Ji.V2

end
