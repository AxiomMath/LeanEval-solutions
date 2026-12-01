module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.ODSection
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.OD.WeilFrame
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.OD.ZeroSupp
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.OD.Calculus

set_option maxSynthPendingDepth 3

/-!
# Sections with prescribed divisor: support and stalk lengths of the zero scheme

Helper lemmas for `exists_fibre_sections` (book 6.4.12): for a section `t` of an invertible sheaf
with `ordAt = E`, the zero scheme has support `Supp E` and the stalk at a codimension-one point
`y` has colength `E y`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical KLOS.Lsim

universe u

namespace KLOS.Lift6410.FSB

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
  (M : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]

/-- The colength of the stalk of the zero scheme of a section at a codimension-one point is the
order of vanishing. -/
theorem length_zeroScheme_stalk (t : Γ(M, ⊤)) (ht : genVal M t ≠ 0) (y : CodimOne X) :
    Module.length (X.presheaf.stalk y.1) (X.presheaf.stalk y.1 ⧸
      IdealSheafData.stalk (Stacks.Chow.zeroSchemeOfSection X M t) y.1) =
      ((ordAt M (genVal M t) y.1).toNat : ℕ∞) := by
  obtain ⟨a, hspan, ha0, hao⟩ := KLOS.ODB.exists_stalk_zeroScheme_eq_span M t ht y.1
  have ha : a ≠ 0 := fun h => ha0 (by simp [h])
  obtain ⟨n, hn, hn'⟩ := ord_algebraMap_stalk y.2 ha
  rw [hspan]
  have h1 : Module.length (X.presheaf.stalk y.1) (X.presheaf.stalk y.1 ⧸ Ideal.span {a}) = n := by
    rw [← hn]; rfl
  have h2 := hao y (subset_closure rfl)
  rw [hn'] at h2
  rw [h1, ← h2]
  simp

/-- A locally principal effective divisor is the divisor of a section of an invertible sheaf; the
zero scheme of the section has support `Supp E` and colength `E y` at each `y`. -/
theorem exists_section_of_locPrincipal [IsNormal X] {E : Div X} (hE : E.IsLocPrincipal)
    (h0 : 0 ≤ E) :
    ∃ (N : InvMod X) (t : Γ(N.M, ⊤)),
      ((Stacks.Chow.zeroSchemeOfSection X N.M t).support : Set X) = Div.supp E ∧
      ∀ y : CodimOne X, Module.length (X.presheaf.stalk y.1) (X.presheaf.stalk y.1 ⧸
        IdealSheafData.stalk (Stacks.Chow.zeroSchemeOfSection X N.M t) y.1) = ((E y).toNat : ℕ∞) := by
  haveI := OD_isInvertibleModule hE
  obtain ⟨t, ht, hord⟩ := KLOS.Lift6410.ODS.exists_section_OD hE h0
  refine ⟨⟨OD E⟩, t, ?_, fun y => ?_⟩
  · rw [KLOS.ODB.zeroSchemeOfSection_support_eq_zeroSetOf _ ht, KLOS.ODB.zeroSetOf_eq_supp ht hord]
  · rw [length_zeroScheme_stalk _ t ht y, hord y]

end KLOS.Lift6410.FSB

end
