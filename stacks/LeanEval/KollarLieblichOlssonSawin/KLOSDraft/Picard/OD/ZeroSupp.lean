module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.OD.Calculus
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassOfSection

set_option maxSynthPendingDepth 3

/-!
# Support of the zero scheme of a section = zero set
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical KLOS.Lsim Opposite

universe u

namespace KLOS.ODB

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
  (M : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]

/-- The support of the zero scheme of a nonzero global section is its zero set. -/
theorem zeroSchemeOfSection_support_eq_zeroSetOf_of_ne_zero {t : Γ(M, ⊤)} (ht : t ≠ 0) :
    ((Stacks.Chow.zeroSchemeOfSection X M t).support : Set X) = zeroSetOf M t := by
  haveI hinv : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M := inferInstance
  have hev : (Stacks.SheafOfModules.sectionsOfTop M t).eval (op ⊤) = t := by
    show M.val.presheaf.map (homOfLE (show (⊤ : X.Opens) ≤ ⊤ from le_top)).op t = t
    rw [show (homOfLE (show (⊤ : X.Opens) ≤ ⊤ from le_top)) = 𝟙 _ from Subsingleton.elim _ _]
    simp
    rfl
  have hs' : (Stacks.SheafOfModules.sectionsOfTop M t).eval (op ⊤) ≠ 0 := by
    rw [hev]; exact ht
  have h1 := nonvanishingLocus_eq_compl_supportSet_zeroScheme M
    (Stacks.SheafOfModules.sectionsOfTop M t) hs'
  have h3 : Stacks.SheafOfModules.nonvanishingLocus (X := X.toRingedSpace) M
      (Stacks.SheafOfModules.sectionsOfTop M t) = Stacks.Ample.nonvanishingLocus M t :=
    Stacks.AmpleBridge.nonvanishingLocus_sectionsOfTop _ t
  rw [h3, hev] at h1
  unfold zeroSetOf
  rw [h1, compl_compl]
  rfl

/-- The support of the zero scheme of a section with nonzero generic value is its zero set. -/
theorem zeroSchemeOfSection_support_eq_zeroSetOf {t : Γ(M, ⊤)} (ht : genVal M t ≠ 0) :
    ((Stacks.Chow.zeroSchemeOfSection X M t).support : Set X) = zeroSetOf M t :=
  zeroSchemeOfSection_support_eq_zeroSetOf_of_ne_zero M (fun h0 => ht (by
    rw [h0]; simp [genVal]))

end KLOS.ODB

end
