module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.OD.Principle
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafODInvertible

set_option maxSynthPendingDepth 3

/-!
# Divisors of meromorphic sections are locally principal (`Div.IsLocPrincipal`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical KLOS.Lsim Stacks.Divisors

universe u

namespace KLOS.ODB

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
  (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]

/-- A divisor which is the divisor of a meromorphic section of an invertible sheaf is locally
principal (in the sense of `Div.IsLocPrincipal`: near each point `D = -div g`). -/
theorem isLocPrincipal_of_ordAt [IsNormal X] {σ : L.presheaf.stalk (genericPoint X)}
    (hσ : σ ≠ 0) {D : Div X} (hD : ∀ y : CodimOne X, ordAt L σ y.1 = D y) : D.IsLocPrincipal := by
  intro x
  obtain ⟨W, hxW, t, ht⟩ := isTrivializedNear_of_isInvertible L x
  have hηW : genericPoint X ∈ W := genericPoint_mem_of_mem hxW
  obtain ⟨a, ha⟩ := (ht (genericPoint X) hηW).2 σ
  have ha0 : a ≠ 0 := by
    rintro rfl
    apply hσ
    rw [← ha]; simp
  refine ⟨W, hxW, a⁻¹, inv_ne_zero ha0, fun Z hZ => ?_⟩
  have hco : IsCoordinateAt L Z.1 σ a :=
    ⟨L.presheaf.germ W Z.1 hZ t, ht Z.1 hZ, by
      rw [toGenericStalk_germ hZ hηW]; exact ha.symm⟩
  have := ordAt_eq hco
  rw [ord_inv ha0, ← hD Z, this]
  ring

end KLOS.ODB

end
