module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.Defs
public import StacksFrontier.AlgebraicGeometry.Divisors.FittingIdeals.Basic

set_option maxSynthPendingDepth 3

/-!
# Definitions used by `cartier_restriction`: `restrLen`, `interCompsI`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.Lift6410.CR

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsProper f]

/-- `length_{𝒪_{X,w}} (𝒪_{X,w} / (I_w + J_w))`: the length of `𝒪_{V(I) ∩ V(J), w}`. -/
def restrLen (I J : X.IdealSheafData) (w : X) : ℕ∞ :=
  Module.length (X.presheaf.stalk w)
    (X.presheaf.stalk w ⧸ (IdealSheafData.stalk I w ⊔ IdealSheafData.stalk J w))

/-- Generic points of the irreducible components of `closure {z} ∩ V(I)`. -/
def interCompsI (I : X.IdealSheafData) (z : X) : Set X :=
  {w | Maximal (fun S : Set X => IsIrreducible S ∧ S ⊆ closure ({z} : Set X) ∩ (I.support : Set X))
    (closure ({w} : Set X))}

/-- `interComps D z` is `interCompsI` for any ideal sheaf with support `tSupp D`. -/
theorem interComps_eq_interCompsI (D : Set (CodimOne X)) (I : X.IdealSheafData)
    (h : (I.support : Set X) = tSupp D) (z : X) : interComps D z = interCompsI I z := by
  ext w; simp only [interComps, interCompsI, h]

end KLOS.Lift6410.CR

end
