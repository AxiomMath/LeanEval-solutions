module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.External
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.Dim
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.External

set_option maxSynthPendingDepth 3

/-!
# Hodge leaf of book 6.4.8 (6.4.3.4): definitions

Bundled invertible sheaves `Inv X` and the full intersection numbers
`inum (L₁ ⋯ Lₙ) = (L₁ ⋯ Lₙ · X)` (Stacks 0BEP, for `i = 𝟙 X`), together with the families
`fam A M s = (A^s · M^{n-s})` used in the polynomial expansion of book 6.4.3.3.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.P648.Hodge

/-- Invertible sheaves of modules on `X`. -/
abbrev Inv (X : Scheme.{u}) : Type _ :=
  {L : X.Modules // SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L}

variable {X : Scheme.{u}} {k : Type u} [Field k]

theorem Inv.isInvertible (X : Scheme.{u}) (L : Inv X) :
    SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L.1 := L.2

/-- The intersection number `(L₁ ⋯ Lₙ · X)`. -/
def inum (f : X ⟶ Spec (.of k)) [IsProper f] (n : ℕ) (hn : topologicalKrullDim X ≤ n)
    (Ls : Fin n → Inv X) : ℤ :=
  haveI : ∀ j, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (Ls j).1 := fun j => (Ls j).2
  intersectionNumber k f (𝟙 X) n hn (fun j => (Ls j).1)

/-- `(A^s · M^{n-s})`: the first `s` entries are `A`, the rest `M`. -/
def fam (A M : Inv X) (n s : ℕ) : Fin n → Inv X := fun j => if j.val < s then A else M

/-- Curve degree of a bundled sheaf. -/
def cdeg (f : X ⟶ Spec (.of k)) [IsProper f] (L : Inv X) (z : X) : ℤ :=
  haveI : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L.1 := L.2
  cycleDegree k f L.1 z

end KLOS.P648.Hodge

end
