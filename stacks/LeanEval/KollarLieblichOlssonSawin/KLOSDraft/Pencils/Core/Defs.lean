module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Defs

set_option maxSynthPendingDepth 3

/-!
# Notation for the cluster P-core

Wrappers that fix the `k`-algebra structure of `K(X)` coming from `f : X ⟶ Spec k`
(`functionFieldAlgebra f`), so that the node statements of this cluster need no `letI`.

* `PencilField f`: subfields `F` with `k ⊂ F ⊂ K(X)`.
* `PencilField.IsPencil f F`: `trdeg_k F = 1` (the function field of an algebraic pencil).
* `IsRelClosed F`: `F` is algebraically closed in `K(X)` (non-composite pencil, book 6.1.7/6.1.10).
* `pRing`, `pVertical`, `pFibre`, `pBase`, `pTPencil`: the valuation-theoretic data of
  `Pencils/Defs.lean` for `F : PencilField f`.
* `pComponents f F y`: the vertical codimension-one points over the same place as `y`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

section Wrappers

variable {X : Scheme.{u}} [IsIntegral X] {k : Type u} [Field k]

/-- Subfields `k ⊂ F ⊂ K(X)`, with the `k`-structure induced by `f`. -/
abbrev PencilField (f : X ⟶ Spec (.of k)) : Type u :=
  @IntermediateField k X.functionField _ _ (functionFieldAlgebra f)

/-- `trdeg_k F = 1`: `F` is the function field of an algebraic pencil (book 6.1.7). -/
def PencilField.IsPencil (f : X ⟶ Spec (.of k)) (F : PencilField f) : Prop :=
  letI := functionFieldAlgebra f
  Algebra.trdeg k F = 1

/-- `F` is algebraically closed in `K(X)`: the pencil is non-composite. -/
def PencilField.IsRelClosed (f : X ⟶ Spec (.of k)) (F : PencilField f) : Prop :=
  letI := functionFieldAlgebra f
  ∀ a : X.functionField, IsAlgebraic F a → a ∈ F

/-- `F ∩ 𝒪_{X,x}`. -/
abbrev pRing (f : X ⟶ Spec (.of k)) (F : PencilField f) (x : X) : Subring X.functionField :=
  @pencilRing X _ k _ (functionFieldAlgebra f) F x

/-- `F ⊄ 𝒪_{X,y}`. -/
abbrev pVertical (f : X ⟶ Spec (.of k)) (F : PencilField f) (y : CodimOne X) : Prop :=
  @IsVertical X _ k _ (functionFieldAlgebra f) F y

/-- The closed fibre through the vertical divisor `y`. -/
abbrev pFibre (f : X ⟶ Spec (.of k)) (F : PencilField f) (y : CodimOne X) : Set X :=
  @pencilFibre X _ k _ (functionFieldAlgebra f) F y

/-- The base locus. -/
abbrev pBase (f : X ⟶ Spec (.of k)) (F : PencilField f) : Set X :=
  @pencilBase X _ k _ (functionFieldAlgebra f) F

/-- The t-pencil `|D|_t`. -/
abbrev pTPencil (f : X ⟶ Spec (.of k)) (F : PencilField f) : Set (Set (CodimOne X)) :=
  @algTPencil X _ k _ (functionFieldAlgebra f) F

/-- Vertical codimension-one points over the same place of `F` as `y`. -/
def pComponents (f : X ⟶ Spec (.of k)) (F : PencilField f) (y : CodimOne X) :
    Set (CodimOne X) :=
  {y' | pVertical f F y' ∧ pRing f F y'.1 = pRing f F y.1}

theorem isAlgTPencil_iff {f : X ⟶ Spec (.of k)} (𝒟 : Set (Set (CodimOne X))) :
    IsAlgTPencil f 𝒟 ↔ ∃ F : PencilField f, F.IsPencil f ∧ 𝒟 = pTPencil f F :=
  Iff.rfl

end Wrappers

end KLOS

end
