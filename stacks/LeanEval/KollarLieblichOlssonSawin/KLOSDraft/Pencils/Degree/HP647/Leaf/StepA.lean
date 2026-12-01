module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Pairs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Setup
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.StepAFibreDiv
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.LeafProofs.StepABasic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.LeafProofs.ConstField
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.StepALocal

set_option maxSynthPendingDepth 3

/-!
# Step A of book 6.4.7: the pencil spanned by a pair

For an `IsPair k E s t` (independent, mobile, `k(t/s)` algebraically closed in `K(X)`) the field
`F = k(t/s)` is a pencil field whose t-pencil lies in `HP f H` (`E ~ m H`).  The pieces:

* `pairField_trdeg`: `trdeg_k k(t/s) = 1` (`t/s` is transcendental: `k` is algebraically closed in
  `K(X)` and `s, t` are independent);
* `pBase_pairField`: the base locus of `F` is `Z(s) ∩ Z(t)`;
* `fibreDiv_pairField`: for a vertical prime divisor `y`, the fibre divisor of `F` through `y` is
  `div P(t, s) + (deg P) E` for the irreducible binary form `P` of the place of `k(t/s)` below `y`;
  it is `ℚ`-Cartier (a divisor of the invertible sheaf `𝒪(deg P · E)` off the base locus, and
  `Z(s) ∩ Z(t)`-local principal at the base locus) and linearly equivalent to `(deg P) E ~
  (deg P · m) H`, hence linearly similar to `H`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.HP647.Leaf

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

section
variable [IsIntegral X] [IsLocallyNoetherian X] [IsProper f]

theorem pairField_trdeg (hX : NPVar X k f) (E : Div X) (s t : X.functionField)
    (hst : letI := functionFieldAlgebra f; IsPair k E s t) :
    letI := functionFieldAlgebra f
    PencilField.IsPencil f (pairField (k := k) s t) := by
  letI := functionFieldAlgebra f
  exact KLOS.StepA.trdeg_adjoin_simple
    (KLOS.StepA.transcendental_div (fun a ha => hX.algClosed a ha) hst.li)

theorem pBase_pairField (hX : NPVar X k f) (E : Div X) (s t : X.functionField)
    (hst : letI := functionFieldAlgebra f; IsPair k E s t) :
    letI := functionFieldAlgebra f
    pBase f (pairField (k := k) s t) = pairBase E s t := by
  letI := functionFieldAlgebra f
  haveI := isNormal_of_isNormalScheme hX.normal
  have hκ := KLOS.Pdeg.isConstantField_of_npVar' hX
  exact Set.Subset.antisymm (pencilBase_subset_pairBase hκ (fun a ha => hX.algClosed a ha) hst)
    (pairBase_subset_pencilBase hκ (fun a ha => hX.algClosed a ha) hst)

theorem fibreDiv_pairField (hX : NPVar X k f) (H E : Div X) (m : ℕ) (hm : 1 ≤ m)
    (hE : LinEquiv X E (m • H)) (hEq : IsQCartier E) (s t : X.functionField)
    (hst : letI := functionFieldAlgebra f; IsPair k E s t) :
    letI := functionFieldAlgebra f
    ∀ y, pVertical f (pairField (k := k) s t) y →
      IsQCartier (fibreDiv (pairField (k := k) s t) y) ∧
        LinSimilar (fibreDiv (pairField (k := k) s t) y) H :=
  fibreDiv_pairField_aux hX H E m hm hE hEq s t hst (pairField_trdeg hX E s t hst)

/-- **Step A** (assembly). -/
theorem pairPencil_mem_HP' (hX : NPVar X k f) (H E : Div X) (m : ℕ) (hm : 1 ≤ m)
    (hE : LinEquiv X E (m • H)) (hEq : IsQCartier E) (s t : X.functionField)
    (hst : letI := functionFieldAlgebra f; IsPair k E s t) :
    letI := functionFieldAlgebra f
    algTPencil (pairField (k := k) s t) ∈ HP f H ∧ PencilField.IsPencil f (pairField (k := k) s t) ∧
      pBase f (pairField (k := k) s t) = pairBase E s t := by
  letI := functionFieldAlgebra f
  refine ⟨⟨pairField (k := k) s t, pairField_trdeg hX E s t hst, hst.relClosed, rfl,
    fun y hy => fibreDiv_pairField hX H E m hm hE hEq s t hst y hy⟩,
    pairField_trdeg hX E s t hst, pBase_pairField hX E s t hst⟩

end

end KLOS.HP647.Leaf

end
