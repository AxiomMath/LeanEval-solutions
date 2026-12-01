module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.PairAlg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.Sweep

set_option maxSynthPendingDepth 3

/-!
# Definitions for Bertini for a single section (book 6.4.7, Step B)

`ratioField V`, and `RatioTrdeg V`: the image of `φ_V` has dimension `≥ 2` **and** `V` is mobile
(no codimension-one point of `X` lies in the base locus of `V`).  Mobility is part of the hypothesis
because it is not automatic for `V = V_p` (e.g. `p` a closed point of degree 2 on a line of a del Pezzo
surface of degree 4, `E = -K`: every section vanishing at `p` vanishes on the line).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical KLOS.LeanEvalDefs

universe u

namespace KLOS.HP647.Leaf

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  [Algebra k X.functionField] {E : Div X}

/-- The field generated over `k` by the ratios `a / b` of elements of a subspace `V ⊆ L(E)`
(the function field of the image of the rational map `φ_V : X ⇢ ℙ(V^∨)`). -/
def ratioField (V : Submodule k (L k E)) : IntermediateField k X.functionField :=
  IntermediateField.adjoin k {x | ∃ a ∈ V, ∃ b ∈ V, (b : X.functionField) ≠ 0 ∧
    x = (a : X.functionField) / (b : X.functionField)}

/-- `V ⊆ L(E)` is mobile: no prime divisor lies in the base locus of `V`. -/
def IsMobileSub (V : Submodule k (L k E)) : Prop :=
  ∀ y : CodimOne X, ∃ s ∈ V, (s : X.functionField) ≠ 0 ∧
    y.1 ∉ (divisorOf (s : X.functionField) + E).supp

/-- The image of `φ_V` has dimension `≥ 2` (`= ImageDimGE 2` of `Bertini/Defs.lean`, in terms of
the function field) and `V` is mobile (no fixed component): needed for Bertini irreducibility
10.1.15 for `V`.  For `V = V_p ⊆ L(E)` this holds for `E` sufficiently ample, but **not** for every
very ample `E` (e.g. `X` the quadric cone, `E` the hyperplane class, `p` the vertex: `V_p` projects
`X` onto a conic; or `p` a closed point of degree 2 on a line in `X`: `V_p` has a fixed component). -/
def RatioTrdeg (V : Submodule k (L k E)) : Prop :=
  2 ≤ Algebra.trdeg k (ratioField V) ∧ IsMobileSub V

end KLOS.HP647.Leaf

end
