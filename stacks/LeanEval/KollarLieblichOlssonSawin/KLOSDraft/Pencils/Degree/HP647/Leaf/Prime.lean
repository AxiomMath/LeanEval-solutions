module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.PairAlg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.PrimeDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.PrimeCore
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.PrimeMult
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.PrimeTop
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Irreducible
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Section16
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Step.Geom
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.RankCore
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.Sweep

set_option maxSynthPendingDepth 3

/-!
# Bertini for a single section of a subspace `V ⊆ L(E)` (book 6.4.7, Step B)

The Bertini input of Step B: for a very ample model `Mo : VeryAmpleModel S E` and a subspace
`V = V_P ⊆ L(E)` of sections vanishing at a finite set `P` of closed points, with the image of
`φ_V` of dimension `≥ 2` (`RatioTrdeg V`), a *general* `t ∈ V` has `div t + E = [y₀]` with `y₀` a
geometrically integral prime divisor (multiplicity one).

Proof plan.  Translate `V ⊆ L κ E` to the linear system `V' ⊆ Γ(X, M)`, `M = Mo.M`, via `Mo.e`
(`LinSys S.g M`, `Stacks.Bertini.globalSections`).
* `V'` is mobile (its base locus is `P`, of codimension `≥ 2`: `E` very ample separates points) with
  `ImageDimGE 2` (from `RatioTrdeg`), so by `Bertini.Step.isGeneral_geometrically_irreducible_locus`
  (`K = AlgebraicClosure k`, `X_K` irreducible as `X` is geometrically irreducible) a general
  member has irreducible preimage in `X_K`; by `Bertini.bertini_16_geomReduced` (`W = I_P`,
  `Z = X`) a general member is geometrically reduced off `P`.  Both are open dense conditions
  (`IsGeneral.and`).
* For such `t`: `Z(t)` has support `closure {y₀}` (irreducible, of codimension one by Krull since `t`
  is a section of an invertible sheaf with `t ≠ 0`; `P` has codimension `≥ 2` so does not matter),
  `ord_{y₀}(t) + E y₀ = 1` by `isReducedMember_iff_charts`/`reduced_quotient_iff`, and the prime
  divisor `closure y₀` (reduced) is geometrically integral since `Z(t)_K` is irreducible and
  generically reduced.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical KLOS.LeanEvalDefs

universe u

namespace KLOS.HP647.Leaf

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)}

/-- For a very ample `E` on a variety of dimension `≥ 2`, the complete system `L(E)` has
`dim φ ≥ 2` (the coordinate functions of the immersion `X ⊂ ℙᴺ` generate `K(X)`, of transcendence
degree `dim X`). -/
theorem ratioTrdeg_top (hX : NPVar X k f) (hdim : 2 ≤ topologicalKrullDim X) (E : Div X) :
    letI := functionFieldAlgebra f
    ∀ (S : KStr X k) (Mo : VeryAmpleModel S E), RatioTrdeg (⊤ : Submodule k (L k E)) :=
  fun S Mo => ratioTrdeg_top' hX hdim E S Mo

/-- **Bertini for one section** of the subspace `V` of sections vanishing on the finite set `P` of
closed points, if the image of `φ_V` has dimension `≥ 2`. -/
theorem gen_prime_of_ratio (hX : NPVar X k f) (hdim : 2 ≤ topologicalKrullDim X) (E : Div X) :
    letI := functionFieldAlgebra f
    ∀ (S : KStr X k) (Mo : VeryAmpleModel S E) (P : Set X) (hPf : P.Finite)
    (hPc : ∀ x ∈ P, IsClosed ({x} : Set X)) (V : Submodule k (L k E))
    (hV : ∀ s : L k E, s ∈ V ↔
      (s : X.functionField) = 0 ∨ ∀ x ∈ P, x ∈ (divisorOf (s : X.functionField) + E).supp)
    (hR : RatioTrdeg V),
    haveI := Mo.toSheafModel.finiteDimensional
    Bertini.IsGeneral (k := k) (V := V)
      (fun t => ∃ y₀ : CodimOne X, divisorOf ((t : L k E) : X.functionField) + E = Div.ofSet {y₀} ∧
        IsGeomIntegralDiv f y₀) := by
  letI := functionFieldAlgebra f
  intro S Mo P hPf hPc V hV hR
  exact gen_prime_core hX hdim E S Mo V hR (bertini_mult_le_one hX E S Mo V hR.2)

end KLOS.HP647.Leaf

end
