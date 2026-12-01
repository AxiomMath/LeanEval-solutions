module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceIrrDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceIrrCodimJi

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Leaf C(A): the geometrically reducible locus has codimension `≥ 2`

On the complete linear system `V = Γ(S, ι^* A^{m₁})` (all sections: the pencil is `σ + uτ` with `σ`
a fixed section and `τ` general in the *whole* of `V`; no base points are prescribed in advance),
let `R ⊆ V ⊗ k̄ ≅ k̄^r` be the set of sections `s` whose zero set on `S_{k̄}` is not irreducible
(`bcRed`).  The claim is `dim R ≤ r − 2` (codimension `≥ 2` of `ℙ(R)` in `ℙ(V)`) for `m₁ ≫ 0`,
uniformly in the family of general surfaces `S = S_{s'}` (`SurfUniform`).

Counting: for `Z(s) = D₁ + D₂` with `D₁, D₂` nonzero effective Weil divisors, `codim ≈ D₁·D₂ −
(irregularity corrections) ≥ m₁·min(D·A)/2` by Hodge index and Riemann–Roch; e.g. on `ℙ²` reducible
degree-`d` curves have codimension `d − 1`; on `ℙ¹×ℙ¹` for the class `(m,m)` codimension `≥ m`.
(True only for `m₁` large: on `ℙ¹×ℙ¹` the class `(a,1)` has a codimension-one reducible locus.)
The statement is for every `k`-basis `b` of `V` (the claim is invariant under linear coordinate
changes), and for `K' = k̄`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Lsim.Dense

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X]
  {Zs : Scheme.{u}} [IsIntegral Zs] [IsLocallyNoetherian Zs] (ι : Zs ⟶ X) [IsClosedImmersion ι]
  (A : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]

/-- **Leaf C(A).**  Codimension `≥ 2` of the reducible locus, uniformly on general surfaces. -/
theorem surface_reducible_codim
(hX : NPVar X k f)
    (n : ℕ) (hn : topologicalKrullDim X = n) (hn3 : 3 ≤ n) (A : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A] (hA : Scheme.Modules.IsAmple X A)
    (c : ℕ) (hc : c + 2 = n) (xs : Finset (CodimOne X))
    : SurfUniform (c := c) f A xs (fun Zs _ _ ι _ m₁ => ReducibleCodimQ (f := f) ι A m₁) :=
  surface_reducible_codim_ji hX A hA c xs

end KLOS.Lsim.Dense

end
