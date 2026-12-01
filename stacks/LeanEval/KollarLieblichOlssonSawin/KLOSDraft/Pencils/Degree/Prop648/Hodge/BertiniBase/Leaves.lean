module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Hodge.BertiniBase.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Hodge.BertiniBase.ChainFormula
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Hodge.BertiniBase.Scale
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Hodge.BertiniBase.AlgClosed

set_option maxSynthPendingDepth 3

/-!
# Leaves of `bertini_base_curve`

1. `bertini_base_chain` — sequential Bertini with base curve `z`: geometric content.
2. `chain_formula` — intersection-number bookkeeping along a `CutChain` (generic reducedness ⇒
   all multiplicities one).
3. `inum_fam3_scale` — `L ≅ H^m` scales `fam3` intersection numbers by `m^{d-1}`.
4. `kAlgClosedAt_of_GI` — geometric irreducibility ⇒ `k` algebraically closed in `K(y)` (char 0).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical
open Stacks.SheafOfModules.Invertible (tensorPower)

universe u

namespace KLOS.P648.Hodge

attribute [local instance] Inv.isInvertible

variable {X : Scheme.{u}} {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
  [IsIntegral X] [IsLocallyNoetherian X] [IsProper f]

/-- **Leaf 2 (cutting along a chain with multiplicity one).** -/
theorem chain_formula (d : ℕ) (hd2 : 2 ≤ d)
    (hdX : topologicalKrullDim X = ((d + 1 : ℕ) : WithBot ℕ∞))
    (L : Inv X) (s : Fin (d - 1) → Γ(L.1, ⊤)) (w : ℕ → X) (hc : CutChain L.1 d s w) :
    ∀ P Q : Inv X, cutNum f P.1 Q.1 (w (d - 1)) 1 = inum f (d + 1) hdX.le (fam3 L P Q (d + 1)) :=
  BB.chain_formula_proof f d hd2 hdX L s w hc

/-- **Leaf 3.** -/
theorem inum_fam3_scale (d : ℕ) (hd2 : 2 ≤ d)
    (hdX : topologicalKrullDim X = ((d + 1 : ℕ) : WithBot ℕ∞)) (H L : Inv X) (m : ℕ)
    (hL : Nonempty (L.1 ≅ tensorPower X.presheaf X.ringCatSheaf.2 H.1 (m : ℤ))) (P Q : Inv X) :
    inum f (d + 1) hdX.le (fam3 L P Q (d + 1)) =
      (m : ℤ) ^ (d - 1) * inum f (d + 1) hdX.le (fam3 H P Q (d + 1)) :=
  inum_fam3_scale_proof f d hd2 hdX H L m hL P Q

/-- **Leaf 4.** In characteristic `0`, geometric irreducibility of `closure {y}` makes `k`
algebraically closed in its function field (`geometricallyIrreducible_tfae_functionField`). -/
theorem kAlgClosedAt_of_GI [CharZero k] (y : X)
    (h : GeometricallyIrreducible ((Stacks.Chow.integralComponentAt y).subschemeι ≫ f)) :
    KAlgClosedAt f y :=
  kAlgClosedAt_of_GI_proof f y h

end KLOS.P648.Hodge

end
