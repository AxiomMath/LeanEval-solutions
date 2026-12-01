module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.AbhyankarProof.Defs
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.Polynomial.Basic

set_option maxSynthPendingDepth 3

/-!
# Germs of quadratic transforms: definitions

`RuledOver`, `QGerm`, `QGerm.Next` (moved out of `Zariski.lean` so that the helper files proving
nodes A1/B can use them; the definitions are unchanged), and `A1Concl`, the conclusion of node A1.
-/

@[expose] public noncomputable section

universe u v

namespace KLOS.Abh

open IsLocalRing

variable {K : Type v} [Field K]

/-- `κ(W)` is a rational function field `L'(s)` over a subfield `L'` which is algebraic over the given
subfield `L₀ ⊆ κ(W)` (typically the image of `κ(S)`). -/
def RuledOver {W : ValuationSubring K} (L₀ : Subfield (ResidueField W)) : Prop :=
  ∃ (L' : Subfield (ResidueField W)) (s : ResidueField W), L₀ ≤ L' ∧
    (∀ z ∈ L', IsAlgebraic L₀ z) ∧ Transcendental L' s ∧ IntermediateField.adjoin L' {s} = ⊤

/-- A two-dimensional regular local subring `S ⊆ K` with `Frac S = K`, dominated by `W`, with a regular
system of parameters `x, y` such that `y/x ∈ W` (`x` has minimal `W`-value). -/
structure QGerm (W : ValuationSubring K) where
  S : Subring K
  [isLocal : IsLocalRing S]
  [isReg : IsRegularLocalRing S]
  dim_two : ringKrullDim S = 2
  frac : ∀ z : K, ∃ a b : S, b ≠ 0 ∧ z * (b : K) = a
  dom : Dominated S W
  x : S
  y : S
  x_ne : (x : K) ≠ 0
  span : maximalIdeal S = Ideal.span {x, y}
  yx : (y : K) / x ∈ W

attribute [instance] QGerm.isLocal QGerm.isReg

/-- `g'` is a quadratic transform of `g` along `W`: `S ⊆ S'`, `y/x ∈ S'`, and the residue field extension
`κ(S) ⊆ κ(S')` (both viewed inside `κ(W)`) is algebraic. -/
def QGerm.Next {W : ValuationSubring K} (g g' : QGerm W) : Prop :=
  ∃ _ : g.S ≤ g'.S, (g.y : K) / g.x ∈ g'.S ∧ g.dom.resImage ≤ g'.dom.resImage ∧
    ∀ z ∈ g'.dom.resImage, IsAlgebraic g.dom.resImage z

/-- The conclusion of node A1 (see `quadTransform_quotient`). -/
def A1Concl (S : Subring K) [IsLocalRing S] (x y : S) (hx : (x : K) ≠ 0) : Prop :=
  ∃ (hx1 : (x : K) ∈ Subring.closure ((S : Set K) ∪ {(y : K) / x}))
      (hy1 : (y : K) / x ∈ Subring.closure ((S : Set K) ∪ {(y : K) / x}))
      (hS1 : ∀ z : S, (z : K) ∈ Subring.closure ((S : Set K) ∪ {(y : K) / x})),
      Ideal.IsPrime (Ideal.span {(⟨x, hx1⟩ : Subring.closure ((S : Set K) ∪ {(y : K) / x}))}) ∧
      ∃ e : (Subring.closure ((S : Set K) ∪ {(y : K) / x}) ⧸
            Ideal.span {(⟨x, hx1⟩ : Subring.closure ((S : Set K) ∪ {(y : K) / x}))}) ≃+*
          Polynomial (ResidueField S),
        (∀ z : S, e (Ideal.Quotient.mk _ ⟨z, hS1 z⟩) = Polynomial.C (residue S z)) ∧
        e (Ideal.Quotient.mk _ ⟨(y : K) / x, hy1⟩) = Polynomial.X

end KLOS.Abh

end
