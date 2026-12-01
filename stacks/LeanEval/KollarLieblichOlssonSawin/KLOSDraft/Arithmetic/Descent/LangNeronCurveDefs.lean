module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueAbstract
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceMaxGeneric

set_option maxSynthPendingDepth 3

/-!
# Definitions for the Lang–Néron core over a smooth affine curve

`HasSTDatum J B τ` is the conclusion of `exists_shiodaTate_datum_curve` (see
`BLUEPRINT-LangNeron.md`): a Shioda–Tate datum `(Q, ψ, n)` for the constant pair `(B, τ)` of `J`.
It is a `Prop`, so it can be handed from one sub-lemma to the next.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  KLOS.Neron.Spec

universe u

namespace KLOS.Descent

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A]

/-- **Shioda–Tate datum** for the constant pair `(B, τ)` of the group scheme `J/Spec A`: a finitely
generated group `Q`, a homomorphism `ψ : J(A) → Q` and `n > 0` with `ψ y = 1 ⇒ yⁿ ∈ τB(k)`. -/
def HasSTDatum (J : Over (Spec (CommRingCat.of A))) [GrpObj J]
    (B : Over (Spec (CommRingCat.of k))) [GrpObj B]
    (τ : (baseChangeFun k A).obj B ⟶ J) : Prop :=
  ∃ (Q : Type u) (_ : CommGroup Q) (_ : Group.FG Q) (ψ : Sections J →* Q) (n : ℕ), 0 < n ∧
    ∀ y : Sections J, ψ y = 1 →
      ∃ a : constPts B k, PtsAt.ofSection J (baseChangeHom (k := k) (A := A) k) y ^ n =
        traceAt B J τ a

end KLOS.Descent

end
