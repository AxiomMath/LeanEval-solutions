module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123Model
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123NodesBase
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123NodesPair
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.LangNeronAlg

set_option maxSynthPendingDepth 3

/-!
# `lang_neron_bar_weak`: reduction to the Lang–Néron statement for abelian schemes over a curve

`lang_neron_bar_weak` (`E123Nodes.lean`) is reduced here to `lang_neron_model_pair`, the same
statement for the generic fibre `J_{K'}` of an abelian scheme `J` over a smooth `F̄`-domain `Abar`
of dimension `≤ 1` with `Frac Abar = K'` (such a model exists by `exists_abelianScheme_model`).

`lang_neron_model_pair` is **sorried** (see its docstring for the route and sub-lemmas); this file
proves the transport along the model isomorphism `φ : J_{K'} ≅ A'`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CartesianMonoidalCategory TensorProduct KLOS.Neron.Spec KLOS.Descent KLOS.MordellWeil.Weak

universe u

namespace KLOS.Descent.E123

/-- **Lang–Néron for the generic fibre of an abelian scheme over a smooth curve.**
`J` an abelian scheme over a smooth `Fb`-domain `Abar` of dimension `≤ 1` (`Fb` algebraically closed
of characteristic `0`), `K' = Frac Abar`.  Then there are an abelian variety `B/Fb` and a
homomorphism `τ : B_{K'} ⟶ J_{K'}` that is with finite kernel on `Fb`-points and with
`J_{K'}(K') / τ B(Fb)` finitely generated.

Proof: `lang_neron_model_pair_finker` (`E123NodesPair.lean`, sorried).  Only finiteness of the
kernel is needed downstream (`fg_of_equivariant_finker`). -/
theorem lang_neron_model_pair (Fb K' : Type u) [Field Fb] [Field K'] [CharZero Fb] [IsAlgClosed Fb]
    [Algebra Fb K'] (Abar : Type u) [CommRing Abar] [IsDomain Abar] [Algebra Fb Abar]
    [Algebra.Smooth Fb Abar] [Algebra Abar K'] [IsScalarTower Fb Abar K']
    [IsFractionRing Abar K'] [Ring.KrullDimLE 1 Abar]
    (J : Over (Spec (CommRingCat.of Abar))) [GrpObj J] [IsCommMonObj J] [IsAbelianScheme J] :
    ∃ (B : Over (Spec (CommRingCat.of Fb))) (_ : GrpObj B) (_ : IsCommMonObj B)
      (_ : IsAbelianVariety Fb B)
      (τ : (baseChangeFun Fb K').obj B ⟶
        (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap Abar K')))).obj J)
      (_ : IsMonHom τ),
      Finite (trF τ).ker ∧ AddGroup.FG (Pts _ K' ⧸ (trF τ).range) :=
  lang_neron_model_pair_finker Fb K' Abar J

end KLOS.Descent.E123

end
