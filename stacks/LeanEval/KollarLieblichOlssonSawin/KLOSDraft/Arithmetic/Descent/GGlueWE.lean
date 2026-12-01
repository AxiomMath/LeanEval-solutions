module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GGlueB2
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueWEClose
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GGlueWE2
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.WeilDescent
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Points

set_option maxSynthPendingDepth 3

/-!
# Relative Weil extension (leaf `relWeil` of G3-B2')

Skeleton; see `blueprint/B-LNT-G3-glueWE.md`.  Sub-leaves:
* `weil_rel_closed`  : Weil's diagonal trick relative to a base `T` (abstract, hypotheses: regularity,
  UFD stalks on `X ×_T X`, and a supply of `T`-sections `hsec`)          ~1.2-1.6k
* `exists_sections_testRing` : `hsec` for `X = T × V` over an algebraically closed field   ~0.4-0.6k
* `GlueWEMain.relWeil_testRing_closed` : assembly over `K` algebraically closed (`weil_rel_closed` +
  `exists_sections_testRing`)                                                    (done)
* `GlueWE2.relWeil_testRing` : descent `K̄ → K` (WE2)                              ~0.5k
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial TensorProduct KLOS.Neron KLOS.Neron.Spec

open KLOS.Neron.Spec.G

universe u

namespace KLOS.Descent.G

/-- **Weil's extension theorem relative to a base `Spec R`** (diagonal trick, closed case).
`hsec`: for every dense open `U ≠ ⊤` of `X` with complement of codimension `≥ 2`, there is a
section `sz` with a point `t₀` such that `sz t₀ ∉ U`, and such that every open neighbourhood
`W` of `sz t₀` contains `u t₀` for some section `u` landing in `U`. -/
theorem weil_rel_closed {R : CommRingCat.{u}} (Xs A : Over (Spec R)) [GrpObj A] [IsProper A.hom]
    [LocallyOfFinitePresentation A.hom]
    [IsIntegral Xs.left] [IsNoetherian Xs.left] [IsSeparated Xs.hom] (hreg : IsRegular Xs.left)
    [IsIntegral (WE.dP Xs)] [IsNoetherian (WE.dP Xs)]
    (hUFD : ∀ p : WE.dP Xs, UniqueFactorizationMonoid ((WE.dP Xs).presheaf.stalk p))
    (hsec : ∀ U : Xs.left.Opens, Dense (U : Set Xs.left) →
      (∀ x : Xs.left, x ∉ U → 2 ≤ ringKrullDim (Xs.left.presheaf.stalk x)) → U ≠ ⊤ →
      ∃ (sz : Spec R ⟶ Xs.left) (t₀ : Spec R), sz ≫ Xs.hom = 𝟙 _ ∧ sz t₀ ∉ U ∧
        ∀ W : Xs.left.Opens, sz t₀ ∈ W →
          ∃ u : Spec R ⟶ Xs.left, u ≫ Xs.hom = 𝟙 _ ∧ (∀ t, u t ∈ U) ∧ u t₀ ∈ W)
    (f : Xs.left.PartialMap A.left) [f.IsOver (Spec R)] :
    ∃ φ : Xs ⟶ A, f.domain.ι ≫ φ.left = f.hom :=
  WE.weil_rel_closed_aux hreg hUFD hsec f

variable {k : Type u} [Field k] {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab]

/-- The supply of sections: for `X = Spec ((K ⊗ A') ⊗_K Rr)` over `T = Spec (K ⊗ A')`, `K`
algebraically closed. -/
theorem exists_sections_testRing [WE2.DimLE1 k Ab] (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K]
    (Rr : Type u) [CommRing Rr] [Algebra K Rr] [IsDomain Rr] [Algebra.Smooth K Rr]
    [Algebra.IsGeometricallyIntegral K Rr]
    (U : (Spec (CommRingCat.of (testRing (k := k) (Ab := Ab) K Rr))).Opens)
    (hU : Dense (U : Set (Spec (CommRingCat.of (testRing (k := k) (Ab := Ab) K Rr))))) 
    (hZ : ∀ x : Spec (CommRingCat.of (testRing (k := k) (Ab := Ab) K Rr)), x ∉ U →
      2 ≤ ringKrullDim ((Spec (CommRingCat.of (testRing (k := k) (Ab := Ab) K Rr))).presheaf.stalk x))
    (hne : U ≠ ⊤) :
    ∃ (sz : Spec (CommRingCat.of (K ⊗[k] Ab)) ⟶
        Spec (CommRingCat.of (testRing (k := k) (Ab := Ab) K Rr)))
      (t₀ : Spec (CommRingCat.of (K ⊗[k] Ab))),
      sz ≫ Spec.map (CommRingCat.ofHom (algebraMap (K ⊗[k] Ab)
        (testRing (k := k) (Ab := Ab) K Rr))) = 𝟙 _ ∧ sz t₀ ∉ U ∧
      ∀ W : (Spec (CommRingCat.of (testRing (k := k) (Ab := Ab) K Rr))).Opens, sz t₀ ∈ W →
        ∃ u : Spec (CommRingCat.of (K ⊗[k] Ab)) ⟶
            Spec (CommRingCat.of (testRing (k := k) (Ab := Ab) K Rr)),
          u ≫ Spec.map (CommRingCat.ofHom (algebraMap (K ⊗[k] Ab)
            (testRing (k := k) (Ab := Ab) K Rr))) = 𝟙 _ ∧ (∀ t, u t ∈ U) ∧ u t₀ ∈ W :=
  exists_sections_testRing' K Rr U hU hZ hne

end KLOS.Descent.G

end
