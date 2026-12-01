module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123NodesBase

set_option maxSynthPendingDepth 3

/-!
# Pushforward of points along homomorphisms of group schemes

`ptsPost` (pushforward of `E`-points along a homomorphism), `ptsPostEquiv` (for isomorphisms) and
`trF_comp` (`trF (τ ≫ φ) = ptsPost φ ∘ trF τ`).  The former quotient construction
`exists_quotient_of_finite_subgroup` (Mumford §7) was removed, see `ATTIC.md`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CartesianMonoidalCategory TensorProduct KLOS.Neron.Spec KLOS.Descent KLOS.MordellWeil.Weak

universe u

namespace KLOS.Descent.E123

/-- Pushforward of `E`-points along a homomorphism of group schemes over `K`. -/
def ptsPost {K : Type u} [Field K] {A A' : Over (Spec (CommRingCat.of K))} [GrpObj A] [GrpObj A']
    (φ : A ⟶ A') [IsMonHom φ] (E : Type u) [Field E] [Algebra K E] : Pts A E →+ Pts A' E where
  toFun x := Additive.ofMul (x.toMul ≫ φ)
  map_zero' := by
    refine congrArg Additive.ofMul ?_
    change (1 : ptsOver K E ⟶ A) ≫ φ = 1
    exact MonObj.one_comp φ
  map_add' x y := congrArg Additive.ofMul (MonObj.mul_comp x.toMul y.toMul φ)

/-- `ptsPost` as an equivalence when `φ` is an isomorphism. -/
def ptsPostEquiv {K : Type u} [Field K] {A A' : Over (Spec (CommRingCat.of K))} [GrpObj A]
    [GrpObj A'] (φ : A ⟶ A') [IsIso φ] [IsMonHom φ] (E : Type u) [Field E] [Algebra K E] :
    Pts A E ≃+ Pts A' E :=
  AddEquiv.ofBijective (ptsPost φ E)
    ⟨fun x y h => Additive.toMul.injective (by
        have := congrArg Additive.toMul h
        exact (cancel_mono φ).1 this),
     fun y => ⟨Additive.ofMul (y.toMul ≫ inv φ), by
        change Additive.ofMul ((y.toMul ≫ inv φ) ≫ φ) = y
        simp⟩⟩

theorem trF_comp {F K : Type u} [Field F] [Field K] [Algebra F K]
    {B : Over (Spec (CommRingCat.of F))} [GrpObj B]
    {A A' : Over (Spec (CommRingCat.of K))} [GrpObj A] [GrpObj A']
    (τ : (baseChangeFun F K).obj B ⟶ A) [IsMonHom τ] (φ : A ⟶ A') [IsMonHom φ] :
    trF (τ ≫ φ) = (ptsPost φ K).comp (trF τ) := by
  ext x
  rfl

end KLOS.Descent.E123

end
