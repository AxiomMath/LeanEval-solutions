module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Kummer.Torsor
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.AlgebraicClosureBaseChange
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.TransitiveFiberConnected
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.TorsorCharacterBaseChange

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Surjectivity of the Kummer character on a connected base change

If the base change of the Kummer cover `z^{q-1} = f` along `q : X' → X` is connected, then
`π₁(X', x') → π₁(X, q x') → kˣ` (the Kummer character) is surjective.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace DirichletWeylBound.CharSum.Kummer

variable (k : Type u) [Field k] [Fintype k] {A : Type u} [CommRing A] [Algebra k A] (f : Aˣ)

/-- In a connected finite étale cover, the fundamental group acts transitively on the fibre. -/
theorem exists_smul_eq_of_isConnected {S : Scheme.{u}} [ConnectedSpace S] (s : GeometricPoint S)
    (T : FiniteEtaleOver S) (hT : PreGaloisCategory.IsConnected T)
    (a b : (finiteEtaleFiberFunctor s).obj T) :
    ∃ σ : EtaleFundamentalGroup S s, σ • a = b := by
  let _ : IsGaloisCategory (setValuedFiberFunctor (finiteEtaleFiberFintypeFunctor S s)) :=
    Stacks.FundamentalGroup.isGaloisCategory_finiteEtaleFiberFunctor s
  let : CategoryTheory.GaloisCategory (FiniteEtaleOver S) :=
    IsGaloisCategory.toGaloisCategory (setValuedFiberFunctor (finiteEtaleFiberFintypeFunctor S s))
  let : PreGaloisCategory.FiberFunctor (finiteEtaleFiberFintypeFunctor S s) :=
    IsGaloisCategory.fiberFunctor _
  have hpre : MulAction.IsPretransitive (Aut (finiteEtaleFiberFintypeFunctor S s))
      ((finiteEtaleFiberFintypeFunctor S s).obj T) := inferInstance
  obtain ⟨g, hg⟩ := hpre.exists_smul_eq a b
  refine ⟨autMulEquivEtaleFundamentalGroup S s g, ?_⟩
  exact hg

/-- **Surjectivity of the Kummer character on a connected base change.** If the base change of
the Kummer cover `z^{q-1} = f` along `q : X' → X` is connected, every `c ∈ kˣ` is the Kummer
character of an element of `π₁(X', x')` (pushed forward to `X`). -/
theorem exists_character_eq_of_connected_pullback [ConnectedSpace (Spec (.of A))]
    {A' : Type u} [CommRing A'] (q : Spec (.of A') ⟶ Spec (.of A))
    [ConnectedSpace (Spec (.of A'))]
    (hconn : ConnectedSpace ↥(Limits.pullback (coverHom k f) q))
    (x' : GeometricPoint (Spec (.of A')))
    (p₀ : (finiteEtaleFiberFunctor (x'.map q)).obj (cover k f)) (c : kˣ) :
    ∃ h : EtaleFundamentalGroup (Spec (.of A')) x',
      character k f (x'.map q) p₀ (etaleFundamentalGroupMap q x' h) = c := by
  have hV' : PreGaloisCategory.IsConnected ((finiteEtaleBaseChange q).obj (cover k f)) :=
    @isConnected_of_connectedSpace_left _ ((finiteEtaleBaseChange q).obj (cover k f)) hconn
  let e : (finiteEtaleFiberFunctor x').obj ((finiteEtaleBaseChange q).obj (cover k f)) ≃
      (finiteEtaleFiberFunctor (x'.map q)).obj (cover k f) :=
    finiteEtaleFiberProjectionEquiv q x' (cover k f)
  obtain ⟨σ, hσ⟩ : ∃ σ : EtaleFundamentalGroup (Spec (.of A')) x',
      σ • (e.symm p₀) = e.symm
        ((finiteEtaleFiberFunctor (x'.map q)).map (coverScale k f c) p₀) :=
    exists_smul_eq_of_isConnected x' _ hV' (e.symm p₀)
      (e.symm ((finiteEtaleFiberFunctor (x'.map q)).map (coverScale k f c) p₀))
  refine ⟨σ, character_eq_of_smul k f (x'.map q) p₀ _ p₀ ?_⟩
  have h1 : e (σ • (e.symm p₀)) = (etaleFundamentalGroupMap q x' σ) • (e (e.symm p₀)) :=
    etaleFundamentalGroupMap_finiteEtaleFiberProjection q x' (cover k f) σ (e.symm p₀)
  rw [hσ] at h1
  have h3 := e.apply_symm_apply ((finiteEtaleFiberFunctor (x'.map q)).map (coverScale k f c) p₀)
  have h4 := e.apply_symm_apply p₀
  rw [h3, h4] at h1
  exact h1.symm.trans (by rfl)

section BaseChange

open Polynomial TensorProduct

variable {A' : Type u} [CommRing A'] [Algebra A A']

omit [Algebra k A] in
omit [Field k] in
/-- The Kummer polynomial of the image `f'` of `f` in `A'` is the base change of the one of `f`. -/
theorem map_poly :
    (poly k f).map (algebraMap A A') = poly k (Units.map (algebraMap A A' : A →* A') f) := by
  simp [poly]

omit [Algebra k A] in
/-- **Base change of the Kummer algebra**: `A' ⊗_A A[z]/(z^{q-1} - f) ≅ A'[z]/(z^{q-1} - f)`. -/
def kummerTensorEquiv :
    AdjoinRoot (poly k (Units.map (algebraMap A A' : A →* A') f)) ≃ₐ[A']
      A' ⊗[A] KRing k f := by
  refine AlgEquiv.ofAlgHom
    (AdjoinRoot.liftAlgHom _ (Algebra.ofId A' _) (1 ⊗ₜ AdjoinRoot.root (poly k f)) ?_)
    (Algebra.TensorProduct.lift (Algebra.ofId A' _)
      ((AdjoinRoot.liftAlgHom (poly k f) (Algebra.ofId A _)
        (AdjoinRoot.root _) ?_)) (fun _ _ => Commute.all _ _)) ?_ ?_
  · change eval₂ _ _ (Polynomial.X ^ (Fintype.card k - 1) -
      C ((Units.map (algebraMap A A' : A →* A') f : A'ˣ) : A')) = 0
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, Algebra.TensorProduct.tmul_pow, one_pow, root_pow]
    simp
    rw [Algebra.TensorProduct.tmul_one_eq_one_tmul, sub_eq_zero]
    rfl
  · change eval₂ _ _ (Polynomial.X ^ (Fintype.card k - 1) - C (f : A)) = 0
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, root_pow]
    simp [IsScalarTower.algebraMap_apply A A' (AdjoinRoot _)]
  · refine Algebra.TensorProduct.ext (AlgHom.ext fun a => by simp) (AdjoinRoot.algHom_ext ?_)
    simp
  · refine AdjoinRoot.algHom_ext ?_
    simp

omit [Algebra k A] in
/-- If the base change `A'[z]/(z^{q-1} - f')` of the Kummer algebra is a domain, the pullback of
the Kummer cover along `Spec A' → Spec A` is connected. -/
theorem connectedSpace_pullback_coverHom
    [IsDomain (AdjoinRoot (poly k (Units.map (algebraMap A A' : A →* A') f)))] :
    ConnectedSpace ↥(Limits.pullback (coverHom k f)
      (Spec.map (CommRingCat.ofHom (algebraMap A A')))) := by
  have hdom : IsDomain (KRing k f ⊗[A] A') :=
    (((kummerTensorEquiv k f (A' := A')).toRingEquiv.trans
      (Algebra.TensorProduct.comm A A' (KRing k f)).toRingEquiv).symm).toMulEquiv.isDomain
  have : ConnectedSpace (Spec (CommRingCat.of (KRing k f ⊗[A] A'))) := inferInstance
  exact (Homeomorph.connectedSpace_iff (Scheme.homeoOfIso
    (pullbackSpecIso A (KRing k f) A'))).2 this

end BaseChange

end DirichletWeylBound.CharSum.Kummer
