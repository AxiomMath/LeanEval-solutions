module

public import Mathlib
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteGSetCover
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.TorsorCharacter
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.MorphismMap
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.CharacterTorsorRigidity
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.ProfiniteFundamentalGroup
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleCofinality
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.LocalConnectedness.GeometricallyUnibranch
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.LocalConnectedness.FinitePointKernel
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.SpecializationMap
public import LeanEval.Chowla.ChowlaDraft.Etale.QuadraticCover

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Extending finite étale covers across a dense open (Galois descent)

Let `j : S ⟶ V` be a morphism of connected schemes inducing a surjection
`π₁(S, x) ↠ π₁(V, j x)`.  A finite étale cover `Y` of `S` on whose geometric fibre the kernel of
`π₁(j)` acts trivially is the base change of a finite étale cover of `V`
(`exists_baseChange_iso_of_ker`).
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace ChowlaDraft

namespace DescentAux

variable {S V : Scheme.{u}} [ConnectedSpace S] [ConnectedSpace V] (j : S ⟶ V)
  (x : GeometricPoint S)

section
variable (Y : FiniteEtaleOver S)
  (hker : ∀ σ : EtaleFundamentalGroup S x, etaleFundamentalGroupMap j x σ = 1 →
    ∀ y : (finiteEtaleFiberFunctor x).obj Y, σ • y = y)

include hker in
/-- The action of `σ` on the fibre depends only on the image of `σ` in the quotient group. -/
lemma smul_congr {σ σ' : EtaleFundamentalGroup S x}
    (h : etaleFundamentalGroupMap j x σ = etaleFundamentalGroupMap j x σ')
    (y : (finiteEtaleFiberFunctor x).obj Y) : σ • y = σ' • y := by
  have h1 : etaleFundamentalGroupMap j x (σ'⁻¹ * σ) = 1 := by
    rw [map_mul, map_inv, h, inv_mul_cancel]
  have := hker _ h1 y
  rw [mul_smul, inv_smul_eq_iff] at this
  exact this

variable (hsurj : Function.Surjective (etaleFundamentalGroupMap j x))

/-- The action of `π₁(V)` on the fibre of `Y`, when the kernel of `π₁(S) → π₁(V)` acts
trivially. -/
@[reducible] noncomputable def descentAction :
    MulAction (EtaleFundamentalGroup V (x.map j)) ((finiteEtaleFiberFunctor x).obj Y) where
  smul ρ y := (hsurj ρ).choose • y
  one_smul y := hker _ (hsurj 1).choose_spec y
  mul_smul ρ ρ' y := by
    show (hsurj (ρ * ρ')).choose • y = (hsurj ρ).choose • ((hsurj ρ').choose • y)
    rw [← mul_smul]
    apply smul_congr j x Y hker
    rw [map_mul, (hsurj (ρ * ρ')).choose_spec, (hsurj ρ).choose_spec, (hsurj ρ').choose_spec]

/-- The descended action agrees with the original action of any lift `σ`. -/
lemma descentAction_smul (σ : EtaleFundamentalGroup S x)
    (y : (finiteEtaleFiberFunctor x).obj Y) :
    letI := descentAction j x Y hker hsurj
    etaleFundamentalGroupMap j x σ • y = σ • y := by
  letI := descentAction j x Y hker hsurj
  show (hsurj _).choose • y = σ • y
  exact smul_congr j x Y hker (hsurj _).choose_spec y

/-- Stabilizers of points for the descended action are open subgroups. -/
lemma isOpen_stabilizer_descentAction (y : (finiteEtaleFiberFunctor x).obj Y) :
    letI := descentAction j x Y hker hsurj
    IsOpen (MulAction.stabilizer (EtaleFundamentalGroup V (x.map j)) y :
      Set (EtaleFundamentalGroup V (x.map j))) := by
  letI := descentAction j x Y hker hsurj
  have hc := compactSpace_etaleFundamentalGroup S x
  have ht := t2Space_etaleFundamentalGroup V (x.map j)
  have hq : Topology.IsQuotientMap (etaleFundamentalGroupMap j x) :=
    (etaleFundamentalGroupMap j x).continuous.isClosedMap.isQuotientMap
      (etaleFundamentalGroupMap j x).continuous hsurj
  rw [← hq.isOpen_preimage]
  have : (etaleFundamentalGroupMap j x) ⁻¹' ((MulAction.stabilizer (EtaleFundamentalGroup V (x.map j)) y : Subgroup _) : Set _) =
      {σ | σ • y = y} := by
    ext σ
    simp [descentAction_smul j x Y hker hsurj]
  rw [this]
  exact AlgebraicGeometry.TorsorCover.isOpen_setOf_smul_eq x Y y y

end

/-- **Galois descent.** Let `j : S ⟶ V` induce a surjection `π₁(S, x) ↠ π₁(V, j x)`.  A finite
étale cover `Y` of `S` on whose geometric fibre at `x` the kernel of `π₁(j)` acts trivially is, up
to isomorphism, the base change of a finite étale cover of `V`. -/
theorem exists_baseChange_iso (Y : FiniteEtaleOver S)
    (hker : ∀ σ : EtaleFundamentalGroup S x, etaleFundamentalGroupMap j x σ = 1 →
      ∀ y : (finiteEtaleFiberFunctor x).obj Y, σ • y = y)
    (hsurj : Function.Surjective (etaleFundamentalGroupMap j x)) :
    ∃ W : FiniteEtaleOver V, Nonempty ((finiteEtaleBaseChange j).obj W ≅ Y) := by
  letI := descentAction j x Y hker hsurj
  haveI : Finite ((finiteEtaleFiberFunctor x).obj Y) := forall_finite_finiteEtaleFiberFunctor_obj x Y
  obtain ⟨W, e, he⟩ := exists_finiteEtaleOver_fiber_equiv (x.map j)
    ((finiteEtaleFiberFunctor x).obj Y) (isOpen_stabilizer_descentAction j x Y hker hsurj)
  let proj : (finiteEtaleFiberFunctor x).obj ((finiteEtaleBaseChange j).obj W) →
      (finiteEtaleFiberFunctor (x.map j)).obj W := fun p => finiteEtaleFiberProjection j x W p
  let f : (finiteEtaleFiberFunctor x).obj ((finiteEtaleBaseChange j).obj W) →
      (finiteEtaleFiberFunctor x).obj Y := fun p => e (proj p)
  have hf : ∀ (σ : EtaleFundamentalGroup S x) p, f (σ • p) = σ • f p := by
    intro σ p
    have h1 : proj (σ • p) = etaleFundamentalGroupMap j x σ • proj p :=
      etaleFundamentalGroupMap_finiteEtaleFiberProjection j x W σ p
    show e (proj (σ • p)) = _
    rw [h1]
    rw [he, descentAction_smul j x Y hker hsurj]
  obtain ⟨g, hg⟩ := exists_hom_of_equivariant x f hf
  have hb : Function.Bijective ((finiteEtaleFiberFunctor x).map g) := by
    have : (finiteEtaleFiberFunctor x).map g = f := funext hg
    rw [this]
    exact e.bijective.comp (finiteEtaleFiberProjectionEquiv j x W).bijective
  have := reflectsIsomorphisms_finiteEtaleFiberFunctor x
  have : IsIso ((finiteEtaleFiberFunctor x).map g) := (isIso_iff_bijective _).2 hb
  have : IsIso g := isIso_of_reflects_iso g (finiteEtaleFiberFunctor x)
  exact ⟨W, ⟨asIso g⟩⟩

/-- The map on étale fundamental groups induced by an open immersion of a connected scheme into an
irreducible geometrically unibranch scheme is surjective. -/
theorem surjective_etaleFundamentalGroupMap_of_isOpenImmersion {S V : Scheme.{u}}
    [ConnectedSpace S] [IrreducibleSpace V] (hV : IsGeometricallyUnibranch V) (j : S ⟶ V)
    [IsOpenImmersion j] (x : GeometricPoint S) :
    Function.Surjective (etaleFundamentalGroupMap j x) := by
  obtain ⟨U, e, h⟩ : ∃ (U : V.Opens) (e : S ≅ U.toScheme), e.hom ≫ U.ι = j :=
    ⟨j.opensRange, j.isoOpensRange, j.isoOpensRange_hom_ι⟩
  subst h
  haveI : ConnectedSpace U.toScheme :=
    (Function.Surjective.connectedSpace (f := e.hom) e.hom.surjective e.hom.continuous)
  haveI : Nonempty U.toScheme := ⟨e.hom.base (Classical.arbitrary S)⟩
  have ha := surjective_etaleFundamentalGroupMap_of_isIso e.hom x
  have hb := surjective_etaleFundamentalGroupMap_opensι_of_isGeometricallyUnibranch V hV U
    (x.map e.hom)
  intro ρ
  obtain ⟨τ, hτ⟩ := hb (etaleFundamentalGroupMulEquiv (fiberFunctorMapCompIso e.hom U.ι x) ρ)
  obtain ⟨σ, hσ⟩ := ha τ
  refine ⟨σ, (etaleFundamentalGroupMulEquiv (fiberFunctorMapCompIso e.hom U.ι x)).injective ?_⟩
  rw [etaleFundamentalGroupMulEquiv_mapCompIso, hσ, hτ]

/-- If a finite étale cover `Y` of `S` receives a morphism from the base change of a cover `B` of
`V` with nonempty fibre, and `Y` has an endomorphism moving any point of the fibre at `x` to any
other, then the kernel of `π₁(S) → π₁(V)` fixes the fibre of `Y` pointwise. -/
theorem ker_fixes (Y : FiniteEtaleOver S) (B : FiniteEtaleOver V)
    (hB : Nonempty ((finiteEtaleFiberFunctor (x.map j)).obj B))
    (t : (finiteEtaleBaseChange j).obj B ⟶ Y)
    (htrans : ∀ y y' : (finiteEtaleFiberFunctor x).obj Y,
      ∃ τ : Y ⟶ Y, (finiteEtaleFiberFunctor x).map τ y = y')
    (σ : EtaleFundamentalGroup S x) (hσ : etaleFundamentalGroupMap j x σ = 1)
    (y : (finiteEtaleFiberFunctor x).obj Y) : σ • y = y := by
  obtain ⟨b⟩ := hB
  let q : (finiteEtaleFiberFunctor x).obj ((finiteEtaleBaseChange j).obj B) :=
    (finiteEtaleFiberProjectionEquiv j x B).symm b
  let proj : (finiteEtaleFiberFunctor x).obj ((finiteEtaleBaseChange j).obj B) →
      (finiteEtaleFiberFunctor (x.map j)).obj B := fun p => finiteEtaleFiberProjection j x B p
  have hproj : Function.Injective proj := (finiteEtaleFiberProjectionEquiv j x B).injective
  have hq : σ • q = q := by
    apply hproj
    have h1 : proj (σ • q) = etaleFundamentalGroupMap j x σ • proj q :=
      etaleFundamentalGroupMap_finiteEtaleFiberProjection j x B σ q
    rw [h1, hσ, one_smul]
  obtain ⟨τ, hτ⟩ := htrans ((finiteEtaleFiberFunctor x).map t q) y
  rw [← hτ, ← finiteEtaleFiberFunctor_map_smul τ σ, ← finiteEtaleFiberFunctor_map_smul t σ, hq]

end DescentAux

open Limits QuadraticCover in
/-- **Extending the Kummer double cover** (purity step).  Let `V` be a normal integral scheme and
`j : Spec A ⟶ V` a dense open immersion; if the double cover `y² = G` of `Spec A` splits after
pull-back along a finite étale surjection `B ×_V Spec A ⟶ Spec A` (`B ⟶ V` finite étale
surjective), it extends to a finite étale cover of `V`. -/
theorem exists_extended_cover_spec {A : Type u} [CommRing A] (G : A) (h2 : IsUnit (2 : A))
    (hG : IsUnit G) (V : Scheme.{u}) [IsIntegral V] [IsNormal V]
    (j : Spec (.of A) ⟶ V) [IsOpenImmersion j] (hj : DenseRange j)
    (B : Scheme.{u}) (b : B ⟶ V) [IsFinite b] [Etale b] [Surjective b]
    (t : pullback b j ⟶ Spec (.of (QuadraticCover.Ring G)))
    (ht : t ≫ QuadraticCover.coverHom G = pullback.snd b j) :
    ∃ (W : Scheme.{u}) (p : W ⟶ V) (q : Spec (.of (QuadraticCover.Ring G)) ⟶ W),
      IsFinite p ∧ Etale p ∧ IsPullback q (QuadraticCover.coverHom G) p j := by
  haveI : Nonempty (Spec (.of A)) := hj.nonempty
  haveI : IrreducibleSpace (Spec (.of A)) := j.isOpenEmbedding.irreducibleSpace
  let x : GeometricPoint (Spec (.of A)) := (Spec (.of A)).algClosedPoint (Classical.arbitrary _)
  have hsurj := DescentAux.surjective_etaleFundamentalGroupMap_of_isOpenImmersion
    isGeometricallyUnibranch_of_isNormal j x
  let Y := cover G h2 hG
  let Bf : FiniteEtaleOver V := MorphismProperty.Over.mk ⊤ b ⟨inferInstance, inferInstance⟩
  let tt : (finiteEtaleBaseChange j).obj Bf ⟶ Y := MorphismProperty.Over.homMk t ht
  haveI : Nonempty Bf.left := by
    obtain ⟨v⟩ : Nonempty V := inferInstance
    obtain ⟨w, _⟩ := Surjective.surj (f := b) v
    exact ⟨w⟩
  have hB := nonempty_finiteEtaleFiber_of_nonempty_left (x.map j) Bf
  have htrans : ∀ y y' : (finiteEtaleFiberFunctor x).obj Y,
      ∃ τ : Y ⟶ Y, (finiteEtaleFiberFunctor x).map τ y = y' := fun y y' =>
    ⟨coverSign G h2 hG _, ((existsUnique_map_coverSign h2 hG x y y').exists.choose_spec)⟩
  have hker := fun σ hσ y => DescentAux.ker_fixes j x Y Bf hB tt htrans σ hσ y
  obtain ⟨W, ⟨e⟩⟩ := DescentAux.exists_baseChange_iso j x Y hker hsurj
  let ε : Y.left ≅ ((finiteEtaleBaseChange j).obj W).left :=
    ⟨e.inv.left, e.hom.left, by
      rw [← MorphismProperty.Comma.comp_left, e.inv_hom_id]; rfl, by
      rw [← MorphismProperty.Comma.comp_left, e.hom_inv_id]; rfl⟩
  refine ⟨W.left, W.hom, e.inv.left ≫ pullback.fst W.hom j, W.prop.1, W.prop.2, ?_⟩
  have hw : e.inv.left ≫ pullback.snd W.hom j = QuadraticCover.coverHom G :=
    MorphismProperty.Over.w e.inv
  exact (IsPullback.of_hasPullback W.hom j).of_iso' ε (Iso.refl _) (Iso.refl _)
    (Iso.refl _) (by rw [Iso.refl_hom, Category.comp_id]; rfl) (by rw [Iso.refl_hom, Category.comp_id]; exact hw) (by simp) (by simp)

end ChowlaDraft
