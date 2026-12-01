module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Points
public import StacksFrontier.AlgebraicGeometry.GroupScheme.AbelianSchemeFirstCohomologyGenericPoint

set_option maxSynthPendingDepth 3

/-!
# D5b: definitions for the invariance of the Chow trace (see `blueprint/B-descent-LNTb.md`)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CartesianMonoidalCategory KLOS.Neron.Spec

universe u

namespace KLOS.Descent

variable (k : Type u) [Field k] (A : Type u) [CommRing A] [Algebra k A]

/-- the structure morphism `Spec A ⟶ Spec k`. -/
def specStruct : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k A))

variable {k A}

/-- `A_Ω = A ⊗_k Ω` as an `A`-algebra, the structure map. -/
abbrev baseChangeHom (Ω : Type u) [Field Ω] [Algebra k Ω] : A →+* TensorProduct k A Ω :=
  algebraMap A (TensorProduct k A Ω)

/-- `X(A')` for a `k`-scheme `X` and a `k`-algebra `A'`. -/
abbrev constPts (X : Over (Spec (CommRingCat.of k))) (A' : Type u) [CommRing A'] [Algebra k A'] :
    Type u :=
  (Over.mk (specStruct k A') : Over (Spec (CommRingCat.of k))) ⟶ X

variable (A) in
/-- the pullback functor `X ↦ X × Spec A` from `k`-schemes to `A`-schemes. -/
abbrev baseChangeFun (k : Type u) [Field k] (A : Type u) [CommRing A] [Algebra k A] :
    Over (Spec (CommRingCat.of k)) ⥤ Over (Spec (CommRingCat.of A)) :=
  Over.pullback (specStruct k A)

instance (B : Over (Spec (CommRingCat.of k))) [GrpObj B] (A' : Type u) [CommRing A']
    [Algebra k A'] : Group (constPts B A') := Hom.group

instance (B : Over (Spec (CommRingCat.of k))) [GrpObj B] [IsCommMonObj B] (A' : Type u)
    [CommRing A'] [Algebra k A'] : CommGroup (constPts B A') := Hom.commGroup

instance (B : Over (Spec (CommRingCat.of k))) [GrpObj B] : GrpObj ((baseChangeFun k A).obj B) :=
  ((Over.pullback (specStruct k A)).mapGrp.obj (.mk B)).grp

/-- the canonical identification `Spec A' = Spec A'` as a morphism of `k`-schemes from
`Spec A' → Spec A → Spec k` to `Spec A' → Spec k`. -/
def prHom (A : Type u) [CommRing A] [Algebra k A] (A' : Type u) [CommRing A'] [Algebra k A']
    [Algebra A A'] [IsScalarTower k A A'] :
    (Over.map (specStruct k A)).obj
      (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap A A')))) ⟶
      (Over.mk (specStruct k A') : Over (Spec (CommRingCat.of k))) :=
  Over.homMk (𝟙 _) (by
    simp only [Over.map_obj_hom, Over.mk_hom, specStruct, Category.id_comp]
    rw [← Spec.map_comp]
    congr 1
    ext x
    simp [IsScalarTower.algebraMap_apply k A A'])

/-- The morphism `Spec A' ⟶ X × Spec A` over `Spec A` attached to a point `a ∈ X(A')`
(adjunction `Over.map ⊣ Over.pullback`). -/
def liftPt {A' : Type u} [CommRing A'] [Algebra k A'] [Algebra A A'] [IsScalarTower k A A']
    {X : Over (Spec (CommRingCat.of k))} (a : constPts X A') :
    (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap A A'))) : Over (Spec (CommRingCat.of A))) ⟶
      (baseChangeFun k A).obj X :=
  (Over.mapPullbackAdj (specStruct k A)).homEquiv _ _ (prHom A A' ≫ a)

/-- The evaluation of a morphism `ψ : X × U ⟶ 𝒥` of `U = Spec A`-schemes on a point
`a ∈ X(A')` (for `A'` an `A`-algebra compatible with `k`): `ψ(a) ∈ 𝒥(A')`. -/
def evalAt {A' : Type u} [CommRing A'] [Algebra k A'] [Algebra A A'] [IsScalarTower k A A']
    {X : Over (Spec (CommRingCat.of k))} {J : Over (Spec (CommRingCat.of A))} [GrpObj J]
    (ψ : (baseChangeFun k A).obj X ⟶ J) (a : constPts X A') : PtsAt J (algebraMap A A') :=
  liftPt a ≫ ψ

/-- functoriality of `X(−)` in the `k`-algebra. -/
def constPtsMap {X : Over (Spec (CommRingCat.of k))} {A₁ A₂ : Type u} [CommRing A₁] [Algebra k A₁]
    [CommRing A₂] [Algebra k A₂] (f : A₁ →ₐ[k] A₂) (a : constPts X A₁) : constPts X A₂ :=
  let pr : (Over.mk (specStruct k A₂) : Over (Spec (CommRingCat.of k))) ⟶
      Over.mk (specStruct k A₁) :=
    Over.homMk (Spec.map (CommRingCat.ofHom f.toRingHom)) (by
      simp only [Over.mk_hom, specStruct]
      rw [← Spec.map_comp]
      congr 1
      ext x
      simp)
  pr ≫ a

/-- `traceAt`: the image `τ(a) ∈ 𝒥(A ⊗_k Ω)` of `a ∈ B(Ω)`. -/
def traceAt {Ω : Type u} [Field Ω] [Algebra k Ω] (B : Over (Spec (CommRingCat.of k)))
    (J : Over (Spec (CommRingCat.of A))) [GrpObj J]
    (τ : (baseChangeFun k A).obj B ⟶ J) (a : constPts B Ω) :
    PtsAt J (baseChangeHom (k := k) (A := A) Ω) :=
  evalAt (A' := TensorProduct k A Ω) τ
    (constPtsMap (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := Ω)) a)

end KLOS.Descent

end
