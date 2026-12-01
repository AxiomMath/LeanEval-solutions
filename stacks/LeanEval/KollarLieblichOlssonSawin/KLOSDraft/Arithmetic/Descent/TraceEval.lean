module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceSpread
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceDefs
public import Mathlib.RingTheory.Jacobson.Artinian

set_option maxSynthPendingDepth 3

/-!
# D5b: calculus of `evalAt`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CartesianMonoidalCategory KLOS.Neron.Spec

universe u

namespace KLOS.Descent

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A]
  {A' : Type u} [CommRing A'] [Algebra k A'] [Algebra A A'] [IsScalarTower k A A']

theorem liftPt_comp {X Y : Over (Spec (CommRingCat.of k))} (a : constPts X A') (f : X ⟶ Y) :
    liftPt (A := A) (a ≫ f) = liftPt (A := A) a ≫ (baseChangeFun k A).map f := by
  unfold liftPt
  rw [← Category.assoc, ← Adjunction.homEquiv_naturality_right]

theorem evalAt_map {X Y : Over (Spec (CommRingCat.of k))} {J : Over (Spec (CommRingCat.of A))}
    [GrpObj J] (f : X ⟶ Y) (ψ : (baseChangeFun k A).obj Y ⟶ J) (a : constPts X A') :
    evalAt ((baseChangeFun k A).map f ≫ ψ) a = evalAt ψ (a ≫ f) := by
  unfold evalAt
  rw [liftPt_comp, Category.assoc]

/-- group structure on morphisms into a group object. -/
instance homGroup (Y J : Over (Spec (CommRingCat.of A))) [GrpObj J] : Group (Y ⟶ J) := Hom.group

/-- `ψ ↦ ψ(a)` is a homomorphism of groups. -/
def evalAtHom {X : Over (Spec (CommRingCat.of k))} {J : Over (Spec (CommRingCat.of A))} [GrpObj J]
    (a : constPts X A') : ((baseChangeFun k A).obj X ⟶ J) →* PtsAt J (algebraMap A A') where
  toFun ψ := evalAt ψ a
  map_one' := by simp [evalAt, Hom.one_def]
  map_mul' s t := by
    simp [evalAt, Hom.mul_def, ← Category.assoc, CartesianMonoidalCategory.comp_lift]

theorem evalAt_toUnit {X : Over (Spec (CommRingCat.of k))} {J : Over (Spec (CommRingCat.of A))}
    [GrpObj J] (g : Sections J) (a : constPts X A') :
    evalAt (A := A) (CartesianMonoidalCategory.toUnit _ ≫ g : (baseChangeFun k A).obj X ⟶ J) a =
      PtsAt.ofSection J (algebraMap A A') g := by
  unfold evalAt PtsAt.ofSection
  simp only [MonoidHom.coe_mk, OneHom.coe_mk]
  rw [← Category.assoc]
  congr 1
  exact toUnit_unique _ _

theorem evalAt_natural {A'' : Type u} [CommRing A''] [Algebra k A''] [Algebra A A'']
    [IsScalarTower k A A''] (ρ : A' →ₐ[k] A'') (hρ : ρ.toRingHom.comp (algebraMap A A') =
      algebraMap A A'')
    {X : Over (Spec (CommRingCat.of k))} {J : Over (Spec (CommRingCat.of A))} [GrpObj J]
    (ψ : (baseChangeFun k A).obj X ⟶ J) (a : constPts X A') :
    PtsAt.map J ρ.toRingHom hρ (evalAt ψ a) = evalAt ψ (constPtsMap ρ a) := by
  have key : ptsHom (A := A) ρ.toRingHom hρ ≫ liftPt (A := A) a =
      liftPt (A := A) (constPtsMap ρ a) := by
    unfold liftPt
    rw [← Adjunction.homEquiv_naturality_left]
    congr 1
  unfold evalAt
  show ptsHom (A := A) ρ.toRingHom hρ ≫ (liftPt a ≫ ψ) = _
  rw [← Category.assoc, key]

theorem liftPt_left_fst {A' : Type u} [CommRing A'] [Algebra k A'] [Algebra A A'] [IsScalarTower k A A']
    {X : Over (Spec (CommRingCat.of k))} (a : constPts X A') :
    (liftPt (A := A) a).left ≫ pullback.fst X.hom (specStruct k A) = a.left := by
  simp [liftPt, Over.mapPullbackAdj, prHom]
  all_goals (exact pullback.lift_fst _ _ _)

theorem liftPt_left_snd {A' : Type u} [CommRing A'] [Algebra k A'] [Algebra A A'] [IsScalarTower k A A']
    {X : Over (Spec (CommRingCat.of k))} (a : constPts X A') :
    (liftPt (A := A) a).left ≫ pullback.snd X.hom (specStruct k A) =
      Spec.map (CommRingCat.ofHom (algebraMap A A')) := by
  simp [liftPt, Over.mapPullbackAdj, prHom]
  all_goals (exact pullback.lift_snd _ _ _)


/-- Every point `s' ∈ J(A ⊗ R)` is `ψ(universal point)` for a morphism `ψ : Spec R × U ⟶ J`. -/
theorem exists_evalAt_eq (R : Type u) [CommRing R] [Algebra k R]
    {J : Over (Spec (CommRingCat.of A))} [GrpObj J]
    (s' : PtsAt J (algebraMap A (TensorProduct k A R))) :
    ∃ ψ : (baseChangeFun k A).obj (Over.mk (specStruct k R)) ⟶ J,
      evalAt (A' := TensorProduct k A R) ψ
        (constPtsMap (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := R))
          (𝟙 (Over.mk (specStruct k R)))) = s' := by
  let g := liftPt (A := A) (A' := TensorProduct k A R)
    (constPtsMap (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := R))
      (𝟙 (Over.mk (specStruct k R))))
  have hg : IsIso g.left := by
    have e : g.left = ((pullbackSpecIso k A R).symm ≪≫ pullbackSymmetry _ _).hom := by
      apply pullback.hom_ext
      · rw [liftPt_left_fst]
        have h1 := pullbackSymmetry_hom_comp_fst (Spec.map (CommRingCat.ofHom (algebraMap k A)))
          (Spec.map (CommRingCat.ofHom (algebraMap k R)))
        have h2 := pullbackSpecIso_inv_snd k A R
        change _ = ((pullbackSpecIso k A R).inv ≫ (pullbackSymmetry _ _).hom) ≫
          pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k R)))
            (Spec.map (CommRingCat.ofHom (algebraMap k A)))
        rw [Category.assoc, h1, h2]
        rfl
      · rw [liftPt_left_snd]
        have h1 := pullbackSymmetry_hom_comp_snd (Spec.map (CommRingCat.ofHom (algebraMap k A)))
          (Spec.map (CommRingCat.ofHom (algebraMap k R)))
        have h2 := pullbackSpecIso_inv_fst k A R
        change _ = ((pullbackSpecIso k A R).inv ≫ (pullbackSymmetry _ _).hom) ≫
          pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k R)))
            (Spec.map (CommRingCat.ofHom (algebraMap k A)))
        rw [Category.assoc, h1, h2]
    rw [e]; exact Iso.isIso_hom _
  haveI : IsIso ((Over.forget _).map g) := hg
  haveI : IsIso g := isIso_of_reflects_iso g (Over.forget _)
  exact ⟨inv g ≫ s', by simp [evalAt, g]⟩

theorem liftPt_mul {B : Over (Spec (CommRingCat.of k))} [GrpObj B] (a b : constPts B A') :
    liftPt (A := A) (a * b) = liftPt (A := A) a * liftPt (A := A) b := by
  unfold liftPt
  simp only [Hom.mul_def, Adjunction.homEquiv_unit]
  rw [← Category.assoc, comp_lift]
  simp only [Functor.map_comp, ← Category.assoc, comp_lift]
  have hm : (MonObj.mul : (baseChangeFun k A).obj B ⊗ (baseChangeFun k A).obj B ⟶
      (baseChangeFun k A).obj B) = Functor.LaxMonoidal.μ (baseChangeFun k A) B B ≫
        (baseChangeFun k A).map MonObj.mul := rfl
  rw [hm, ← Functor.Monoidal.lift_μ]
  simp only [Category.assoc, comp_lift, Functor.map_comp]
  rw [← Category.assoc, comp_lift]


theorem evalAt_mul_pt {B : Over (Spec (CommRingCat.of k))} [GrpObj B]
    {J : Over (Spec (CommRingCat.of A))} [GrpObj J]
    (τ : (baseChangeFun k A).obj B ⟶ J) [IsMonHom τ] (a b : constPts B A') :
    evalAt τ (a * b) = evalAt τ a * evalAt τ b := by
  unfold evalAt
  rw [liftPt_mul]
  exact MonObj.mul_comp _ _ _

theorem evalAt_pow_pt {B : Over (Spec (CommRingCat.of k))} [GrpObj B]
    {J : Over (Spec (CommRingCat.of A))} [GrpObj J]
    (τ : (baseChangeFun k A).obj B ⟶ J) [IsMonHom τ] (a : constPts B A') (n : ℕ) (hn : 0 < n) :
    evalAt τ (a ^ n) = evalAt τ a ^ n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih => rw [pow_succ, evalAt_mul_pt, ih, pow_succ]

/-- Nullstellensatz: a nonzero finitely generated algebra over an algebraically closed field has a
rational point. -/
theorem exists_algHom_of_finiteType (k R : Type*) [Field k] [IsAlgClosed k] [CommRing R]
    [Algebra k R] [Algebra.FiniteType k R] [Nontrivial R] : Nonempty (R →ₐ[k] k) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  haveI := hm
  letI : Field (R ⧸ m) := Ideal.Quotient.field m
  haveI : Algebra.FiniteType k (R ⧸ m) := Algebra.FiniteType.trans (S := R) inferInstance inferInstance
  haveI : Module.Finite k (R ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (R ⧸ m)
  have hs : Function.Surjective (algebraMap k (R ⧸ m)) :=
    fun x => by
      have hi : IsIntegral k x := Algebra.IsIntegral.isIntegral x
      have hdeg := IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hi)
      have : (minpoly k x).natDegree = 1 := Polynomial.natDegree_eq_of_degree_eq_some hdeg
      obtain ⟨y, hy⟩ := minpoly.natDegree_eq_one_iff.mp this
      exact ⟨y, hy⟩
  let e : k ≃ₐ[k] R ⧸ m := AlgEquiv.ofBijective (Algebra.ofId k (R ⧸ m))
    ⟨(algebraMap k (R ⧸ m)).injective, hs⟩
  exact ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m)⟩

section sec
variable {J : Over (Spec (CommRingCat.of A))} [GrpObj J]

theorem spec_algebraMap_self : Spec.map (CommRingCat.ofHom (algebraMap A A)) = 𝟙 (Spec (CommRingCat.of A)) := by
  rw [← Spec.map_id]; rfl

/-- `J(A) = Hom(Spec A, J)` over `Spec A`. -/
def ptsToSections (p : PtsAt J (algebraMap A A)) : Sections J :=
  Over.homMk p.left (by
    have := Over.w p
    simp only [Over.mk_hom] at this
    rw [this, spec_algebraMap_self]
    rfl)

theorem ofSection_ptsToSections (p : PtsAt J (algebraMap A A)) :
    PtsAt.ofSection J (algebraMap A A) (ptsToSections p) = p := by
  apply Over.OverMorphism.ext
  simp [PtsAt.ofSection, ptsToSections, spec_algebraMap_self]

end sec

theorem constPtsMap_comp_right {X Y : Over (Spec (CommRingCat.of k))} {A₁ A₂ : Type u} [CommRing A₁]
    [Algebra k A₁] [CommRing A₂] [Algebra k A₂] (f : A₁ →ₐ[k] A₂) (a : constPts X A₁)
    (γ : X ⟶ Y) : constPtsMap f a ≫ γ = constPtsMap f (a ≫ γ) := by
  unfold constPtsMap
  exact Category.assoc _ _ _

theorem constPtsMap_comp {X : Over (Spec (CommRingCat.of k))} {A₁ A₂ A₃ : Type u} [CommRing A₁]
    [Algebra k A₁] [CommRing A₂] [Algebra k A₂] [CommRing A₃] [Algebra k A₃]
    (f : A₁ →ₐ[k] A₂) (g : A₂ →ₐ[k] A₃) (a : constPts X A₁) :
    constPtsMap g (constPtsMap f a) = constPtsMap (g.comp f) a := by
  unfold constPtsMap
  rw [← Category.assoc]
  congr 1
  apply Over.OverMorphism.ext
  simp [← Spec.map_comp]
  rfl

end KLOS.Descent
end
