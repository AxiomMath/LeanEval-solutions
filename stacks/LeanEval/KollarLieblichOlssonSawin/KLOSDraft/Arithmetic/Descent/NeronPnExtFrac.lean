module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.NeronPnExtBC

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The field `K(x₁,…,xₙ) ⊇ k(x₁,…,xₙ)` and the tower maps of base changes
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KLOS.Neron Stacks.SheafOfModules KLOS.Ji

universe u

namespace KLOS.Descent.PnExt

section Frac

variable (k K : Type u) [Field k] [Field K] [Algebra k K] (n : ℕ)

theorem injective_mapFrac :
    Function.Injective ((algebraMap (MvPolynomial (Fin n) K)
      (FractionRing (MvPolynomial (Fin n) K))).comp
        (MvPolynomial.map (algebraMap k K) : MvPolynomial (Fin n) k →+* MvPolynomial (Fin n) K)) :=
  (IsFractionRing.injective _ _).comp (MvPolynomial.map_injective _ (algebraMap k K).injective)

/-- The ring map `k(x₁,…,xₙ) ⟶ K(x₁,…,xₙ)`. -/
def fracMap : FractionRing (MvPolynomial (Fin n) k) →+* FractionRing (MvPolynomial (Fin n) K) :=
  IsFractionRing.lift (injective_mapFrac k K n)

theorem fracMap_algebraMap (x : MvPolynomial (Fin n) k) :
    fracMap k K n (algebraMap _ _ x) =
      algebraMap (MvPolynomial (Fin n) K) _ (MvPolynomial.map (algebraMap k K) x) :=
  IsFractionRing.lift_algebraMap _ x

instance fracAlgebra :
    Algebra (FractionRing (MvPolynomial (Fin n) k)) (FractionRing (MvPolynomial (Fin n) K)) :=
  (fracMap k K n).toAlgebra

theorem algebraMap_frac_eq :
    algebraMap (FractionRing (MvPolynomial (Fin n) k)) (FractionRing (MvPolynomial (Fin n) K)) =
      fracMap k K n := rfl

instance fracTower : IsScalarTower k (FractionRing (MvPolynomial (Fin n) k))
    (FractionRing (MvPolynomial (Fin n) K)) :=
  IsScalarTower.of_algebraMap_eq fun x => by
    rw [algebraMap_frac_eq, IsScalarTower.algebraMap_apply k (MvPolynomial (Fin n) k)
      (FractionRing (MvPolynomial (Fin n) k)) x, fracMap_algebraMap]
    rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin n) K)
      (FractionRing (MvPolynomial (Fin n) K)) x]
    congr 1
    simp [MvPolynomial.algebraMap_eq]

end Frac

section Tower

variable {k k₁ K K₁ : Type u} [Field k] [Field k₁] [Field K] [Field K₁] [Algebra k k₁]
  [Algebra k K] [Algebra k₁ K₁] [Algebra K K₁] [Algebra k K₁] [IsScalarTower k k₁ K₁]
  [IsScalarTower k K K₁]

theorem specExt_tower : specExt K K₁ ≫ specExt k K = specExt k₁ K₁ ≫ specExt k k₁ := by
  unfold specExt
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
  rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]

variable {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k₁)} {sY : Y ⟶ Spec (.of k)}

/-- The map `X_{K₁} ⟶ Y_K` induced by `g : X ⟶ Y` over `Spec k ← Spec k₁`, for a tower
`k ⊆ k₁`, `K ⊆ K₁`. -/
def bcGen (g : X ⟶ Y) (hg : g ≫ sY = sX ≫ specExt k k₁) : bcK K₁ sX ⟶ bcK K sY :=
  pullback.lift (pullback.fst _ _ ≫ g) (pullback.snd _ _ ≫ specExt K K₁) (by
    rw [Category.assoc, hg, Category.assoc, specExt_tower (k := k) (k₁ := k₁) (K := K) (K₁ := K₁),
      ← Category.assoc, pullback.condition, Category.assoc])

@[reassoc (attr := simp)]
theorem bcGen_fst (g : X ⟶ Y) (hg : g ≫ sY = sX ≫ specExt k k₁) :
    bcGen (K := K) (K₁ := K₁) g hg ≫ pullback.fst sY (specExt k K) =
      pullback.fst sX (specExt k₁ K₁) ≫ g :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem bcGen_snd (g : X ⟶ Y) (hg : g ≫ sY = sX ≫ specExt k k₁) :
    bcGen (K := K) (K₁ := K₁) g hg ≫ pullback.snd sY (specExt k K) =
      pullback.snd sX (specExt k₁ K₁) ≫ specExt K K₁ :=
  pullback.lift_snd _ _ _

theorem bcMap_bcGen_eq {X0 X1 Y Y2 : Scheme.{u}} {s0 : X0 ⟶ Spec (.of k₁)}
    {s1 : X1 ⟶ Spec (.of k₁)} {sY : Y ⟶ Spec (.of k)} {sY2 : Y2 ⟶ Spec (.of k)}
    (f : X0 ⟶ X1) (hf : f ≫ s1 = s0) (g : X1 ⟶ Y) (hg : g ≫ sY = s1 ≫ specExt k k₁)
    (f' : X0 ⟶ Y2) (hf' : f' ≫ sY2 = s0 ≫ specExt k k₁) (σ : Y2 ⟶ Y) (hσ : σ ≫ sY = sY2)
    (hfg : f ≫ g = f' ≫ σ) :
    bcMap K₁ f hf ≫ bcGen (K := K) g hg = bcGen (K := K) f' hf' ≫ bcMap K σ hσ := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, bcGen_fst, bcMap_fst_assoc, bcMap_fst, bcGen_fst_assoc,
      hfg]
  · rw [Category.assoc, Category.assoc, bcGen_snd, bcMap_snd_assoc, bcMap_snd, bcGen_snd]

end Tower

end KLOS.Descent.PnExt

end
