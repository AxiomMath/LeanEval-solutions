module

public import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.AbelianVariety
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.IntermediateField.Basic

set_option maxSynthPendingDepth 3

/-!
# Definitions for weak Mordell–Weil (cluster `B-MWweak`)

* `Pts A E`: the group `A(E)` of `E`-valued points of a commutative group scheme `A` over `Spec K`,
  for a field extension `E/K`, as `K`-morphisms `Spec E ⟶ A`;
* `Pts.map φ`: functoriality in `E`, and the action of `E ≃ₐ[K] E` on `A(E)`;
* `Gsq R`, `Usq R`: the "square classes unramified in codimension one over `R`" (Kummer theory);
* `UnramifiedInCodimOne R F`: a field extension `F/K` is étale over every height-one localisation
  of `R`.

See `blueprint/B-MWweak.md`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.MordellWeil.Weak

/-! ### Points of a group scheme over a field extension -/

/-- `Spec E` as a scheme over `Spec K`. -/
abbrev ptsOver (K E : Type u) [Field K] [Field E] [Algebra K E] : Over (Spec (.of K)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K E)))

variable {K : Type u} [Field K] (A : Over (Spec (.of K))) [GrpObj A]

/-- The group `A(E)` of `E`-points of `A`, i.e. `K`-morphisms `Spec E ⟶ A`. -/
abbrev Pts (E : Type u) [Field E] [Algebra K E] : Type u := Additive (ptsOver K E ⟶ A)

/-- `Spec` of a `K`-algebra map `E →ₐ[K] F`, as a morphism over `Spec K`. -/
def ptsOverMap {E F : Type u} [Field E] [Field F] [Algebra K E] [Algebra K F] (φ : E →ₐ[K] F) :
    ptsOver K F ⟶ ptsOver K E :=
  Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom)) (by
    simp only [Over.mk_hom]; rw [← Spec.map_comp]; congr 1
    ext x; exact φ.commutes x)

variable {A}

/-- Functoriality of `A(E)` in the extension `E`. -/
def Pts.map {E F : Type u} [Field E] [Field F] [Algebra K E] [Algebra K F] (φ : E →ₐ[K] F) :
    Pts A E →+ Pts A F where
  toFun x := Additive.ofMul (ptsOverMap φ ≫ Additive.toMul x)
  map_zero' := by
    refine congrArg Additive.ofMul ?_
    change ptsOverMap φ ≫ (toUnit _ ≫ η[A]) = toUnit _ ≫ η[A]
    rw [← Category.assoc]; congr 1; exact Subsingleton.elim _ _
  map_add' x y := by
    refine congrArg Additive.ofMul ?_
    exact MonObj.comp_mul (ptsOverMap φ) (Additive.toMul x) (Additive.toMul y)

theorem ptsOverMap_id (E : Type u) [Field E] [Algebra K E] :
    ptsOverMap (AlgHom.id K E) = 𝟙 _ := by
  ext1
  change Spec.map (CommRingCat.ofHom (RingHom.id E)) = 𝟙 _
  rw [CommRingCat.ofHom_id, Spec.map_id]

theorem ptsOverMap_comp {E F G : Type u} [Field E] [Field F] [Field G] [Algebra K E] [Algebra K F]
    [Algebra K G] (φ : E →ₐ[K] F) (ψ : F →ₐ[K] G) :
    ptsOverMap (ψ.comp φ) = ptsOverMap ψ ≫ ptsOverMap φ := by
  ext1
  change Spec.map (CommRingCat.ofHom (ψ.comp φ).toRingHom) =
    Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ Spec.map (CommRingCat.ofHom φ.toRingHom)
  rw [← Spec.map_comp]; rfl

theorem Pts.map_map {E F G : Type u} [Field E] [Field F] [Field G] [Algebra K E] [Algebra K F]
    [Algebra K G] (φ : E →ₐ[K] F) (ψ : F →ₐ[K] G) (x : Pts A E) :
    Pts.map ψ (Pts.map φ x) = Pts.map (ψ.comp φ) x := by
  change Additive.ofMul (ptsOverMap ψ ≫ ptsOverMap φ ≫ _) = Additive.ofMul (ptsOverMap (ψ.comp φ) ≫ _)
  rw [ptsOverMap_comp, Category.assoc]

theorem Pts.map_id {E : Type u} [Field E] [Algebra K E] (x : Pts A E) :
    Pts.map (AlgHom.id K E) x = x := by
  change Additive.ofMul (ptsOverMap (AlgHom.id K E) ≫ _) = _
  rw [ptsOverMap_id, Category.id_comp]; rfl

/-- The Galois group of `E/K` acts on `A(E)` by `g • x = x ∘ Spec g`. -/
instance galoisAction (E : Type u) [Field E] [Algebra K E] :
    DistribMulAction (E ≃ₐ[K] E) (Pts A E) where
  smul g x := Pts.map g.toAlgHom x
  one_smul x := Pts.map_id x
  mul_smul g h x := by
    change Pts.map (g * h).toAlgHom x = Pts.map g.toAlgHom (Pts.map h.toAlgHom x)
    rw [Pts.map_map]; rfl
  smul_zero g := map_zero _
  smul_add g x y := map_add _ x y

theorem galoisAction_smul_def {E : Type u} [Field E] [Algebra K E] (g : E ≃ₐ[K] E) (x : Pts A E) :
    g • x = Pts.map g.toAlgHom x := rfl

/-- The stabiliser of a point `Q ∈ A(Kb)` in `Gal(Kb/K')`, for an intermediate field `K'`
(`Gal(Kb/K')` acts through its inclusion into `Gal(Kb/K)`). -/
def stabSub (Kb : Type u) [Field Kb] [Algebra K Kb] (K' : IntermediateField K Kb) (Q : Pts A Kb) :
    Subgroup (Kb ≃ₐ[K'] Kb) :=
  (MulAction.stabilizer (Kb ≃ₐ[K] Kb) Q).comap (AlgEquiv.restrictScalarsHom K)

end KLOS.MordellWeil.Weak

end
