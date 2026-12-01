module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSheaf.Algebra
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.TorsorCharacter
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSheaf.Frobenius
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Node K1 (spike): the Kummer character `π₁(X) → kˣ` of the torsor `z^{q-1} = f`

(BLUEPRINT-CS.md, node K1a/K1b.)  Let `k = 𝔽_q` be a finite field, `A` a `k`-algebra and
`f ∈ Aˣ`.  The algebra `A[z]/(z^{q-1} - f)` is finite (the polynomial is monic) and étale
(`z · d/dz = (q-1) z^{q-1} = -(f + …)` is a unit since `q = 0` in `A`), and `kˣ = μ_{q-1}` acts on
it by `z ↦ u z`, simply transitively on every geometric fibre.  Following the Artin–Schreier
analogue `Stacks.ArtinSchreier.torsorCover` this gives a `TorsorCover (Spec A) (Additive kˣ)`,
hence a continuous character `φ_f : π₁(Spec A, x̄) → kˣ`.

Scope: `X = Spec A` is affine (this is all that is needed for the open subscheme of `𝔸²` in the
application); the general-scheme version would glue these covers (or pull back the Kummer cover
of `𝔾_m` along `f : X → 𝔾_m`).

## Main definitions

* `DirichletWeylBound.CharSum.Kummer.KRing`: the algebra `A[z]/(z^{q-1} - f)`.
* `DirichletWeylBound.CharSum.Kummer.cover`, `coverScale`, `torsorCover`.
* `DirichletWeylBound.CharSum.Kummer.character`: `φ_f : π₁(Spec A, x̄) →* kˣ`.

## Main results

* `DirichletWeylBound.CharSum.Kummer.continuous_character`.
* `DirichletWeylBound.CharSum.Kummer.smul_eq_character`: `σ • p = χ(σ) · p` on the fibre.

## What the Frobenius computation (K1c) will need

For a degree-one closed point `y` (a `k`-algebra map `A → k`), `φ_f(Frob_y) = f(y)^{±1}`.
Template: `FundamentalGroup/CharacterTorsorFrobenius.lean` and
`EtaleCohomology/ArtinSchreierSheaf/Frobenius.lean`.  Needed: (1) `smul_eq_character` (here) to
read `φ_f(σ)` off any single fibre point `p`; (2) the geometric Frobenius acts on the fibre over
`y` (whose points are the roots `z ∈ k̄` of `z^{q-1} = f(y)`) by `z ↦ z^q`
(the fibre functor identification `fiberRoot`/`fiberRingHom` here, and the corresponding lemma in
`CharacterTorsorFrobenius`); (3) `z^q = f(y) z` (`root_pow_card`-type lemma, `KRing.root_pow`
below) so `Frob z = f(y) z = τ_{f(y)} z`; (4) transport of base point along the path
`etaleFundamentalGroupMulEquiv` (`TorsorCover.character_etaleFundamentalGroupMulEquiv`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial TensorProduct

universe u

namespace DirichletWeylBound.CharSum.Kummer

variable (k : Type u) [Field k] [Fintype k] {A : Type u} [CommRing A] [Algebra k A] (f : Aˣ)

/-- The Kummer polynomial `z^{q-1} - f` over a `𝔽_q`-algebra `A`. -/
def poly : A[X] := Polynomial.X ^ (Fintype.card k - 1) - Polynomial.C (f : A)

omit [Algebra k A] in
theorem card_sub_one_ne_zero : Fintype.card k - 1 ≠ 0 := by
  have := Fintype.one_lt_card (α := k)
  omega

omit [Algebra k A] in
/-- The Kummer polynomial is monic. -/
theorem monic_poly : (poly k f).Monic :=
  monic_X_pow_sub_C _ (card_sub_one_ne_zero k)

/-- `X · (z^{q-1} - f)' + (z^{q-1} - f) = -f`, because `q = 0` in `A`. -/
theorem X_mul_derivative_poly_add :
    Polynomial.X * derivative (poly k f) + poly k f = -C (f : A) := by
  have hq : ((Fintype.card k - 1 : ℕ) : A) = -1 := by
    rw [Nat.cast_sub (Fintype.one_lt_card (α := k)).le, Stacks.ArtinSchreier.card_cast_eq_zero,
      Nat.cast_one, zero_sub]
  have h1 : (Polynomial.X : A[X]) * Polynomial.X ^ (Fintype.card k - 1 - 1) = Polynomial.X ^
    (Fintype.card k - 1) := by
    rw [← pow_succ']
    congr 1
    have := card_sub_one_ne_zero k
    omega
  rw [poly, derivative_sub, derivative_X_pow, derivative_C, sub_zero, hq]
  have : Polynomial.X * (C (-1 : A) * Polynomial.X ^ (Fintype.card k - 1 - 1)) = -Polynomial.X ^
    (Fintype.card k - 1) := by
    rw [mul_left_comm, h1, C_neg, C_1]; ring
  rw [this]
  ring

/-- The Kummer polynomial with the unit `1` is a standard étale pair. -/
def standardEtalePair : StandardEtalePair A where
  f := poly k f
  monic_f := monic_poly k f
  g := 1
  cond := by
    refine ⟨-C ((f⁻¹ : Aˣ) : A) * Polynomial.X, -C ((f⁻¹ : Aˣ) : A), 0, ?_⟩
    have hC : C ((f⁻¹ : Aˣ) : A) * C (f : A) = 1 := by
      rw [← C_mul]; simp
    have h := X_mul_derivative_poly_add k f
    linear_combination (-C ((f⁻¹ : Aˣ) : A)) * h + hC

/-- The Kummer algebra `A[z]/(z^{q-1} - f)`. -/
abbrev KRing := AdjoinRoot (poly k f)

/-- The Kummer algebra is the standard étale algebra of `standardEtalePair`. -/
def ringEquiv : (standardEtalePair k f).Ring ≃ₐ[A] KRing k f :=
  (standardEtalePair k f).equivAwayAdjoinRoot.trans
    ((IsLocalization.atUnits (KRing k f) (Submonoid.powers (AdjoinRoot.mk (poly k f) (1 : A[X])))
      (S := Localization.Away (AdjoinRoot.mk (poly k f) (1 : A[X]))) (by
        rintro _ ⟨n, rfl⟩
        change IsUnit ((AdjoinRoot.mk (poly k f) (1 : A[X])) ^ n)
        rw [map_one, one_pow]
        exact isUnit_one)).symm.restrictScalars A)

/-- **The Kummer algebra is étale.** -/
instance etale_ring : Algebra.Etale A (KRing k f) :=
  haveI := Algebra.IsStandardEtale.of_equiv (ringEquiv k f)
  inferInstance

/-- **The Kummer algebra is finite**, `z^{q-1} - f` being monic. -/
instance finite_ring : Module.Finite A (KRing k f) :=
  (AdjoinRoot.powerBasis' (monic_poly k f)).finite

omit [Algebra k A] in
omit [Field k] in
/-- The root `z` satisfies `z^{q-1} = f`. -/
theorem root_pow :
    (AdjoinRoot.root (poly k f)) ^ (Fintype.card k - 1) = algebraMap A (KRing k f) f := by
  have h := AdjoinRoot.eval₂_root (poly k f)
  rw [poly, eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at h
  exact h

omit [Algebra k A] in
/-- The root `z` is a unit of the Kummer algebra. -/
theorem isUnit_root : IsUnit (AdjoinRoot.root (poly k f)) := by
  have h : IsUnit ((AdjoinRoot.root (poly k f)) ^ (Fintype.card k - 1)) := by
    rw [root_pow]; exact f.isUnit.map _
  exact (isUnit_pow_iff (card_sub_one_ne_zero k)).1 h

/-! ### The scaling action of `kˣ` -/

/-- **The scaling `z ↦ u z` by `u ∈ kˣ`**, an `A`-algebra endomorphism of the Kummer algebra. -/
def scale (u : kˣ) : KRing k f →ₐ[A] KRing k f :=
  AdjoinRoot.liftAlgHom (poly k f) (Algebra.ofId A (KRing k f))
    (algebraMap k (KRing k f) u * AdjoinRoot.root (poly k f)) (by
      change eval₂ _ _ (Polynomial.X ^ (Fintype.card k - 1) - C (f : A)) = 0
      rw [eval₂_sub, eval₂_X_pow, eval₂_C, mul_pow, ← map_pow,
        FiniteField.pow_card_sub_one_eq_one _ u.ne_zero, map_one, one_mul, root_pow]
      change _ - algebraMap A (KRing k f) f = 0
      exact sub_self _)

/-- The scaling by `u` sends the root `z` to `u z`. -/
@[simp]
theorem scale_root (u : kˣ) :
    scale k f u (AdjoinRoot.root (poly k f)) =
      algebraMap k (KRing k f) u * AdjoinRoot.root (poly k f) :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

theorem scale_algebraMap_k (u : kˣ) (a : k) :
    scale k f u (algebraMap k (KRing k f) a) = algebraMap k (KRing k f) a := by
  rw [IsScalarTower.algebraMap_apply k A (KRing k f), AlgHom.commutes]

/-- The scaling by `1` is the identity. -/
theorem scale_one : scale k f 1 = AlgHom.id A (KRing k f) := by
  apply AdjoinRoot.algHom_ext
  simp

/-- Scaling is multiplicative. -/
theorem scale_mul (a b : kˣ) : scale k f (a * b) = (scale k f a).comp (scale k f b) := by
  apply AdjoinRoot.algHom_ext
  rw [scale_root, AlgHom.comp_apply, scale_root, map_mul (scale k f a), scale_root,
    scale_algebraMap_k, Units.val_mul, map_mul]
  ring

/-! ### The cover -/

/-- The structure morphism `Spec A[z]/(z^{q-1} - f) → Spec A`. -/
abbrev coverHom : Spec (.of (KRing k f)) ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A (KRing k f)))

instance isFinite_coverHom : IsFinite (coverHom k f) := by
  rw [IsFinite.SpecMap_iff]
  exact RingHom.finite_algebraMap.2 inferInstance

instance etale_coverHom : Etale (coverHom k f) := by
  rw [HasRingHomProperty.Spec_iff (P := @Etale)]
  exact RingHom.etale_algebraMap.2 inferInstance

/-- **The Kummer cover** `z^{q-1} = f` of `Spec A`, a finite étale cover. -/
def cover : FiniteEtaleOver (Spec (.of A)) :=
  MorphismProperty.Over.mk ⊤ (coverHom k f) ⟨inferInstance, inferInstance⟩

/-- The scaling `z ↦ u z` as an endomorphism of the cover over `Spec A`. -/
def coverScale (u : kˣ) : cover k f ⟶ cover k f :=
  MorphismProperty.Over.homMk (Spec.map (CommRingCat.ofHom (scale k f u).toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    ext x
    exact (scale k f u).commutes x)

theorem coverScale_one : coverScale k f 1 = 𝟙 _ := by
  ext : 1
  change Spec.map _ = 𝟙 _
  rw [scale_one]
  exact Spec.map_id _

theorem coverScale_mul (a b : kˣ) :
    coverScale k f (a * b) = coverScale k f a ≫ coverScale k f b := by
  ext : 1
  change Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp, scale_mul]
  rfl

/-! ### The cover is a `kˣ`-torsor -/

variable {k f}

/-- The ring homomorphism `A[z]/(z^{q-1} - f) → Ω` of a point of a geometric fibre. -/
def fiberRingHom {s : GeometricPoint (Spec (.of A))}
    (p : (finiteEtaleFiberFunctor s).obj (cover k f)) :
    CommRingCat.of (KRing k f) ⟶ .of s.residueField :=
  Spec.preimage p.1

theorem spec_map_fiberRingHom {s : GeometricPoint (Spec (.of A))}
    (p : (finiteEtaleFiberFunctor s).obj (cover k f)) : Spec.map (fiberRingHom p) = p.1 :=
  Spec.map_preimage _

/-- Points of a geometric fibre are determined by their ring homomorphisms. -/
theorem fiber_ext {s : GeometricPoint (Spec (.of A))}
    {p q : (finiteEtaleFiberFunctor s).obj (cover k f)} (h : fiberRingHom p = fiberRingHom q) :
    p = q := by
  apply Subtype.ext
  rw [← spec_map_fiberRingHom p, ← spec_map_fiberRingHom q, h]

/-- All points of a geometric fibre induce the same homomorphism on `A`. -/
theorem fiberRingHom_algebraMap {s : GeometricPoint (Spec (.of A))}
    (p q : (finiteEtaleFiberFunctor s).obj (cover k f)) (x : A) :
    (fiberRingHom p).hom (algebraMap A (KRing k f) x) =
      (fiberRingHom q).hom (algebraMap A (KRing k f) x) := by
  have h : CommRingCat.ofHom (algebraMap A (KRing k f)) ≫ fiberRingHom p =
      CommRingCat.ofHom (algebraMap A (KRing k f)) ≫ fiberRingHom q := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, spec_map_fiberRingHom, spec_map_fiberRingHom]
    exact p.2.trans q.2.symm
  exact congrArg (fun f => f.hom x) h

/-- The action of a scaling on the ring homomorphism of a fibre point. -/
theorem fiberRingHom_map_coverScale {s : GeometricPoint (Spec (.of A))} (u : kˣ)
    (p : (finiteEtaleFiberFunctor s).obj (cover k f)) :
    fiberRingHom ((finiteEtaleFiberFunctor s).map (coverScale k f u) p) =
      CommRingCat.ofHom (scale k f u).toRingHom ≫ fiberRingHom p := by
  apply Spec.map_injective
  rw [spec_map_fiberRingHom, Spec.map_comp, spec_map_fiberRingHom]
  rfl

/-- The value of the fibre point at the root `z`. -/
abbrev fiberRoot {s : GeometricPoint (Spec (.of A))}
    (p : (finiteEtaleFiberFunctor s).obj (cover k f)) : s.residueField :=
  (fiberRingHom p).hom (AdjoinRoot.root (poly k f))

theorem fiberRoot_pow {s : GeometricPoint (Spec (.of A))}
    (p : (finiteEtaleFiberFunctor s).obj (cover k f)) :
    fiberRoot p ^ (Fintype.card k - 1) = (fiberRingHom p).hom (algebraMap A (KRing k f) f) := by
  rw [fiberRoot, ← map_pow, root_pow]

theorem fiberRoot_ne_zero {s : GeometricPoint (Spec (.of A))}
    (p : (finiteEtaleFiberFunctor s).obj (cover k f)) : fiberRoot p ≠ 0 :=
  ((isUnit_root k f).map (fiberRingHom p).hom).ne_zero

/-- **The Kummer cover is a `kˣ`-torsor**: `kˣ` acts simply transitively on every geometric
fibre, the roots of `z^{q-1} = f(s̄)` differing by `(q-1)`-st roots of unity. -/
theorem existsUnique_map_coverScale (s : GeometricPoint (Spec (.of A)))
    (p q : (finiteEtaleFiberFunctor s).obj (cover k f)) :
    ∃! a : Additive kˣ,
      (finiteEtaleFiberFunctor s).map (coverScale k f (Additive.toMul a)) p = q := by
  let : Algebra k s.residueField :=
    ((fiberRingHom p).hom.comp (algebraMap k (KRing k f))).toAlgebra
  have hk : ∀ a : k,
      (fiberRingHom p).hom (algebraMap k (KRing k f) a) = algebraMap k s.residueField a :=
    fun _ => rfl
  have hval : ∀ u : kˣ, fiberRoot ((finiteEtaleFiberFunctor s).map (coverScale k f u) p) =
      algebraMap k s.residueField u * fiberRoot p := fun u => by
    rw [fiberRoot, fiberRingHom_map_coverScale]
    change (fiberRingHom p).hom (scale k f u (AdjoinRoot.root (poly k f))) = _
    rw [scale_root, map_mul, hk]
  have hp0 := fiberRoot_ne_zero p
  have hq0 := fiberRoot_ne_zero q
  have hpow : (fiberRoot q / fiberRoot p) ^ (Fintype.card k - 1) = 1 := by
    rw [div_pow, fiberRoot_pow, fiberRoot_pow, fiberRingHom_algebraMap q p]
    refine div_self ?_
    exact ((f.isUnit.map (algebraMap A (KRing k f))).map (fiberRingHom p).hom).ne_zero
  have hd : (fiberRoot q / fiberRoot p) ^ Fintype.card k = fiberRoot q / fiberRoot p := by
    have hq := Fintype.one_lt_card (α := k)
    rw [show Fintype.card k = (Fintype.card k - 1) + 1 by omega, pow_succ, hpow, one_mul]
  obtain ⟨a, ha⟩ := Stacks.ArtinSchreier.exists_algebraMap_eq_of_pow_card_eq k hd
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at ha
    exact (div_ne_zero hq0 hp0) ha.symm
  refine ⟨Additive.ofMul (Units.mk0 a ha0), ?_, fun b hb => ?_⟩
  · apply fiber_ext
    apply CommRingCat.hom_ext
    refine AdjoinRoot.ringHom_ext ?_ ?_
    · ext x
      rw [RingHom.comp_apply, RingHom.comp_apply, fiberRingHom_map_coverScale]
      change (fiberRingHom p).hom (scale k f _ (algebraMap A (KRing k f) x)) = _
      rw [AlgHom.commutes, fiberRingHom_algebraMap p q]
      rfl
    · change fiberRoot ((finiteEtaleFiberFunctor s).map _ p) = fiberRoot q
      rw [hval, toMul_ofMul, Units.val_mk0, ha]
      exact div_mul_cancel₀ _ hp0
  · have h := congrArg fiberRoot hb
    rw [hval] at h
    apply Additive.toMul.injective
    apply Units.ext
    apply (algebraMap k s.residueField).injective
    rw [toMul_ofMul, Units.val_mk0, ha, eq_div_iff hp0]
    exact h

variable (k f)

/-- **The Kummer cover as a torsor cover** with group `kˣ` (written additively). -/
def torsorCover [ConnectedSpace (Spec (.of A))] : TorsorCover (Spec (.of A)) (Additive kˣ) where
  cover := cover k f
  τ a := coverScale k f (Additive.toMul a)
  τ_zero := coverScale_one k f
  τ_add _a _b := coverScale_mul k f _ _
  existsUnique := existsUnique_map_coverScale

/-! ### The character `φ_f` -/

section Character

variable [ConnectedSpace (Spec (.of A))] (x : GeometricPoint (Spec (.of A)))
  (p₀ : (finiteEtaleFiberFunctor x).obj (cover k f))

/-- The identification `Multiplicative (Additive kˣ) ≃* kˣ`. -/
def mulEquiv : Multiplicative (Additive kˣ) ≃* kˣ where
  toFun a := Additive.toMul (Multiplicative.toAdd a)
  invFun u := Multiplicative.ofAdd (Additive.ofMul u)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- **The Kummer character** `φ_f : π₁(Spec A, x̄) →* kˣ` of the `μ_{q-1}`-torsor `z^{q-1} = f`,
read off at a point `p₀` of the fibre at `x̄`:  `σ • p₀ = φ_f(σ) · p₀`. -/
def character : EtaleFundamentalGroup (Spec (.of A)) x →* kˣ :=
  (mulEquiv (k := k)).toMonoidHom.comp ((torsorCover k f).character x p₀)

/-- **`σ ∈ π₁` moves every point of the fibre at `x̄` by `φ_f(σ)`.** -/
theorem smul_eq_character (σ : EtaleFundamentalGroup (Spec (.of A)) x)
    (p : (finiteEtaleFiberFunctor x).obj (cover k f)) :
    σ • p = (finiteEtaleFiberFunctor x).map (coverScale k f (character k f x p₀ σ)) p :=
  (torsorCover k f).smul_eq_character x p₀ σ p

/-- The character is determined by the action on any single point of the fibre. -/
theorem character_eq_of_smul (σ : EtaleFundamentalGroup (Spec (.of A)) x)
    (p : (finiteEtaleFiberFunctor x).obj (cover k f)) {u : kˣ}
    (h : σ • p = (finiteEtaleFiberFunctor x).map (coverScale k f u) p) :
    character k f x p₀ σ = u :=
  (torsorCover k f).character_eq_of_smul x p₀ σ p (a := Additive.ofMul u) h

/-- The character does not depend on the chosen fibre point. -/
theorem character_eq (p₁ : (finiteEtaleFiberFunctor x).obj (cover k f)) :
    character k f x p₀ = character k f x p₁ := by
  ext σ
  exact congrArg Units.val (character_eq_of_smul k f x p₁ σ p₀
    (smul_eq_character k f x p₀ σ p₀)).symm

/-- **The Kummer character is continuous** for the discrete topology on `kˣ`. -/
theorem continuous_character [TopologicalSpace kˣ] [DiscreteTopology kˣ] :
    Continuous (character k f x p₀) := by
  let : TopologicalSpace (Multiplicative (Additive kˣ)) := ⊥
  have : DiscreteTopology (Multiplicative (Additive kˣ)) := ⟨rfl⟩
  exact (continuous_of_discreteTopology
    (f := fun a : Multiplicative (Additive kˣ) => Additive.toMul (Multiplicative.toAdd a))).comp
    ((torsorCover k f).continuous_character x p₀)

end Character

/-! ### Sorried statements (merged from the former `KummerCharacter.lean`) -/

section Sorried

variable [ConnectedSpace (Spec (.of A))] (x : GeometricPoint (Spec (.of A)))

omit [ConnectedSpace ↥(Spec (CommRingCat.of A))] in
/-- A point of the fibre of the Kummer cover at the geometric point `x` exists (as `x̄` is
separably closed and `z^(q-1) - f` is separable). -/
theorem nonempty_fiber : Nonempty ((finiteEtaleFiberFunctor x).obj (cover k f)) := by
  let φ : A →+* x.residueField := (Spec.preimage x.hom).hom
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (φ (f : A))
    (Nat.pos_of_ne_zero (card_sub_one_ne_zero k))
  have hroot : eval₂ φ z (poly k f) = 0 := by
    rw [poly, eval₂_sub, eval₂_X_pow, eval₂_C, hz, sub_self]
  let ψ : KRing k f →+* x.residueField := AdjoinRoot.lift φ z hroot
  refine ⟨⟨Spec.map (CommRingCat.ofHom ψ), ?_⟩⟩
  change Spec.map (CommRingCat.ofHom ψ) ≫ coverHom k f = x.hom
  rw [← Spec.map_comp]
  have : CommRingCat.ofHom (algebraMap A (KRing k f)) ≫ CommRingCat.ofHom ψ =
      Spec.preimage x.hom := by
    ext a
    exact AdjoinRoot.lift_of hroot
  rw [this, Spec.map_preimage]

section Mul

variable {k f}

variable {B : Type u} [CommRing B] [Algebra A B] [Algebra.Etale A B] [Module.Finite A B]

/-- The finite étale cover `Spec B → Spec A` of a finite étale `A`-algebra. -/
def coverOfAlg (A : Type u) [CommRing A] (B : Type u) [CommRing B] [Algebra A B]
    [Algebra.Etale A B] [Module.Finite A B] : FiniteEtaleOver (Spec (.of A)) :=
  haveI : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap A B))) := by
    rw [IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.2 inferInstance
  haveI : Etale (Spec.map (CommRingCat.ofHom (algebraMap A B))) := by
    rw [HasRingHomProperty.Spec_iff (P := @Etale)]
    exact RingHom.etale_algebraMap.2 inferInstance
  MorphismProperty.Over.mk ⊤ (Spec.map (CommRingCat.ofHom (algebraMap A B)))
    ⟨inferInstance, inferInstance⟩

/-- The morphism of covers `Spec C → Spec B` induced by an `A`-algebra map `B → C`. -/
def coverOfAlgMap {C : Type u} [CommRing C] [Algebra A C] [Algebra.Etale A C]
    [Module.Finite A C] (φ : B →ₐ[A] C) : coverOfAlg A C ⟶ coverOfAlg A B :=
  MorphismProperty.Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    ext x
    exact φ.commutes x)

/-- `coverOfAlgMap` with target the Kummer cover. -/
def coverMapTo {C : Type u} [CommRing C] [Algebra A C] [Algebra.Etale A C]
    [Module.Finite A C] (φ : KRing k f →ₐ[A] C) : coverOfAlg A C ⟶ cover k f :=
  coverOfAlgMap φ

variable {x}

/-- The fibre point of `Spec B` given by a ring map `B → κ(x̄)` over `A`. -/
def fiberPt (ψ : B →+* x.residueField)
    (h : ∀ a, ψ (algebraMap A B a) = (Spec.preimage x.hom).hom a) :
    (finiteEtaleFiberFunctor x).obj (coverOfAlg A B) :=
  ⟨Spec.map (CommRingCat.ofHom ψ), by
    change Spec.map _ ≫ Spec.map _ = x.hom
    rw [← Spec.map_comp]
    have : CommRingCat.ofHom (algebraMap A B) ≫ CommRingCat.ofHom ψ =
        Spec.preimage x.hom := by
      ext a
      exact h a
    rw [this, Spec.map_preimage]⟩

omit [ConnectedSpace ↥(Spec (CommRingCat.of A))] in
theorem fiberRingHom_comp (p : (finiteEtaleFiberFunctor x).obj (cover k f)) (a : A) :
    (fiberRingHom p).hom (algebraMap A (KRing k f) a) = (Spec.preimage x.hom).hom a := by
  have h : CommRingCat.ofHom (algebraMap A (KRing k f)) ≫ fiberRingHom p =
      Spec.preimage x.hom := by
    apply Spec.map_injective
    rw [Spec.map_comp, spec_map_fiberRingHom, Spec.map_preimage]
    exact p.2
  exact congrArg (fun f => f.hom a) h

omit [ConnectedSpace ↥(Spec (CommRingCat.of A))] in
theorem fiberRingHom_map_algHom {C : Type u} [CommRing C] [Algebra A C] [Algebra.Etale A C]
    [Module.Finite A C] (φ : KRing k f →ₐ[A] C) (t : (finiteEtaleFiberFunctor x).obj
      (coverOfAlg A C)) :
    fiberRingHom ((finiteEtaleFiberFunctor x).map (coverMapTo φ) t) =
      CommRingCat.ofHom φ.toRingHom ≫ Spec.preimage t.1 := by
  apply Spec.map_injective
  rw [spec_map_fiberRingHom, Spec.map_comp]
  exact congrArg (fun h => h ≫ Spec.map (CommRingCat.ofHom φ.toRingHom))
    (Spec.map_preimage (t.1 : Spec (.of x.residueField) ⟶ Spec (.of C))).symm

theorem fiberRoot_map_algHom {C : Type u} [CommRing C] [Algebra A C] [Algebra.Etale A C]
    [Module.Finite A C] (φ : KRing k f →ₐ[A] C) (t : (finiteEtaleFiberFunctor x).obj
      (coverOfAlg A C)) :
    fiberRoot ((finiteEtaleFiberFunctor x).map (coverMapTo φ) t) =
      (Spec.preimage t.1).hom (φ (AdjoinRoot.root (poly k f))) := by
  rw [fiberRoot, fiberRingHom_map_algHom]
  rfl

theorem fiberRoot_map_coverScale (u : kˣ) (p : (finiteEtaleFiberFunctor x).obj (cover k f)) :
    fiberRoot ((finiteEtaleFiberFunctor x).map (coverScale k f u) p) =
      (Spec.preimage x.hom).hom (algebraMap k A u) * fiberRoot p := by
  rw [fiberRoot, fiberRingHom_map_coverScale]
  change (fiberRingHom p).hom (scale k f u (AdjoinRoot.root (poly k f))) = _
  rw [scale_root, map_mul, IsScalarTower.algebraMap_apply k A (KRing k f), fiberRingHom_comp]

theorem eq_map_coverScale_of_fiberRoot (u : kˣ) (p q : (finiteEtaleFiberFunctor x).obj (cover k f))
    (h : fiberRoot q = (Spec.preimage x.hom).hom (algebraMap k A u) * fiberRoot p) :
    q = (finiteEtaleFiberFunctor x).map (coverScale k f u) p := by
  apply fiber_ext
  apply CommRingCat.hom_ext
  refine AdjoinRoot.ringHom_ext ?_ ?_
  · ext a
    rw [RingHom.comp_apply, RingHom.comp_apply, fiberRingHom_map_coverScale]
    change _ = (fiberRingHom p).hom (scale k f _ (algebraMap A (KRing k f) a))
    rw [AlgHom.commutes]
    exact (fiberRingHom_comp q a).trans (fiberRingHom_comp p a).symm
  · rw [← fiberRoot_map_coverScale] at h
    exact h

omit [ConnectedSpace ↥(Spec (CommRingCat.of A))] in
/-- The fibre functor's map along a morphism of finite étale covers commutes with the action of
`π₁(X, x)` on fibres. -/
theorem smul_fiberFunctor_map [ConnectedSpace (Spec (.of A))] {Y Z : FiniteEtaleOver (Spec (.of A))}
    (h : Y ⟶ Z) (σ : EtaleFundamentalGroup (Spec (.of A)) x)
      (y : (finiteEtaleFiberFunctor x).obj Y) :
    σ • (finiteEtaleFiberFunctor x).map h y = (finiteEtaleFiberFunctor x).map h (σ • y) :=
  NatTrans.naturality_apply σ.asIso.hom h y

instance etale_tensor (g : Aˣ) : Algebra.Etale A (KRing k f ⊗[A] KRing k g) :=
  Algebra.Etale.comp A (KRing k f) _

variable (k f x) in
omit [ConnectedSpace ↥(Spec (CommRingCat.of A))] in
/-- **Multiplicativity in `f`**: `φ_{f g} = φ_f φ_g` (fibre points chosen arbitrarily). -/
theorem character_mul [ConnectedSpace (Spec (.of A))] (g : Aˣ)
    (p₀ : (finiteEtaleFiberFunctor x).obj (cover k (f * g)))
    (p₁ : (finiteEtaleFiberFunctor x).obj (cover k f))
    (p₂ : (finiteEtaleFiberFunctor x).obj (cover k g)) :
    character k (f * g) x p₀ = character k f x p₁ * character k g x p₂ := by
  let : Algebra A x.residueField := (Spec.preimage x.hom).hom.toAlgebra
  let ψ1 : KRing k f →ₐ[A] x.residueField :=
    { (fiberRingHom p₁).hom with commutes' := fun a => fiberRingHom_comp p₁ a }
  let ψ2 : KRing k g →ₐ[A] x.residueField :=
    { (fiberRingHom p₂).hom with commutes' := fun a => fiberRingHom_comp p₂ a }
  let ψ : KRing k f ⊗[A] KRing k g →ₐ[A] x.residueField :=
    Algebra.TensorProduct.lift ψ1 ψ2 (fun _ _ => Commute.all _ _)
  let inl : KRing k f →ₐ[A] KRing k f ⊗[A] KRing k g := Algebra.TensorProduct.includeLeft
  let inr : KRing k g →ₐ[A] KRing k f ⊗[A] KRing k g := Algebra.TensorProduct.includeRight
  let m : KRing k (f * g) →ₐ[A] KRing k f ⊗[A] KRing k g :=
    AdjoinRoot.liftAlgHom (poly k (f * g)) (Algebra.ofId A _)
      (inl (AdjoinRoot.root (poly k f)) * inr (AdjoinRoot.root (poly k g))) (by
        change eval₂ _ _ (Polynomial.X ^ (Fintype.card k - 1) - C ((f * g : Aˣ) : A)) = 0
        rw [eval₂_sub, eval₂_X_pow, eval₂_C, mul_pow, ← map_pow, ← map_pow, root_pow, root_pow,
          AlgHom.commutes, AlgHom.commutes, Units.val_mul, map_mul]
        exact sub_self _)
  let t : (finiteEtaleFiberFunctor x).obj (coverOfAlg A (KRing k f ⊗[A] KRing k g)) :=
    fiberPt ψ.toRingHom ψ.commutes
  let q₁ : (finiteEtaleFiberFunctor x).obj (cover k f) :=
    (finiteEtaleFiberFunctor x).map (coverMapTo inl) t
  let q₂ : (finiteEtaleFiberFunctor x).obj (cover k g) :=
    (finiteEtaleFiberFunctor x).map (coverMapTo inr) t
  let q₃ : (finiteEtaleFiberFunctor x).obj (cover k (f * g)) :=
    (finiteEtaleFiberFunctor x).map (coverMapTo m) t
  have key : character k (f * g) x q₃ = character k f x q₁ * character k g x q₂ := by
    refine MonoidHom.ext fun (σ : EtaleFundamentalGroup (Spec (.of A)) x) => ?_
    rw [MonoidHom.mul_apply]
    have h1 := smul_eq_character k f x q₁ σ q₁
    have h2 := smul_eq_character k g x q₂ σ q₂
    have e1 : σ • q₁ = (finiteEtaleFiberFunctor x).map (coverMapTo inl) (σ • t) :=
      smul_fiberFunctor_map (coverMapTo inl) σ t
    have e2 : σ • q₂ = (finiteEtaleFiberFunctor x).map (coverMapTo inr) (σ • t) :=
      smul_fiberFunctor_map (coverMapTo inr) σ t
    have e3 : σ • q₃ = (finiteEtaleFiberFunctor x).map (coverMapTo m) (σ • t) :=
      smul_fiberFunctor_map (coverMapTo m) σ t
    set u1 := character k f x q₁ σ
    set u2 := character k g x q₂ σ
    set c : kˣ → x.residueField := fun u => (Spec.preimage x.hom).hom (algebraMap k A u) with hc
    have a1 : (Spec.preimage (σ • t).1).hom (inl (AdjoinRoot.root (poly k f))) =
        c u1 * (Spec.preimage t.1).hom (inl (AdjoinRoot.root (poly k f))) := by
      rw [← fiberRoot_map_algHom, ← e1, h1, fiberRoot_map_coverScale, fiberRoot_map_algHom]
    have a2 : (Spec.preimage (σ • t).1).hom (inr (AdjoinRoot.root (poly k g))) =
        c u2 * (Spec.preimage t.1).hom (inr (AdjoinRoot.root (poly k g))) := by
      rw [← fiberRoot_map_algHom, ← e2, h2, fiberRoot_map_coverScale, fiberRoot_map_algHom]
    refine character_eq_of_smul k (f * g) x q₃ σ q₃ ?_
    apply eq_map_coverScale_of_fiberRoot
    rw [e3, fiberRoot_map_algHom, fiberRoot_map_algHom, AdjoinRoot.liftAlgHom_root]
    simp only [map_mul, a1, a2, hc, Units.val_mul]
    ring
  rw [character_eq k (f * g) x p₀ q₃, character_eq k f x p₁ q₁, character_eq k g x p₂ q₂]
  exact key

end Mul

end Sorried

end DirichletWeylBound.CharSum.Kummer
