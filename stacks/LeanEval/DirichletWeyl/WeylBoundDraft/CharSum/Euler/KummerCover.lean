module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.FieldTheory.Finite.Basic
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.TorsorCharacter
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.ArrangementScheme
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Kummer.Torsor
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Euler.KummerRing
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant.GaloisCoverDescent

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Kummer covers `t^D = U` as finite étale Galois coverings, and their rational points

(notes/CS-E3.md §2.1, §4 `S-T`, `S-GC`.)  For a commutative ring `A`, a unit `U ∈ Aˣ` and `D ≥ 1`
with `D` invertible in `A`, the algebra `A[t]/(t^D - U)` is finite and étale over `A`
(`KRing D U`), and for a finite field `k` with `D ∣ |k| - 1` the group `μ_D(k) ≅ ℤ/D` acts on it by
`t ↦ ζ t`.  The `k`-points of `Spec A[t]/(t^D - U)` are the pairs `(x, t)`,
`x : A →ₐ[k] k`, `t^D = x(U)` (`pointsEquiv`), so point counts are
`∑ₓ #{t | t^D = x U}` (`natCard_algHom_eq_sum`).

This generalises `DirichletWeylBound.CharSum.Kummer` (`D = |k| - 1`).

## Main definitions and results

* `Kummer.Cover.poly`, `KRing`, `standardEtalePair`, instances `Algebra.Etale`, `Module.Finite`.
* `Kummer.Cover.cover : FiniteEtaleOver (Spec A)`.
* `Kummer.Cover.scale`, `coverScale`: the action of `ZMod D` through a primitive `D`-th root `ζ`.
* `Kummer.Cover.pointsEquiv`, `rationalPointsEquiv`, `natCard_algHom_eq_sum`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial

universe u

namespace DirichletWeylBound.CharSum.Kummer.Cover

variable (D : ℕ) [NeZero D] {A : Type u} [CommRing A] (U : Aˣ)

/-- The Kummer polynomial `t^D - U`. -/
def poly (D : ℕ) (U : Aˣ) : A[X] := Polynomial.X ^ D - C (U : A)

theorem monic_poly : (poly D U).Monic := monic_X_pow_sub_C _ (NeZero.ne D)

/-- `Polynomial.X · (t^D - U)' - D (t^D - U) = D U`. -/
theorem X_mul_derivative_poly_sub :
    Polynomial.X * derivative (poly D U) - C (D : A) * poly D U = C ((D : A) * U) := by
  have h1 : (Polynomial.X : A[X]) * Polynomial.X ^ (D - 1) = Polynomial.X ^ D := by
    rw [← pow_succ']
    congr 1
    have := NeZero.ne D
    omega
  rw [poly, derivative_sub, derivative_X_pow, derivative_C, sub_zero, C_mul]
  have : Polynomial.X * (C (D : A) * Polynomial.X ^ (D - 1)) = C (D : A) * Polynomial.X ^ D := by
    rw [mul_left_comm, h1]
  rw [this]
  ring

variable {D U}

/-- The Kummer polynomial is a standard étale pair when `D` is invertible. -/
def standardEtalePair (hD : IsUnit (D : A)) : StandardEtalePair A where
  f := poly D U
  monic_f := monic_poly D U
  g := 1
  cond := by
    obtain ⟨w, hw⟩ : IsUnit ((D : A) * U) := hD.mul U.isUnit
    refine ⟨C ((w⁻¹ : Aˣ) : A) * Polynomial.X, -(C ((w⁻¹ : Aˣ) : A) * C (D : A)), 0, ?_⟩
    have hC : C ((w⁻¹ : Aˣ) : A) * C ((D : A) * U) = 1 := by
      rw [← C_mul, ← hw]; simp
    have h := X_mul_derivative_poly_sub D U
    rw [pow_zero]
    linear_combination (C ((w⁻¹ : Aˣ) : A)) * h + hC

variable (D U) in
/-- The Kummer algebra `A[t]/(t^D - U)`. -/
abbrev KRing := AdjoinRoot (poly D U)

section Etale

/-- The Kummer algebra is the standard étale algebra of `standardEtalePair`. -/
def ringEquiv (hD : IsUnit (D : A)) : (standardEtalePair hD (U := U)).Ring ≃ₐ[A] KRing D U :=
  (standardEtalePair hD (U := U)).equivAwayAdjoinRoot.trans
    ((IsLocalization.atUnits (KRing D U)
      (Submonoid.powers (AdjoinRoot.mk (poly D U) (1 : A[X])))
      (S := Localization.Away (AdjoinRoot.mk (poly D U) (1 : A[X]))) (by
        rintro _ ⟨n, rfl⟩
        change IsUnit ((AdjoinRoot.mk (poly D U) (1 : A[X])) ^ n)
        rw [map_one, one_pow]
        exact isUnit_one)).symm.restrictScalars A)

/-- **The Kummer algebra is étale** over `A` when `D` is invertible. -/
theorem etale_ring (hD : IsUnit (D : A)) : Algebra.Etale A (KRing D U) :=
  haveI := Algebra.IsStandardEtale.of_equiv (ringEquiv hD (U := U))
  inferInstance

end Etale

/-- **The Kummer algebra is finite**, `t^D - U` being monic. -/
instance finite_ring : Module.Finite A (KRing D U) :=
  (AdjoinRoot.powerBasis' (monic_poly D U)).finite

omit [NeZero D] in
/-- The root `t` satisfies `t^D = U`. -/
theorem root_pow :
    (AdjoinRoot.root (poly D U)) ^ D = algebraMap A (KRing D U) U := by
  have h := AdjoinRoot.eval₂_root (poly D U)
  rw [poly, eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at h
  exact h

/-- The root `t` is a unit of the Kummer algebra. -/
theorem isUnit_root : IsUnit (AdjoinRoot.root (poly D U)) := by
  have h : IsUnit ((AdjoinRoot.root (poly D U)) ^ D) := by
    rw [root_pow]; exact U.isUnit.map _
  exact (isUnit_pow_iff (NeZero.ne D)).1 h

omit [NeZero D] in
/-- If `D ∣ |k| - 1` and `A` is an algebra over the finite field `k`, then `D` is a unit in `A`
(in characteristic `p`, `|k| - 1 = -1`). -/
theorem isUnit_natCast_of_dvd {k : Type u} [Field k] [Fintype k] [Algebra k A]
    (hD : D ∣ Fintype.card k - 1) : IsUnit (D : A) := by
  obtain ⟨m, hm⟩ := hD
  have hq : ((Fintype.card k - 1 : ℕ) : A) = -1 := by
    rw [Nat.cast_sub (Fintype.one_lt_card (α := k)).le, Stacks.ArtinSchreier.card_cast_eq_zero,
      Nat.cast_one, zero_sub]
  have : (D : A) * m = -1 := by rw [← Nat.cast_mul, ← hm, hq]
  exact IsUnit.of_mul_eq_one (-(m : A)) (by rw [mul_neg, this, neg_neg])

omit [NeZero D] in
/-- A primitive `D`-th root of unity in a finite field `k` with `D ∣ |k| - 1`. -/
theorem exists_isPrimitiveRoot (k : Type u) [Field k] [Fintype k]
    (hD : D ∣ Fintype.card k - 1) : ∃ ζ : k, IsPrimitiveRoot ζ D := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := kˣ)
  have hg' : IsPrimitiveRoot g (Fintype.card k - 1) := by
    have := IsPrimitiveRoot.orderOf g
    rwa [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units,
      Nat.card_eq_fintype_card] at this
  obtain ⟨m, hm⟩ := hD
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hm
    have := Fintype.one_lt_card (α := k)
    omega
  have := hg'.pow_of_dvd hm0 ⟨D, by rw [hm]; ring⟩
  have h2 : (Fintype.card k - 1) / m = D := by
    rw [hm]; exact Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hm0)
  rw [h2] at this
  exact ⟨((g ^ m : kˣ) : k), this.map_of_injective (f := Units.coeHom k) Units.val_injective⟩

section Scale

variable {k : Type u} [CommRing k] [Algebra k A]

variable (U) in
/-- **The scaling `t ↦ u t`** by a `D`-th root of unity `u ∈ k`, an `A`-algebra endomorphism of
the Kummer algebra. -/
def scale (u : k) (hu : u ^ D = 1) : KRing D U →ₐ[A] KRing D U :=
  AdjoinRoot.liftAlgHom (poly D U) (Algebra.ofId A (KRing D U))
    (algebraMap k (KRing D U) u * AdjoinRoot.root (poly D U)) (by
      change eval₂ _ _ (Polynomial.X ^ D - C (U : A)) = 0
      rw [eval₂_sub, eval₂_X_pow, eval₂_C, mul_pow, ← map_pow, hu, map_one, one_mul, root_pow]
      change _ - algebraMap A (KRing D U) U = 0
      exact sub_self _)

@[simp]
theorem scale_root (u : k) (hu : u ^ D = 1) :
    scale U u hu (AdjoinRoot.root (poly D U)) =
      algebraMap k (KRing D U) u * AdjoinRoot.root (poly D U) :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

theorem scale_algebraMap_k (u : k) (hu : u ^ D = 1) (a : k) :
    scale U u hu (algebraMap k (KRing D U) a) = algebraMap k (KRing D U) a := by
  rw [IsScalarTower.algebraMap_apply k A (KRing D U), AlgHom.commutes]

theorem scale_one : scale U (1 : k) (one_pow D) = AlgHom.id A (KRing D U) := by
  apply AdjoinRoot.algHom_ext
  simp

theorem scale_mul (a b : k) (ha : a ^ D = 1) (hb : b ^ D = 1) :
    scale U (a * b) (by rw [mul_pow, ha, hb, one_mul]) =
      (scale U a ha).comp (scale U b hb) := by
  apply AdjoinRoot.algHom_ext
  rw [scale_root, AlgHom.comp_apply, scale_root, map_mul (scale U a ha), scale_root,
    scale_algebraMap_k, map_mul]
  ring

/-- Scaling by `ζ^a` for `a ∈ ℤ/D`, `ζ` a primitive `D`-th root of unity: the action of the
group `ZMod D ≅ μ_D(k)` on the Kummer algebra. -/
def scaleZ {ζ : k} (hζ : IsPrimitiveRoot ζ D) (a : ZMod D) : KRing D U →ₐ[A] KRing D U :=
  scale U (ζ ^ a.val) (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow])

omit [NeZero D] in
theorem pow_mod_eq {ζ : k} (hζ : IsPrimitiveRoot ζ D) (n : ℕ) : ζ ^ (n % D) = ζ ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n D, pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]

theorem pow_val_add {ζ : k} (hζ : IsPrimitiveRoot ζ D) (a b : ZMod D) :
    ζ ^ (a + b).val = ζ ^ a.val * ζ ^ b.val := by
  rw [← pow_add, ZMod.val_add, pow_mod_eq hζ]

end Scale

/-! ### Rational points -/

section Points

variable {k : Type u} [Field k] [Algebra k A]

/-- The restriction of a `k`-algebra map `A[t]/(t^D - U) → k` to `A`. -/
def restrictA (φ : KRing D U →ₐ[k] k) : A →ₐ[k] k :=
  φ.comp (IsScalarTower.toAlgHom k A (KRing D U))

/-- The value `φ(t)` of a `k`-point at the root. -/
def rootVal (φ : KRing D U →ₐ[k] k) : k := φ (AdjoinRoot.root (poly D U))

theorem rootVal_pow (φ : KRing D U →ₐ[k] k) : rootVal φ ^ D = restrictA φ U := by
  rw [rootVal, ← map_pow, root_pow]
  rfl

omit [NeZero D] in
theorem eval₂_poly (x : A →ₐ[k] k) (t : k) (ht : t ^ D = x U) :
    eval₂ (x : A →+* k) t (poly D U) = 0 := by
  rw [poly, eval₂_sub, eval₂_X_pow, eval₂_C, ht, sub_eq_zero]
  rfl

/-- The `k`-algebra map `A[t]/(t^D - U) → k` attached to a point `(x, t)` with `t^D = x(U)`. -/
def ofPoint (x : A →ₐ[k] k) (t : k) (ht : t ^ D = x U) : KRing D U →ₐ[k] k where
  toRingHom := AdjoinRoot.lift (x : A →+* k) t (eval₂_poly x t ht)
  commutes' a := by
    rw [IsScalarTower.algebraMap_apply k A (KRing D U)]
    change AdjoinRoot.lift (x : A →+* k) t _ (AdjoinRoot.of _ (algebraMap k A a)) = _
    rw [AdjoinRoot.lift_of]
    exact x.commutes a

/-- **Rational points of the Kummer cover**: `k`-algebra maps `A[t]/(t^D - U) → k` are the pairs
`(x, t)`, `x : A →ₐ[k] k`, `t^D = x(U)`. -/
def pointsEquiv :
    (KRing D U →ₐ[k] k) ≃ {p : (A →ₐ[k] k) × k // p.2 ^ D = p.1 U} where
  toFun φ := ⟨(restrictA φ, rootVal φ), rootVal_pow φ⟩
  invFun p := ofPoint p.1.1 p.1.2 p.2
  left_inv φ := by
    apply AlgHom.coe_ringHom_injective
    apply AdjoinRoot.ringHom_ext
    · ext a
      simp [ofPoint, restrictA, AdjoinRoot.algebraMap_eq]
    · simp [ofPoint, rootVal]
  right_inv p := by
    apply Subtype.ext
    simp only [ofPoint, restrictA, rootVal]
    refine Prod.ext (AlgHom.ext fun a => ?_) ?_
    · change AdjoinRoot.lift (p.1.1 : A →+* k) p.1.2 (eval₂_poly p.1.1 p.1.2 p.2)
        (AdjoinRoot.of (poly D U) a) = _
      rw [AdjoinRoot.lift_of]
      rfl
    · change AdjoinRoot.lift (p.1.1 : A →+* k) p.1.2 (eval₂_poly p.1.1 p.1.2 p.2)
        (AdjoinRoot.root (poly D U)) = _
      rw [AdjoinRoot.lift_root]

/-- **Point count of the Kummer cover**: `#(KRing →ₐ[k] k) = ∑ₓ #{t | t^D = x(U)}`. -/
theorem natCard_algHom_eq_sum [Finite k] [Fintype (A →ₐ[k] k)] :
    Nat.card (KRing D U →ₐ[k] k) = ∑ x : A →ₐ[k] k, Nat.card {t : k // t ^ D = x U} := by
  rw [Nat.card_congr pointsEquiv,
    Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype fun (x : A →ₐ[k] k) (t : k) => t ^ D = x U),
    Nat.card_sigma]

/-- The `k`-rational points of the Kummer cover `Spec A[t]/(t^D - U) → Spec k`, as sections of the
structure morphism, are the pairs `(x, t)` with `t^D = x(U)`. -/
def rationalPointsEquiv :
    Stacks.EtaleCohomology.rationalPoints
        (Spec.map (CommRingCat.ofHom (algebraMap k (KRing D U)))) ≃
      {p : (A →ₐ[k] k) × k // p.2 ^ D = p.1 U} :=
  (rationalPointsSpecEquiv k (KRing D U)).trans pointsEquiv

end Points

/-! ### The cover as a finite étale `Spec A`-scheme with `ZMod D`-action -/

section Cover

variable (hD : IsUnit (D : A))

/-- The structure morphism `Spec A[t]/(t^D - U) → Spec A`. -/
abbrev coverHom : Spec (.of (KRing D U)) ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A (KRing D U)))

instance isFinite_coverHom : IsFinite (coverHom (D := D) (U := U)) := by
  rw [IsFinite.SpecMap_iff]
  exact RingHom.finite_algebraMap.2 inferInstance

theorem etale_coverHom (hD : IsUnit (D : A)) : Etale (coverHom (D := D) (U := U)) := by
  rw [HasRingHomProperty.Spec_iff (P := @Etale)]
  have := etale_ring (U := U) hD
  exact RingHom.etale_algebraMap.2 inferInstance

/-- **The Kummer cover** `t^D = U` of `Spec A`, a finite étale cover. -/
def cover (hD : IsUnit (D : A)) : FiniteEtaleOver (Spec (.of A)) :=
  haveI := etale_coverHom (U := U) hD
  MorphismProperty.Over.mk ⊤ (coverHom (D := D) (U := U)) ⟨inferInstance, inferInstance⟩

variable {k : Type u} [CommRing k] [Algebra k A]

/-- The scaling `t ↦ ζ^a t` as an endomorphism of the cover over `Spec A`. -/
def coverScale {ζ : k} (hζ : IsPrimitiveRoot ζ D) (a : ZMod D) :
    cover hD (U := U) ⟶ cover hD (U := U) :=
  MorphismProperty.Over.homMk (Spec.map (CommRingCat.ofHom (scaleZ (U := U) hζ a).toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    ext x
    exact (scaleZ (U := U) hζ a).commutes x)

theorem coverScale_zero {ζ : k} (hζ : IsPrimitiveRoot ζ D) :
    coverScale (U := U) hD hζ (0 : ZMod D) = 𝟙 (cover hD (U := U)) := by
  ext : 1
  change Spec.map _ = 𝟙 _
  have : scaleZ (U := U) hζ (0 : ZMod D) = AlgHom.id A (KRing D U) := by
    simp only [scaleZ, ZMod.val_zero, pow_zero]
    exact scale_one
  rw [show (CommRingCat.ofHom (scaleZ (U := U) hζ (0 : ZMod D)).toRingHom) = 𝟙 _ from by
    rw [this]; rfl]
  exact Spec.map_id _

theorem coverScale_add {ζ : k} (hζ : IsPrimitiveRoot ζ D) (a b : ZMod D) :
    coverScale (U := U) hD hζ (a + b) =
      coverScale (U := U) hD hζ b ≫ coverScale (U := U) hD hζ a := by
  ext : 1
  change Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp]
  congr 1
  have : scaleZ (U := U) hζ (a + b) = (scaleZ (U := U) hζ b).comp (scaleZ (U := U) hζ a) := by
    unfold scaleZ
    rw [← scale_mul]
    congr 1
    rw [pow_val_add hζ a b, mul_comm]
  rw [this]
  rfl

end Cover

/-! ### The intermediate cover `t ↦ t^m` as a Galois covering -/

section Galois

variable {c m : ℕ} [NeZero c] [NeZero m] (hDm : m * c = D)

include hDm in
/-- The ring map `A[s]/(s^c - U) → A[t]/(t^D - U)`, `s ↦ t^m`, where `D = m c`. -/
def powHom : KRing c U →ₐ[A] KRing D U :=
  AdjoinRoot.liftAlgHom (poly c U) (Algebra.ofId A (KRing D U))
    (AdjoinRoot.root (poly D U) ^ m) (by
      change eval₂ _ _ (Polynomial.X ^ c - C (U : A)) = 0
      rw [eval₂_sub, eval₂_X_pow, eval₂_C, ← pow_mul, hDm, root_pow]
      exact sub_self _)

omit [NeZero c] [NeZero m] in
include hDm in
@[simp]
theorem powHom_root :
    powHom (U := U) hDm (AdjoinRoot.root (poly c U)) = AdjoinRoot.root (poly D U) ^ m :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

/-- The `A`-algebra structure of `A[t]/(t^D - U)` over `A[s]/(s^c - U)` via `s ↦ t^m`. -/
@[instance_reducible] def powAlgebra : Algebra (KRing c U) (KRing D U)
    := (powHom (U := U) hDm).toRingHom.toAlgebra

omit [NeZero c] [NeZero m] in
theorem isScalarTower_pow :
    letI := powAlgebra (U := U) hDm
    IsScalarTower A (KRing c U) (KRing D U) :=
  letI := powAlgebra (U := U) hDm
  IsScalarTower.of_algebraMap_eq fun x => ((powHom (U := U) hDm).commutes x).symm

/-- The morphism `Spec A[t]/(t^D - U) → Spec A[s]/(s^c - U)`, `s ↦ t^m`. -/
abbrev powSpec : Spec (.of (KRing D U)) ⟶ Spec (.of (KRing c U)) :=
  Spec.map (CommRingCat.ofHom (powHom (U := U) hDm).toRingHom)

/-- `t ↦ t^m` is étale. -/
theorem etale_powSpec (hD : IsUnit (D : A)) (hc : IsUnit (c : A)) :
    Etale (powSpec (U := U) hDm) := by
  let := powAlgebra (U := U) hDm
  have := isScalarTower_pow (U := U) hDm
  have := etale_ring (U := U) hD
  have := etale_ring (U := U) hc
  have : Algebra.Etale (KRing c U) (KRing D U) := Algebra.Etale.of_restrictScalars A _ _
  rw [powSpec, HasRingHomProperty.Spec_iff (P := @Etale)]
  exact RingHom.etale_algebraMap.2 inferInstance

variable {k : Type u} [Field k] [Algebra k A] {ξ : k} (hξ : IsPrimitiveRoot ξ m)

include hDm hξ in
omit [NeZero D] [NeZero c] [NeZero m] in
theorem pow_val_pow_eq_one (a : Multiplicative (ZMod m)) :
    (ξ ^ (Multiplicative.toAdd a).val) ^ D = 1 := by
  rw [← pow_mul, ← hDm, show (Multiplicative.toAdd a).val * (m * c) =
    m * ((Multiplicative.toAdd a).val * c) by ring, pow_mul, hξ.pow_eq_one, one_pow]

/-- The algebra endomorphism `t ↦ ξ^a t` of `A[t]/(t^D - U)`, for `a ∈ ℤ/m`, `D = m c`. -/
def actHom (a : Multiplicative (ZMod m)) : KRing D U →ₐ[A] KRing D U :=
  scale U (ξ ^ (Multiplicative.toAdd a).val) (pow_val_pow_eq_one hDm hξ a)

/-- The action of `a ∈ ℤ/m` on `Spec A[t]/(t^D - U)` by `t ↦ ξ^a t`, `ξ` a primitive `m`-th
root of unity. -/
def actPow (a : Multiplicative (ZMod m)) :
    Spec (.of (KRing D U)) ⟶ Spec (.of (KRing D U)) :=
  Spec.map (CommRingCat.ofHom (actHom (U := U) hDm hξ a).toRingHom)

theorem actHom_comp_powHom (a : Multiplicative (ZMod m)) :
    (actHom (U := U) hDm hξ a).comp (powHom (U := U) hDm) = powHom (U := U) hDm := by
  have h1 : (ξ ^ (Multiplicative.toAdd a).val) ^ m = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hξ.pow_eq_one, one_pow]
  apply AdjoinRoot.algHom_ext
  rw [AlgHom.comp_apply, powHom_root, map_pow, actHom, scale_root, mul_pow, ← map_pow, h1,
    map_one, one_mul]

/-- **The `ℤ/m`-action covers the identity of `W`.** -/
theorem actPow_comp_powSpec (a : Multiplicative (ZMod m)) :
    actPow (U := U) hDm hξ a ≫ powSpec (U := U) hDm = powSpec (U := U) hDm := by
  rw [actPow, powSpec, ← Spec.map_comp]
  congr 1
  exact congrArg (fun φ : KRing c U →ₐ[A] KRing D U => CommRingCat.ofHom φ.toRingHom)
    (actHom_comp_powHom hDm hξ a)

theorem actPow_one : actPow (U := U) hDm hξ 1 = 𝟙 _ := by
  rw [actPow, actHom]
  have : scale U (ξ ^ (Multiplicative.toAdd (1 : Multiplicative (ZMod m))).val)
      (pow_val_pow_eq_one hDm hξ 1) = AlgHom.id A (KRing D U) := by
    simp only [toAdd_one, ZMod.val_zero, pow_zero]
    exact scale_one
  rw [this]
  exact Spec.map_id _

theorem actPow_mul (a b : Multiplicative (ZMod m)) :
    actPow (U := U) hDm hξ (a * b) = actPow (U := U) hDm hξ b ≫ actPow (U := U) hDm hξ a := by
  rw [actPow, actPow, actPow, ← Spec.map_comp]
  congr 1
  have : actHom (U := U) hDm hξ (a * b) =
      (actHom (U := U) hDm hξ b).comp (actHom (U := U) hDm hξ a) := by
    unfold actHom
    rw [← scale_mul]
    congr 1
    rw [toAdd_mul, pow_val_add hξ, mul_comm]
  rw [this]
  rfl

/-- The covering `Spec A[t]/(t^D - U) → Spec A[s]/(s^c - U)`, `s ↦ t^m`, as an object of the
small étale site of `W = Spec A[s]/(s^c - U)`. -/
def powCover (hD : IsUnit (D : A)) (hc : IsUnit (c : A)) : (Spec (.of (KRing c U))).Etale :=
  MorphismProperty.Over.mk ⊤ (powSpec (U := U) hDm) (etale_powSpec (U := U) hDm hD hc)

omit [NeZero c] [NeZero m] in
include hDm in
theorem powHom_mk (p : A[X]) :
    powHom (U := U) hDm (AdjoinRoot.mk (poly c U) p) =
      AdjoinRoot.mk (poly D U) (Polynomial.expand A m p) := by
  rw [← AdjoinRoot.aeval_eq, ← AdjoinRoot.aeval_eq, expand_aeval, ← powHom_root hDm,
    ← aeval_algHom_apply]

include hDm in
theorem powHom_injective : Function.Injective (powHom (U := U) hDm) := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · have : Subsingleton (KRing c U) := inferInstanceAs (Subsingleton (AdjoinRoot _))
    exact fun x y _ => Subsingleton.elim x y
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  have hp : AdjoinRoot.mk (poly c U) p = AdjoinRoot.mk (poly c U) (p %ₘ poly c U) :=
    AdjoinRoot.mk_eq_mk.2 ⟨p /ₘ poly c U, by
      have := modByMonic_add_div p (poly c U)
      linear_combination -this⟩
  rw [hp] at hx ⊢
  set q := p %ₘ poly c U with hq
  have hdeg : q.natDegree < c := by
    have hd : (poly c U).natDegree = c := natDegree_X_pow_sub_C
    have h1 : poly c U ≠ 1 := fun h => by
      rw [h, natDegree_one] at hd; exact NeZero.ne c hd.symm
    simpa [hd] using natDegree_modByMonic_lt p (monic_poly c U) h1
  rw [powHom_mk, AdjoinRoot.mk_eq_zero] at hx
  have hz : Polynomial.expand A m q = 0 := by
    have hlt : (Polynomial.expand A m q).natDegree < (poly D U).natDegree := by
      rw [natDegree_expand, poly, natDegree_X_pow_sub_C, ← hDm, mul_comm m c]
      exact Nat.mul_lt_mul_of_pos_right hdeg (Nat.pos_of_ne_zero (NeZero.ne m))
    have h2 := (modByMonic_eq_zero_iff_dvd (monic_poly D U)).2 hx
    rwa [(modByMonic_eq_self_iff (monic_poly D U)).2 (degree_lt_degree hlt)] at h2
  rw [expand_eq_zero (Nat.pos_of_ne_zero (NeZero.ne m))] at hz
  rw [hz, map_zero]

/-- `t ↦ t^m` is surjective on spectra (the extension `A[s]/(s^c-U) ⊂ A[t]/(t^D-U)` is integral
and injective). -/
theorem surjective_powSpec : Function.Surjective (powSpec (U := U) hDm).base := by
  let := powAlgebra (U := U) hDm
  have := isScalarTower_pow (U := U) hDm
  have : Algebra.IsIntegral A (KRing D U) := Algebra.IsIntegral.of_finite A _
  have : Algebra.IsIntegral (KRing c U) (KRing D U) := Algebra.IsIntegral.tower_top A
  have : FaithfulSMul (KRing c U) (KRing D U) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (powHom_injective (U := U) hDm)
  exact Algebra.IsIntegral.comap_surjective (KRing c U) (KRing D U)

open Polynomial in
/-- Multiset induction: a product of elements of the form `c • α` is of the form `c' • α ^ card`. -/
theorem multiset_prod_eq {K L : Type*} [Field K] [Field L] [Algebra K L] {α : L}
    (m : Multiset L) (h : ∀ β ∈ m, ∃ c : K, c ≠ 0 ∧ β = algebraMap K L c * α) :
    ∃ c : K, c ≠ 0 ∧ m.prod = algebraMap K L c * α ^ Multiset.card m := by
  induction m using Multiset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | cons b m ih =>
    obtain ⟨c, hc, hb⟩ := h b (Multiset.mem_cons_self _ _)
    obtain ⟨c', hc', hm⟩ := ih fun β hβ => h β (Multiset.mem_cons_of_mem hβ)
    refine ⟨c * c', mul_ne_zero hc hc', ?_⟩
    rw [Multiset.prod_cons, hb, hm, Multiset.card_cons, map_mul]
    ring

open Polynomial in
/-- If `K` contains a primitive `n`-th root of unity `ζ` and `α ^ n = a ∈ K`, then
`α ^ (natDegree (minpoly K α))` lies in `K`. -/
theorem exists_pow_natDegree_minpoly_eq {K L : Type*} [Field K] [Field L] [Algebra K L]
    {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n) {α : L} {a : K}
    (hα : α ^ n = algebraMap K L a) (ha : a ≠ 0) :
    ∃ c : K, α ^ (minpoly K α).natDegree = algebraMap K L c := by
  have : NeZero n := ⟨hn.ne'⟩
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hα
    exact ha ((algebraMap K L).injective (by simpa using hα.symm))
  have hint : IsIntegral K α :=
    ⟨Polynomial.X ^ n - C a, monic_X_pow_sub_C _ hn.ne', by simp [hα]⟩
  set g := minpoly K α with hg
  have hgm : g.Monic := minpoly.monic hint
  have hdvd : g.map (algebraMap K L) ∣ (Polynomial.X ^ n - C a).map (algebraMap K L) :=
    Polynomial.map_dvd _ (minpoly.dvd K α (by simp [hα]))
  have hζL : IsPrimitiveRoot (algebraMap K L ζ) n := hζ.map_of_injective (algebraMap K L).injective
  have hfL : (Polynomial.X ^ n - C a).map (algebraMap K L) = Polynomial.X ^ n - C
    (algebraMap K L a) := by simp
  have hsplit : ((Polynomial.X ^ n - C a).map (algebraMap K L)).Splits := by
    rw [hfL]; exact X_pow_sub_C_splits_of_isPrimitiveRoot hζL hα
  have hne : (Polynomial.X ^ n - C a).map (algebraMap K L) ≠ 0 := by
    rw [hfL]; exact (monic_X_pow_sub_C _ hn.ne').ne_zero
  have hgs : (g.map (algebraMap K L)).Splits := hsplit.of_dvd hne hdvd
  have hgmL : (g.map (algebraMap K L)).Monic := hgm.map _
  have hroots : ∀ β ∈ (g.map (algebraMap K L)).roots,
      ∃ c : K, c ≠ 0 ∧ β = algebraMap K L c * α := by
    intro β hβ
    have hβ0 : IsRoot (g.map (algebraMap K L)) β := (mem_roots hgmL.ne_zero).1 hβ
    have h2 : IsRoot ((Polynomial.X ^ n - C a).map (algebraMap K L)) β := by
      obtain ⟨q, hq⟩ := hdvd
      simp [hq, hβ0.eq_zero]
    rw [hfL] at h2
    have h3 : β ^ n = algebraMap K L a := by
      simpa [IsRoot, sub_eq_zero] using h2
    have h4 : (β / α) ^ n = 1 := by rw [div_pow, h3, hα, div_self (by simpa using ha)]
    obtain ⟨i, -, hi⟩ := hζL.eq_pow_of_pow_eq_one h4
    refine ⟨ζ ^ i, pow_ne_zero _ (hζ.ne_zero hn.ne'), ?_⟩
    rw [map_pow, hi]; field_simp
  obtain ⟨c, hc, hprod⟩ := multiset_prod_eq (α := α) _ hroots
  have hcoeff := hgs.coeff_zero_eq_prod_roots_of_monic hgmL
  rw [hprod, coeff_map, ← hgs.natDegree_eq_card_roots, natDegree_map] at hcoeff
  refine ⟨(-1) ^ g.natDegree * c⁻¹ * g.coeff 0, ?_⟩
  have hsq : ((-1 : L) ^ g.natDegree) * (-1) ^ g.natDegree = 1 := by
    rw [← mul_pow]; simp
  have hc' : algebraMap K L c ≠ 0 := by simpa using hc
  simp only [map_mul, map_pow, map_neg, map_one, map_inv₀]
  rw [hcoeff]
  field_simp
  rw [sq, hsq]

open Polynomial in
/-- **Capelli's criterion when `K ∋ μ_n`**: if `K` contains a primitive `n`-th root of unity and
`a ≠ 0` is not an `l`-th power in `K` for any prime `l ∣ n`, then `X ^ n - a` is irreducible
(for all `n`, including `4 ∣ n`; Mathlib only has the odd case). -/
theorem irreducible_X_pow_sub_C_of_isPrimitiveRoot {K : Type*} [Field K] {n : ℕ} (hn : 0 < n)
    {ζ : K} (hζ : IsPrimitiveRoot ζ n) {a : K} (ha : a ≠ 0)
    (h : ∀ l : ℕ, l.Prime → l ∣ n → ∀ b : K, b ^ l ≠ a) :
    Irreducible (Polynomial.X ^ n - Polynomial.C a) := by
  let L := AlgebraicClosure K
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K L a) hn
  obtain ⟨c, hc⟩ := exists_pow_natDegree_minpoly_eq hn hζ hα ha
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hα
    exact ha ((algebraMap K L).injective (by simpa using hα.symm))
  have hint : IsIntegral K α :=
    ⟨Polynomial.X ^ n - C a, monic_X_pow_sub_C _ hn.ne', by simp [hα]⟩
  have hdvd : minpoly K α ∣ Polynomial.X ^ n - C a := minpoly.dvd K α (by simp [hα])
  set d := (minpoly K α).natDegree with hd
  have hdpos : 0 < d := minpoly.natDegree_pos hint
  have hdle : d ≤ n := by
    have := Polynomial.natDegree_le_of_dvd hdvd (monic_X_pow_sub_C _ hn.ne').ne_zero
    rwa [natDegree_X_pow_sub_C] at this
  have hen : Nat.gcd d n = n := by
    by_contra hne
    set e := Nat.gcd d n with he
    have hen' : e ∣ n := Nat.gcd_dvd_right d n
    have hepos : 0 < e := Nat.gcd_pos_of_pos_left _ hdpos
    have hlt : e < n := lt_of_le_of_ne (Nat.le_of_dvd hn hen') hne
    obtain ⟨m, hm⟩ := hen'
    have hm1 : m ≠ 1 := by rintro rfl; omega
    obtain ⟨l, hl, hlm⟩ := Nat.exists_prime_and_dvd hm1
    obtain ⟨r, hr⟩ := hlm
    have hbez : (e : ℤ) = d * Nat.gcdA d n + n * Nat.gcdB d n := Nat.gcd_eq_gcd_ab d n
    have hc0 : algebraMap K L c ≠ 0 := by
      rw [← hc]; exact pow_ne_zero _ hα0
    have ha0 : algebraMap K L a ≠ 0 := by rw [← hα]; exact pow_ne_zero _ hα0
    have hαe : α ^ e = algebraMap K L (c ^ Nat.gcdA d n * a ^ Nat.gcdB d n) := by
      have : α ^ (e : ℤ) = algebraMap K L (c ^ Nat.gcdA d n * a ^ Nat.gcdB d n) := by
        rw [hbez, zpow_add₀ hα0, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, hc, hα,
          map_mul, map_zpow₀, map_zpow₀]
      simpa using this
    set b := c ^ Nat.gcdA d n * a ^ Nat.gcdB d n
    have hba : b ^ m = a := by
      apply (algebraMap K L).injective
      rw [map_pow, ← hαe, ← pow_mul, ← hm, hα]
    refine h l hl ⟨e * r, by rw [hm, hr]; ring⟩ (b ^ r) ?_
    rw [← pow_mul, mul_comm, ← hr, hba]
  have hnd : n ∣ d := by rw [← hen]; exact Nat.gcd_dvd_left d n
  have hdn : d = n := le_antisymm hdle (Nat.le_of_dvd hdpos hnd)
  have heq := Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint)
    (monic_X_pow_sub_C _ hn.ne') hdvd (by rw [natDegree_X_pow_sub_C]; exact hdn.ge)
  exact heq ▸ minpoly.irreducible hint

/-- The Kummer algebra `A[t]/(t^D - U)` is a domain (same hypotheses as `irreducibleSpace_kummer`).
-/
theorem isDomain_kummer [IsDomain A] [Fintype k] (hk : D ∣ Fintype.card k - 1)
    (hU : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ D → ∀ v : FractionRing A, v ^ ℓ ≠ algebraMap A _ (U : A)) :
    IsDomain (KRing D U) := by
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot k hk
  set ι := algebraMap A (FractionRing A) with hι
  have hιinj : Function.Injective ι := IsFractionRing.injective A _
  have hζK : IsPrimitiveRoot (ι (algebraMap k A ζ)) D :=
    hζ.map_of_injective (f := ι.comp (algebraMap k A))
      (hιinj.comp (algebraMap k A).injective)
  have hU0 : ι (U : A) ≠ 0 := fun h => U.ne_zero (hιinj (h.trans (map_zero ι).symm))
  have hirr : Irreducible ((poly D U).map ι) := by
    have := irreducible_X_pow_sub_C_of_isPrimitiveRoot (NeZero.pos D) hζK hU0
      (fun l hl hlD b => hU l hl hlD b)
    simpa [poly] using this
  have : Fact (Irreducible ((poly D U).map ι)) := ⟨hirr⟩
  let φ : KRing D U →+* AdjoinRoot ((poly D U).map ι) :=
    AdjoinRoot.lift ((AdjoinRoot.of _).comp ι) (AdjoinRoot.root _) (by
      rw [← Polynomial.eval₂_map]; exact AdjoinRoot.eval₂_root _)
  have key : ∀ p : A[X], φ (AdjoinRoot.mk (poly D U) p) =
      AdjoinRoot.mk ((poly D U).map ι) (p.map ι) := by
    intro p
    rw [AdjoinRoot.lift_mk, ← AdjoinRoot.aeval_eq_of_algebra, Polynomial.aeval_def]
    rfl
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
    rw [key, AdjoinRoot.mk_eq_zero, Polynomial.map_dvd_map ι hιinj (monic_poly D U)] at hx
    rwa [AdjoinRoot.mk_eq_zero]
  exact hφ.isDomain φ

/-- **Irreducibility of the Kummer cover `Z = {t^n = U}`** over a domain `A` with fraction field
`K` when `U` is not an `ℓ`-th power in `K` for primes `ℓ ∣ D` (and `k ∋ μ_D`, so that the
`ℓ = 2`, `4 ∣ D` obstruction `-4 b^4` is also an `ℓ`-th power-free condition automatically):
Here `A` is a `k`-algebra, so `K ∋ μ_D` and Capelli's criterion
(`irreducible_X_pow_sub_C_of_isPrimitiveRoot`) applies, even for `4 ∣ D`. -/
theorem irreducibleSpace_kummer [IsDomain A] [Fintype k] (hk : D ∣ Fintype.card k - 1)
    (hU : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ D → ∀ v : FractionRing A, v ^ ℓ ≠ algebraMap A _ (U : A)) :
    IrreducibleSpace (Spec (.of (KRing D U))) := by
  have : IsDomain (KRing D U) := isDomain_kummer hk hU
  infer_instance

/-- **Agreement axiom 1** of `EtaleGaloisCovering` for `Z → W`: two `W`-morphisms into `Z` agree,
near every point of the source, after twisting by some `ξ^a` (the roots of `T^m = s`, two of
which differ by an `m`-th root of unity).  Proof: on an affine neighbourhood `Spec R` of `w`,
`x = a(t)`, `y = b(t)` satisfy `x^m = y^m`, so by `exists_mul_eq_of_pow_eq` `y = ξ^n x` on a basic
open neighbourhood of `w`, on which the twist of `a` equals `b`. -/
theorem exists_mem_agreeLocus_powSpec [Etale (powSpec (U := U) hDm)] (hD : IsUnit (D : A))
    {T : Scheme.{u}} (a b : T ⟶ Spec (.of (KRing D U)))
    (hab : a ≫ powSpec (U := U) hDm = b ≫ powSpec (U := U) hDm) (w : T) :
    ∃ (h : Multiplicative (ZMod m))
      (hw : (a ≫ actPow (U := U) hDm hξ h) ≫ powSpec (U := U) hDm =
        b ≫ powSpec (U := U) hDm),
      w ∈ Scheme.Hom.agreeLocus (powSpec (U := U) hDm) _ _ hw := by
  have hmA : IsUnit (m : A) :=
    isUnit_of_mul_isUnit_left (x := (m : A)) (y := (c : A)) (by rw [← Nat.cast_mul, hDm]; exact hD)
  -- an affine neighbourhood of `w`
  obtain ⟨V, hV, hwV, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := w) (by simp)
  let ι := hV.fromSpec
  obtain ⟨α, hα⟩ := Spec.map_surjective (ι ≫ a)
  obtain ⟨β, hβ⟩ := Spec.map_surjective (ι ≫ b)
  let P : CommRingCat.of (KRing c U) ⟶ CommRingCat.of (KRing D U) :=
    CommRingCat.ofHom (powHom (U := U) hDm).toRingHom
  have hPab : P ≫ α = P ≫ β := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, hα, hβ]
    have := congrArg (ι ≫ ·) hab
    simp only [← Category.assoc] at this
    exact this
  have hαβA : ∀ a' : A, α.hom (algebraMap A (KRing D U) a') = β.hom
    (algebraMap A (KRing D U) a') := by
    intro a'
    rw [← (powHom (U := U) hDm).commutes a']
    exact congrArg (fun φ => φ.hom (algebraMap A (KRing c U) a')) hPab
  set ψ : k →+* Γ(T, V) := α.hom.comp (algebraMap k (KRing D U)) with hψ
  have hxy : α.hom (AdjoinRoot.root (poly D U)) ^ m = β.hom (AdjoinRoot.root (poly D U)) ^ m := by
    rw [← map_pow, ← map_pow, ← powHom_root hDm]
    exact congrArg (fun φ => φ.hom (AdjoinRoot.root (poly c U))) hPab
  have hmR : IsUnit (m : Γ(T, V)) := by
    simpa using hmA.map (α.hom.comp (algebraMap A (KRing D U)))
  have hxu : IsUnit (α.hom (AdjoinRoot.root (poly D U))) := isUnit_root.map α.hom
  let pt := hV.primeIdealOf ⟨w, hwV⟩
  obtain ⟨n, s, hs, hsn⟩ := exists_mul_eq_of_pow_eq ψ hξ hmR hxu hxy pt.asIdeal
  let h : Multiplicative (ZMod m) := Multiplicative.ofAdd (n : ZMod m)
  have hw : (a ≫ actPow (U := U) hDm hξ h) ≫ powSpec (U := U) hDm =
      b ≫ powSpec (U := U) hDm := by
    rw [Category.assoc, actPow_comp_powSpec, hab]
  refine ⟨h, hw, ?_⟩
  let L := Localization.Away s
  let Lmap : Γ(T, V) ⟶ CommRingCat.of L := CommRingCat.ofHom (algebraMap Γ(T, V) L)
  let g : Spec (.of L) ⟶ Spec Γ(T, V) := Spec.map Lmap
  have hunit : IsUnit (Lmap.hom s) := IsLocalization.Away.algebraMap_isUnit s
  have hroot : Lmap.hom (ψ ξ ^ n * α.hom (AdjoinRoot.root (poly D U))) =
      Lmap.hom (β.hom (AdjoinRoot.root (poly D U))) := by
    have := congrArg Lmap.hom hsn
    rw [map_mul, map_zero, map_sub] at this
    exact sub_eq_zero.1 (hunit.mul_right_eq_zero.1 this)
  have E : (CommRingCat.ofHom (actHom (U := U) hDm hξ h).toRingHom ≫ α) ≫ Lmap = β ≫ Lmap := by
    apply CommRingCat.hom_ext
    apply AdjoinRoot.ringHom_ext
    · ext a'
      have h1 := (actHom (U := U) hDm hξ h).commutes a'
      have h2 := hαβA a'
      change Lmap.hom (α.hom ((actHom (U := U) hDm hξ h) (algebraMap A (KRing D U) a'))) =
        Lmap.hom (β.hom (algebraMap A (KRing D U) a'))
      rw [h1, h2]
    · change Lmap.hom (α.hom ((actHom (U := U) hDm hξ h) (AdjoinRoot.root (poly D U)))) =
        Lmap.hom (β.hom (AdjoinRoot.root (poly D U)))
      have hv : (Multiplicative.toAdd h).val = n % m := ZMod.val_natCast m n
      rw [← hroot, actHom, scale_root, map_mul, map_mul, hv, pow_mod_eq hξ n]
      simp [hψ]
  have hg : (g ≫ ι) ≫ (a ≫ actPow (U := U) hDm hξ h) = (g ≫ ι) ≫ b := by
    rw [Category.assoc, Category.assoc, ← Category.assoc ι a, ← hα, ← hβ,
      actPow, show g = Spec.map Lmap from rfl, ← Spec.map_comp, ← Spec.map_comp, E, Spec.map_comp]
  have hp : pt ∈ g.opensRange := by
    rw [Scheme.Hom.opensRange_localizationAway]
    exact hs
  obtain ⟨q, hq⟩ := hp
  have hgι : (g ≫ ι).base q = w := by
    rw [Scheme.Hom.comp_base, TopCat.comp_app]
    rw [hq]
    exact hV.fromSpec_primeIdealOf ⟨w, hwV⟩
  have key := Scheme.Hom.mem_agreeLocus_of_comp_eq (powSpec (U := U) hDm)
    (a ≫ actPow (U := U) hDm hξ h) b hw (g ≫ ι) hg q
  rw [hgι] at key
  exact key

omit [NeZero c] in
include hξ in
/-- Injectivity of `i ↦ ξ^i t` modulo a ring map to a nontrivial ring. -/
theorem eq_of_map_pow_mul_root {S : Type*} [CommRing S] [Nontrivial S] (ψ : KRing D U →+* S)
    {i j : ℕ} (hi : i < m) (hj : j < m)
    (h : ψ (algebraMap k (KRing D U) (ξ ^ i) * AdjoinRoot.root (poly D U)) =
      ψ (algebraMap k (KRing D U) (ξ ^ j) * AdjoinRoot.root (poly D U))) : i = j := by
  have key : ∀ i j : ℕ, i < j → j < m →
      ψ (algebraMap k (KRing D U) (ξ ^ i) * AdjoinRoot.root (poly D U)) =
      ψ (algebraMap k (KRing D U) (ξ ^ j) * AdjoinRoot.root (poly D U)) → False := by
    intro i j hij hj h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
    have hd : ξ ^ (d + 1) ≠ 1 := hξ.pow_ne_one_of_pos_of_lt (by omega) (by omega)
    have hu : IsUnit (algebraMap k (KRing D U) (ξ ^ (d + 1) - 1)) :=
      (isUnit_iff_ne_zero.2 (sub_ne_zero.2 hd)).map _
    have hξi : IsUnit (algebraMap k (KRing D U) (ξ ^ i)) := by
      refine (isUnit_iff_ne_zero.2 ?_).map _
      exact pow_ne_zero _ (fun h0 => by
        have := hξ.pow_eq_one; rw [h0] at this
        rw [zero_pow (NeZero.ne m)] at this; exact zero_ne_one this)
    have h2 : ψ (algebraMap k (KRing D U) (ξ ^ i) * AdjoinRoot.root (poly D U) *
        algebraMap k (KRing D U) (ξ ^ (d + 1) - 1)) = 0 := by
      have : algebraMap k (KRing D U) (ξ ^ i) * AdjoinRoot.root (poly D U) *
          algebraMap k (KRing D U) (ξ ^ (d + 1) - 1) =
          algebraMap k (KRing D U) (ξ ^ (i + (d + 1))) * AdjoinRoot.root (poly D U) -
          algebraMap k (KRing D U) (ξ ^ i) * AdjoinRoot.root (poly D U) := by
        simp only [map_sub, map_pow, map_one]; ring
      rw [this, map_sub, show i + (d + 1) = i + d + 1 by ring, h, sub_self]
    have hU : IsUnit (algebraMap k (KRing D U) (ξ ^ i) * AdjoinRoot.root (poly D U) *
        algebraMap k (KRing D U) (ξ ^ (d + 1) - 1)) :=
      (hξi.mul isUnit_root).mul hu
    have := (hU.map ψ).ne_zero
    exact this h2
  rcases lt_trichotomy i j with h1 | h1 | h1
  · exact (key i j h1 hj h).elim
  · exact h1
  · exact (key j i h1 hi h.symm).elim

/-- **Agreement axiom 2**: the twisting element is unique on a nonempty scheme (`ξ^a t = t` with
`t` a unit and `a ∈ ℤ/m` forces `a = 0`, as `m` is invertible and `ξ` primitive). [sorried] -/
theorem eq_of_comp_eq_actPow (_hD : IsUnit (D : A)) {V : Scheme.{u}} [Nonempty V]
    (x : V ⟶ Spec (.of (KRing D U))) {h h' : Multiplicative (ZMod m)}
    (hx : x ≫ actPow (U := U) hDm hξ h = x ≫ actPow (U := U) hDm hξ h') : h = h' := by
  let ψ : KRing D U →+* Γ(V, ⊤) := ((Scheme.ΓSpecIso (.of (KRing D U))).inv ≫ x.appTop).hom
  have hψF : ∀ F : KRing D U →+* KRing D U, ∀ y,
      ψ (F y) = ((Scheme.ΓSpecIso (.of (KRing D U))).inv ≫
        (x ≫ Spec.map (CommRingCat.ofHom F)).appTop).hom y := by
    intro F y
    rw [Scheme.Hom.comp_appTop]
    exact congrArg (fun g => g.hom y)
      (Scheme.ΓSpecIso_inv_naturality_assoc (CommRingCat.ofHom F) x.appTop)
  have hψ2 : ∀ y, ψ (actHom (U := U) hDm hξ h y) = ψ (actHom (U := U) hDm hξ h' y) := by
    intro y
    have e1 := hψF (actHom (U := U) hDm hξ h).toRingHom y
    have e2 := hψF (actHom (U := U) hDm hξ h').toRingHom y
    refine e1.trans (Eq.trans ?_ e2.symm)
    exact congrArg (fun g => ((Scheme.ΓSpecIso (.of (KRing D U))).inv ≫ Scheme.Hom.appTop
      g).hom y) hx
  have : Nonempty (⊤ : V.Opens) := ⟨⟨Classical.arbitrary V, trivial⟩⟩
  have := eq_of_map_pow_mul_root (U := U) hξ ψ
    (ZMod.val_lt (Multiplicative.toAdd h)) (ZMod.val_lt (Multiplicative.toAdd h'))
    (by
      have := hψ2 (AdjoinRoot.root (poly D U))
      simpa [actHom] using this)
  have h3 : (Multiplicative.toAdd h) = Multiplicative.toAdd h' := ZMod.val_injective _ this
  exact h3

/-- **The Kummer cover `t ↦ t^m` as an `EtaleGaloisCovering`** of `W = {s^c = U}` with group
`ℤ/m`, for `D = m c` (CS-E3 §2.4 step C, `S-GC`).  The statement requires `Z` irreducible, which
is `irreducibleSpace_kummer`. -/
def galoisCovering [Fintype k] [IsDomain A] (hk : D ∣ Fintype.card k - 1)
    (hU : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ D → ∀ v : FractionRing A, v ^ ℓ ≠ algebraMap A _ (U : A))
    (hD : IsUnit (D : A)) (hc : IsUnit (c : A)) :
    EtaleGaloisCovering (Spec (.of (KRing c U))) (Multiplicative (ZMod m)) :=
  haveI := etale_powSpec (U := U) hDm hD hc
  {
  cover := powCover hDm hD hc
  act a := actPow (U := U) hDm hξ a
  act_comp_hom a := actPow_comp_powSpec hDm hξ a
  act_one := actPow_one hDm hξ
  act_mul a b := actPow_mul hDm hξ a b
  surjective := surjective_powSpec hDm
  irreducibleSpace := irreducibleSpace_kummer hk hU
  exists_mem_agreeLocus a b hab w := exists_mem_agreeLocus_powSpec hDm hξ hD a b hab w
  eq_of_comp_eq {_V} _ x {_h _h'} hx := eq_of_comp_eq_actPow hDm hξ hD x hx }

end Galois

end DirichletWeylBound.CharSum.Kummer.Cover
