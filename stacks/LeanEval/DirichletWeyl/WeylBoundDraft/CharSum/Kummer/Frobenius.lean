module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Kummer.Torsor
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSheaf.Frobenius
public import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Node K1c (general degree): the Frobenius value of the Kummer character

Let `y` be a closed point of `Spec A` with finite residue field `κ(y)`.  The arithmetic Frobenius
at `y` acts on the fibre of the Kummer cover `z^{q-1} = f` over `y` by `z ↦ z^{#κ(y)}
= Nm_{κ(y)/𝔽_q}(f(y)) · z`, so its Kummer character is `Nm_{κ(y)/𝔽_q}(f(y)) ∈ 𝔽_qˣ`.
(Template: `Stacks.ArtinSchreier.character_localElement`.)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial Stacks.Frobenius Stacks.EtaleCohomology
  Stacks.ArtinSchreier

universe u

namespace DirichletWeylBound.CharSum.Kummer

variable (k : Type u) [Field k] [Fintype k] {A : Type u} [CommRing A] [Algebra k A] (f : Aˣ)

/-- The norm `Nm_{κ(y)/k}(f(y)) ∈ kˣ` of the value of the unit `f` at the point `y`. -/
def normUnit (y : Spec (.of A)) [Finite ((Spec (.of A)).residueField y)] : kˣ :=
  letI := residueAlgebra k A y
  Units.map (Algebra.norm k : _ →* k) (Units.map (residueRingHom A y).toMonoidHom f)

omit [Fintype k] in
theorem coe_normUnit (y : Spec (.of A)) [Finite ((Spec (.of A)).residueField y)] :
    ((normUnit k f y : kˣ) : k) =
      (letI := residueAlgebra k A y; Algebra.norm k (residueRingHom A y (f : A))) := rfl

variable {k f}

instance (y : Spec (.of A)) : (PrimeSpectrum.asIdeal (R := A) y).IsPrime :=
  PrimeSpectrum.isPrime (R := A) y

omit [Fintype k] in
/-- The evaluation `A → κ(y)` is `A → Ideal.ResidueField` followed by the identification
`Scheme.Spec.residueFieldIso`. -/
theorem residueRingHom_eq (y : Spec (.of A)) :
    residueRingHom A y = (Scheme.Spec.residueFieldIso (.of A) y).inv.hom.comp
      (algebraMap A y.asIdeal.ResidueField) := by
  unfold residueRingHom
  rw [← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField, ← Spec.map_comp]
  rw [Spec.preimage_map]
  rfl

omit [Fintype k] in
/-- For a closed point `y`, `A/𝔪_y ≃ κ(y)` as `k`-algebras (the `k`-structure on `κ(y)` being
`residueAlgebra`). -/
theorem norm_quotient_eq_norm_residueRingHom (y : closedPoints (Spec (.of A))) (a : A) :
    Algebra.norm k (Ideal.Quotient.mk (PrimeSpectrum.asIdeal y.1) a) =
      (letI := residueAlgebra k A y.1; Algebra.norm k (residueRingHom A y.1 a)) := by
  let := residueAlgebra k A y.1
  have : (PrimeSpectrum.asIdeal y.1).IsMaximal
    := PrimeSpectrum.isClosed_singleton_iff_isMaximal _ |>.1 y.2
  let F : A →ₐ[k] (Spec (.of A)).residueField y.1 := { residueRingHom A y.1 with commutes'
    := fun _ => rfl }
  let L := Ideal.Quotient.liftₐ (PrimeSpectrum.asIdeal y.1) F (fun b hb => by
    change residueRingHom A y.1 b = 0
    rw [residueRingHom_eq]
    simp only [RingHom.comp_apply]
    rw [(Ideal.algebraMap_residueField_eq_zero (I := PrimeSpectrum.asIdeal y.1)).2 hb, map_zero])
  have hL : ∀ a : A, L (Ideal.Quotient.mk _ a) = residueRingHom A y.1 a := fun a => rfl
  have hb : Function.Bijective L := by
    have h1 := Ideal.bijective_algebraMap_quotient_residueField (PrimeSpectrum.asIdeal y.1)
    have h2 : (L : _ → _) = (Scheme.Spec.residueFieldIso (.of A) y.1).inv.hom ∘
        algebraMap (A ⧸ PrimeSpectrum.asIdeal y.1) (PrimeSpectrum.asIdeal y.1).ResidueField := by
      ext b
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
      rw [Function.comp_apply, ← Ideal.Quotient.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply, ← RingHom.comp_apply]
      change residueRingHom A y.1 a = _
      rw [residueRingHom_eq]
    rw [h2]
    exact ((Scheme.Spec.residueFieldIso (.of A)
      y.1).commRingCatIsoToRingEquiv.symm.bijective).comp h1
  have := Algebra.norm_eq_of_algEquiv (R := k) (AlgEquiv.ofBijective L hb) (Ideal.Quotient.mk _ a)
  rw [← this]
  rfl

/-- The ring homomorphism of a point of the fibre at the geometric point at `y`, on `A`, is the
evaluation at `y` followed by `κ(y) ⊆ κ(y)^alg`. -/
theorem fiberRingHom_algebraMap_geometricPointAt (y : Spec (.of A))
    (p : (finiteEtaleFiberFunctor (geometricPointAt _ y)).obj (cover k f)) (x : A) :
    (fiberRingHom p).hom (algebraMap A (KRing k f) x) =
      algebraMap ((Spec (.of A)).residueField y) (AlgebraicClosure ((Spec (.of A)).residueField y))
        (residueRingHom A y x) := by
  have h : CommRingCat.ofHom (algebraMap A (KRing k f)) ≫ fiberRingHom p =
      Spec.preimage ((Spec (.of A)).fromSpecResidueField y) ≫
        CommRingCat.ofHom (algebraMap ((Spec (.of A)).residueField y)
          (AlgebraicClosure ((Spec (.of A)).residueField y))) := by
    apply Spec.map_injective
    refine (Spec.map_comp _ _).trans (Eq.trans ?_ (Spec.map_comp _ _).symm)
    rw [spec_map_fiberRingHom, Spec.map_preimage]
    exact p.2
  exact congrArg (fun f => f.hom x) h

/-- **An element of `π₁` acting on geometric fibres at `y` as the arithmetic Frobenius moves the
fibre of the Kummer cover by `Nm_{κ(y)/k}(f(y))`**. -/
theorem smul_eq_of_arithmeticFrobenius [ConnectedSpace (Spec (.of A))]
    (y : Spec (.of A)) [Finite ((Spec (.of A)).residueField y)]
    (σ : EtaleFundamentalGroup (Spec (.of A)) (geometricPointAt _ y))
    (hσ : ∀ (V : FiniteEtaleOver (Spec (.of A))) (q : finiteEtaleFiber (geometricPointAt _ y) V),
      ((σ.asIso.app V).hom q).1 =
        Spec.map (CommRingCat.ofHom (residueGeometricFrobenius _ y).symm.toAlgHom.toRingHom) ≫ q.1)
    (p : (finiteEtaleFiberFunctor (geometricPointAt _ y)).obj (cover k f)) :
    σ • p = (finiteEtaleFiberFunctor _).map (coverScale k f (normUnit k f y)) p := by
  let := residueAlgebra k A y
  let : Algebra k (AlgebraicClosure ((Spec (.of A)).residueField y)) :=
    ((fiberRingHom p).hom.comp (algebraMap k (KRing k f))).toAlgebra
  have hk : ∀ a : k, algebraMap k (AlgebraicClosure ((Spec (.of A)).residueField y)) a =
      algebraMap ((Spec (.of A)).residueField y) (AlgebraicClosure ((Spec (.of A)).residueField y))
        (algebraMap k ((Spec (.of A)).residueField y) a) := fun a => by
    change (fiberRingHom p).hom (algebraMap k (KRing k f) a) = _
    rw [IsScalarTower.algebraMap_apply k A (KRing k f), fiberRingHom_algebraMap_geometricPointAt]
    rfl
  have hσp : fiberRingHom (σ • p) = fiberRingHom p ≫
      CommRingCat.ofHom (residueGeometricFrobenius _ y).symm.toAlgHom.toRingHom := by
    apply Spec.map_injective
    refine (spec_map_fiberRingHom _).trans (Eq.trans ?_ (Spec.map_comp _ _).symm)
    refine (hσ (cover k f) p).trans ?_
    rw [spec_map_fiberRingHom]
    rfl
  apply fiber_ext
  apply CommRingCat.hom_ext
  refine AdjoinRoot.ringHom_ext ?_ ?_
  · ext x
    exact (fiberRingHom_algebraMap _ p x).trans (fiberRingHom_algebraMap p _ x)
  · change fiberRoot _ = fiberRoot _
    rw [fiberRoot, hσp, fiberRoot, fiberRingHom_map_coverScale]
    change (residueGeometricFrobenius _ y).symm (fiberRoot p) =
      (fiberRingHom p).hom (scale k f _ (AdjoinRoot.root (poly k f)))
    rw [residueGeometricFrobenius_symm_apply, scale_root, map_mul]
    change fiberRoot p ^ Nat.card ((Spec (.of A)).residueField y) =
      algebraMap k (AlgebraicClosure ((Spec (.of A)).residueField y)) _ * fiberRoot p
    have hN : Nat.card ((Spec (.of A)).residueField y) =
        Fintype.card k ^ Module.finrank k ((Spec (.of A)).residueField y) := by
      rw [Module.natCard_eq_pow_finrank (K := k), Nat.card_eq_fintype_card]
    have hdvd : Fintype.card k - 1 ∣ Nat.card ((Spec (.of A)).residueField y) - 1 := by
      rw [hN]
      simpa using Nat.sub_dvd_pow_sub_pow (Fintype.card k) 1 _
    obtain ⟨m, hm⟩ := hdvd
    have hpos : 0 < Nat.card ((Spec (.of A)).residueField y) := Nat.card_pos
    have h1 : fiberRoot p ^ Nat.card ((Spec (.of A)).residueField y) =
        fiberRoot p * (fiberRoot p ^ (Fintype.card k - 1)) ^ m := by
      rw [← pow_mul, ← hm, ← pow_succ']
      congr 1; omega
    have hnorm : (algebraMap k ((Spec (.of A)).residueField y)) (Algebra.norm k
        (residueRingHom A y (f : A))) = (residueRingHom A y (f : A)) ^ m := by
      rw [FiniteField.algebraMap_norm_eq_pow, Nat.card_eq_fintype_card (α := k), hm,
        Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (card_sub_one_ne_zero k))]
    rw [h1, fiberRoot_pow, fiberRingHom_algebraMap_geometricPointAt, mul_comm,
      coe_normUnit, hk, hnorm, map_pow]

/-- **The Kummer character of the arithmetic Frobenius element at a closed point `y` is
`Nm_{κ(y)/k}(f(y))`**, at the geometric point over `y`. (General-degree form of
`character_localElement`.) -/
theorem character_localElement_norm [ConnectedSpace (Spec (.of A))]
    (y : closedPoints (Spec (.of A))) [Finite ((Spec (.of A)).residueField y.1)]
    (base : GeometricPoint (Spec (.of A)))
    (t : finiteEtaleFiberFunctor (geometricPointAt _ y.1) ≅ finiteEtaleFiberFunctor base)
    (p₀ : (finiteEtaleFiberFunctor (geometricPointAt _ y.1)).obj (cover k f)) :
    character k f (geometricPointAt _ y.1) p₀
      (frobeniusDataOfPath base y t).localElement = normUnit k f y.1 :=
  character_eq_of_smul k f _ p₀ _ p₀
    (smul_eq_of_arithmeticFrobenius y.1 _ (localElement_app_coe base y t) p₀)

/-- **Frobenius value** (arithmetic convention): for a closed point `y` with residue field of
degree one over `k`, and `u ∈ kˣ` the value `f(y)`, the element of `π₁` acting on geometric
fibres at `y` as the arithmetic Frobenius `z ↦ z^q` has Kummer character `u`.
(The geometric Frobenius is the inverse, with character `u⁻¹`.) -/
theorem character_localElement [ConnectedSpace (Spec (.of A))]
    (y : closedPoints (Spec (.of A)))
    [Finite ((Spec (.of A)).residueField y.1)]
    (hy : Nat.card ((Spec (.of A)).residueField y.1) = Fintype.card k)
    (u : kˣ) (hu : (letI := Stacks.ArtinSchreier.residueAlgebra k A y.1;
      algebraMap k ((Spec (.of A)).residueField y.1) u) =
      Stacks.ArtinSchreier.residueRingHom A y.1 f)
    (base : GeometricPoint (Spec (.of A)))
    (t : finiteEtaleFiberFunctor (geometricPointAt _ y.1) ≅ finiteEtaleFiberFunctor base)
    (p₀ : (finiteEtaleFiberFunctor (geometricPointAt _ y.1)).obj (cover k f)) :
    character k f (geometricPointAt _ y.1) p₀
      (frobeniusDataOfPath base y t).localElement = u := by
  rw [character_localElement_norm y base t p₀]
  let := residueAlgebra k A y.1
  have hr : Module.finrank k ((Spec (.of A)).residueField y.1) = 1 := by
    have h := Module.natCard_eq_pow_finrank (K := k) (V := (Spec (.of A)).residueField y.1)
    rw [hy, Nat.card_eq_fintype_card (α := k)] at h
    exact ((Nat.pow_right_injective (Fintype.one_lt_card (α := k)) (by simpa using h.symm)))
  apply Units.ext
  rw [coe_normUnit, ← hu, Algebra.norm_algebraMap, hr, pow_one]

/-- **The Kummer character of the geometric Frobenius element at a closed point `y` (transported
to the base point `x` along `t`) is `Nm_{κ(y)/k}(f(y))⁻¹`.** -/
theorem character_frobenius_inv [ConnectedSpace (Spec (.of A))]
    (x : GeometricPoint (Spec (.of A)))
    (p₀ : (finiteEtaleFiberFunctor x).obj (cover k f))
    (y : closedPoints (Spec (.of A))) [Finite ((Spec (.of A)).residueField y.1)]
    (t : finiteEtaleFiberFunctor (geometricPointAt _ y.1) ≅ finiteEtaleFiberFunctor x) :
    character k f x p₀ (frobeniusDataOfPath x y t).element⁻¹ = (normUnit k f y.1)⁻¹ := by
  set q₀ : (finiteEtaleFiberFunctor (geometricPointAt _ y.1)).obj (cover k f) :=
    (t.inv.app (cover k f)).hom p₀
  have h1 := (torsorCover k f).character_etaleFundamentalGroupMulEquiv t q₀ p₀
    (frobeniusDataOfPath x y t).localElement
  have h2 := character_localElement_norm (f := f) y x t q₀
  have h3 : character k f x p₀ (frobeniusDataOfPath x y t).element =
      normUnit k f y.1 := by
    rw [← h2]
    change (mulEquiv (k := k)) ((torsorCover k f).character x p₀
      (etaleFundamentalGroupMulEquiv t (frobeniusDataOfPath x y t).localElement)) = _
    rw [h1]
    rfl
  rw [map_inv, h3]

end DirichletWeylBound.CharSum.Kummer
