module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSheaf.Frobenius
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.TorsorCharacter
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.AdjoinRoot

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# The quadratic (Kummer double cover) character of `π₁`

For a ring `A` in which `2` is a unit and a unit `G ∈ Aˣ`, the algebra `A[Y]/(Y² - G)` is finite
étale over `A`, and `ZMod 2` acts on it by `Y ↦ -Y`, simply transitively on geometric fibres.
Hence `Spec A[Y]/(Y² - G) → Spec A` is a `ZMod 2`-torsor cover, giving a character of `π₁`.

Mirrors the Artin–Schreier cover of `Stacks.ArtinSchreier`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial Stacks.Frobenius Stacks.EtaleCohomology

universe u

namespace ChowlaDraft.QuadraticCover

section Algebra

variable {A : Type u} [CommRing A] (G : A)

/-- The polynomial `Y² - G`. -/
def poly : A[X] := Polynomial.X ^ 2 - C G

/-- The polynomial `X² - G` is monic. -/
lemma monic_poly : (poly G).Monic := monic_X_pow_sub_C _ (by norm_num)

/-- The derivative of `X² - G` is `2 X`. -/
lemma derivative_poly : derivative (poly G) = C 2 * Polynomial.X := by
  rw [poly, derivative_sub, derivative_X_pow, derivative_C, sub_zero]
  simp only [Nat.cast_ofNat, map_ofNat]
  ring

/-- The double cover algebra `A[Y]/(Y² - G)`. -/
abbrev Ring := AdjoinRoot (poly G)

/-- The adjoined root squares to `G`. -/
lemma root_sq : (AdjoinRoot.root (poly G)) ^ 2 = algebraMap A (Ring G) G := by
  have h := AdjoinRoot.eval₂_root (poly G)
  rw [poly, eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at h
  exact h

/-- The algebra `A[√G]` is finite over `A`. -/
instance finite_ring : Module.Finite A (Ring G) :=
  (AdjoinRoot.powerBasis' (monic_poly G)).finite

variable {G}

/-- `Y² - G` with `2` and `G` units is a standard étale pair. -/
def standardEtalePair (h2 : IsUnit (2 : A)) (hG : IsUnit G) : StandardEtalePair A where
  f := poly G
  monic_f := monic_poly G
  g := 1
  cond := by
    obtain ⟨u, hu⟩ := h2
    obtain ⟨v, hv⟩ := hG
    have h1 : (2 : A) * ↑u⁻¹ = 1 := by rw [← hu]; exact u.mul_inv
    have h2 : G * ↑v⁻¹ = 1 := by rw [← hv]; exact v.mul_inv
    refine ⟨C (↑u⁻¹ * ↑v⁻¹ : A) * Polynomial.X, -C (↑v⁻¹ : A), 0, ?_⟩
    have e1 : (C 2 * C (↑u⁻¹ * ↑v⁻¹ : A) : A[X]) = C (↑v⁻¹ : A) := by
      rw [← C_mul]; congr 1; rw [← mul_assoc, h1, one_mul]
    have e2 : (C G * C (↑v⁻¹ : A) : A[X]) = 1 := by rw [← C_mul, h2, C_1]
    rw [derivative_poly, pow_zero]
    unfold poly
    linear_combination Polynomial.X ^ 2 * e1 + e2

end Algebra


section Cover

variable {A : Type u} [CommRing A] {G : A}

/-- The `ZMod 2`-twist of the root: `Y` for `0`, `-Y` for `1`. -/
def signRoot (a : ZMod 2) : Ring G :=
  if a = 0 then AdjoinRoot.root (poly G) else -AdjoinRoot.root (poly G)

/-- The signed root `±√G` squares to `G`. -/
lemma signRoot_sq (a : ZMod 2) : signRoot a ^ 2 = algebraMap A (Ring G) G := by
  unfold signRoot
  split_ifs
  · exact root_sq G
  · rw [neg_sq]; exact root_sq G

/-- The automorphism `Y ↦ ±Y` of `A[Y]/(Y² - G)`. -/
def signAut (a : ZMod 2) : Ring G →ₐ[A] Ring G :=
  AdjoinRoot.liftAlgHom (poly G) (Algebra.ofId A (Ring G)) (signRoot a) (by
    change eval₂ _ _ (Polynomial.X ^ 2 - C G) = 0
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, signRoot_sq]
    simp)

/-- The sign automorphism sends the root `√G` to `signRoot a`, i.e. to `±√G`. -/
@[simp] lemma signAut_root (a : ZMod 2) :
    signAut a (AdjoinRoot.root (poly G)) = signRoot a :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

/-- Every element of `ZMod 2` is `0` or `1`. -/
lemma zmod_two_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

/-- The sign automorphism for `0` is the identity. -/
lemma signAut_zero : signAut (G := G) 0 = AlgHom.id A (Ring G) := by
  apply AdjoinRoot.algHom_ext
  simp [signRoot]

/-- The sign automorphisms form an action of `ZMod 2`: `signAut (a + b) = signAut a ∘ signAut b`. -/
lemma signAut_add (a b : ZMod 2) :
    signAut (G := G) (a + b) = (signAut a).comp (signAut b) := by
  apply AdjoinRoot.algHom_ext
  rw [signAut_root, AlgHom.comp_apply, signAut_root]
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl <;>
    simp [signRoot, show (1 + 1 : ZMod 2) = 0 from rfl]

variable (G)

/-- The structure morphism `Spec A[Y]/(Y² - G) → Spec A`. -/
abbrev coverHom : Spec (.of (Ring G)) ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A (Ring G)))

/-- The double cover `Spec A[√G] → Spec A` is finite. -/
instance isFinite_coverHom : IsFinite (coverHom G) := by
  rw [IsFinite.SpecMap_iff]
  exact RingHom.finite_algebraMap.2 inferInstance

variable {G}

/-- The double cover algebra is étale when `2` and `G` are units. -/
theorem etale_ring (h2 : IsUnit (2 : A)) (hG : IsUnit G) : Algebra.Etale A (Ring G) := by
  let P := standardEtalePair h2 hG
  let e : P.Ring ≃ₐ[A] Ring G :=
    P.equivAwayAdjoinRoot.trans
    ((IsLocalization.atUnits (Ring G) (Submonoid.powers (AdjoinRoot.mk (poly G) (1 : A[X])))
      (S := Localization.Away (AdjoinRoot.mk (poly G) (1 : A[X]))) (by
        rintro _ ⟨n, rfl⟩
        change IsUnit ((AdjoinRoot.mk (poly G) (1 : A[X])) ^ n)
        rw [map_one, one_pow]
        exact isUnit_one)).symm.restrictScalars A)
  haveI := Algebra.IsStandardEtale.of_equiv e
  exact inferInstance

/-- **The quadratic cover is étale**: if `2` and `G` are units of `A`, then `Spec A[√G] → Spec A` is étale. -/
theorem etale_coverHom (h2 : IsUnit (2 : A)) (hG : IsUnit G) : Etale (coverHom G) := by
  rw [HasRingHomProperty.Spec_iff (P := @Etale)]
  haveI := etale_ring h2 hG
  exact RingHom.etale_algebraMap.2 inferInstance

variable (G)

/-- **The Kummer double cover** `Y² = G` of `Spec A`, a finite étale cover. -/
def cover (h2 : IsUnit (2 : A)) (hG : IsUnit G) : FiniteEtaleOver (Spec (.of A)) :=
  haveI := etale_coverHom h2 hG
  MorphismProperty.Over.mk ⊤ (coverHom G) ⟨inferInstance, inferInstance⟩

/-- The involution `Y ↦ -Y` (or the identity) as an endomorphism of the cover over `Spec A`. -/
def coverSign (h2 : IsUnit (2 : A)) (hG : IsUnit G) (a : ZMod 2) :
    cover G h2 hG ⟶ cover G h2 hG :=
  MorphismProperty.Over.homMk (Spec.map (CommRingCat.ofHom (signAut a).toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    ext x
    exact (signAut a).commutes x)

/-- The deck transformation for `0 ∈ ZMod 2` is the identity. -/
lemma coverSign_zero (h2 : IsUnit (2 : A)) (hG : IsUnit G) : coverSign G h2 hG 0 = 𝟙 _ := by
  ext : 1
  show Spec.map _ = 𝟙 _
  rw [signAut_zero]
  exact Spec.map_id _

/-- The deck transformations `coverSign` form an action of `ZMod 2`. -/
lemma coverSign_add (h2 : IsUnit (2 : A)) (hG : IsUnit G) (a b : ZMod 2) :
    coverSign G h2 hG (a + b) = coverSign G h2 hG a ≫ coverSign G h2 hG b := by
  ext : 1
  show Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp, signAut_add]
  rfl

end Cover


section Torsor

variable {A : Type u} [CommRing A] {G : A} (h2 : IsUnit (2 : A)) (hG : IsUnit G)

/-- The ring homomorphism `A[Y]/(Y² - G) → Ω` of a point of a geometric fibre. -/
def fiberRingHom {s : GeometricPoint (Spec (.of A))}
    (p : (finiteEtaleFiberFunctor s).obj (cover G h2 hG)) :
    CommRingCat.of (Ring G) ⟶ .of s.residueField :=
  Spec.preimage p.1

/-- The map `Spec` of the fibre ring homomorphism of a fibre point `p` recovers `p`. -/
lemma spec_map_fiberRingHom {s : GeometricPoint (Spec (.of A))}
    (p : (finiteEtaleFiberFunctor s).obj (cover G h2 hG)) :
    Spec.map (fiberRingHom h2 hG p) = p.1 :=
  Spec.map_preimage _

/-- Points of the geometric fibre of the cover are determined by their ring homomorphisms. -/
lemma fiber_ext {s : GeometricPoint (Spec (.of A))}
    {p q : (finiteEtaleFiberFunctor s).obj (cover G h2 hG)}
    (h : fiberRingHom h2 hG p = fiberRingHom h2 hG q) : p = q := by
  apply Subtype.ext
  rw [← spec_map_fiberRingHom h2 hG p, ← spec_map_fiberRingHom h2 hG q, h]

/-- All geometric fibre points agree on the image of `A`. -/
lemma fiberRingHom_algebraMap {s : GeometricPoint (Spec (.of A))}
    (p q : (finiteEtaleFiberFunctor s).obj (cover G h2 hG)) (x : A) :
    (fiberRingHom h2 hG p).hom (algebraMap A (Ring G) x) =
      (fiberRingHom h2 hG q).hom (algebraMap A (Ring G) x) := by
  have h : CommRingCat.ofHom (algebraMap A (Ring G)) ≫ fiberRingHom h2 hG p =
      CommRingCat.ofHom (algebraMap A (Ring G)) ≫ fiberRingHom h2 hG q := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, spec_map_fiberRingHom, spec_map_fiberRingHom]
    exact p.2.trans q.2.symm
  exact congrArg (fun f => f.hom x) h

/-- The deck transformation `coverSign a` acts on fibre points by precomposing the ring homomorphism with `signAut a`. -/
lemma fiberRingHom_map_coverSign {s : GeometricPoint (Spec (.of A))} (a : ZMod 2)
    (p : (finiteEtaleFiberFunctor s).obj (cover G h2 hG)) :
    fiberRingHom h2 hG ((finiteEtaleFiberFunctor s).map (coverSign G h2 hG a) p) =
      CommRingCat.ofHom (signAut a).toRingHom ≫ fiberRingHom h2 hG p := by
  apply Spec.map_injective
  rw [spec_map_fiberRingHom, Spec.map_comp, spec_map_fiberRingHom]
  rfl

/-- The value of the fibre point at the root `Y`. -/
abbrev fiberRoot {s : GeometricPoint (Spec (.of A))}
    (p : (finiteEtaleFiberFunctor s).obj (cover G h2 hG)) : s.residueField :=
  (fiberRingHom h2 hG p).hom (AdjoinRoot.root (poly G))

/-- The image of the root of a fibre point squares to the image of `G`. -/
lemma fiberRoot_sq {s : GeometricPoint (Spec (.of A))}
    (p : (finiteEtaleFiberFunctor s).obj (cover G h2 hG)) :
    fiberRoot h2 hG p ^ 2 = (fiberRingHom h2 hG p).hom (algebraMap A (Ring G) G) := by
  rw [fiberRoot, ← map_pow, root_sq]

/-- The deck transformation changes the sign of the fibre root exactly when `a ≠ 0`. -/
lemma fiberRoot_coverSign {s : GeometricPoint (Spec (.of A))} (a : ZMod 2)
    (p : (finiteEtaleFiberFunctor s).obj (cover G h2 hG)) :
    fiberRoot h2 hG ((finiteEtaleFiberFunctor s).map (coverSign G h2 hG a) p) =
      if a = 0 then fiberRoot h2 hG p else -fiberRoot h2 hG p := by
  rw [fiberRoot, fiberRingHom_map_coverSign]
  show (fiberRingHom h2 hG p).hom (signAut a (AdjoinRoot.root (poly G))) = _
  rw [signAut_root, signRoot]
  split_ifs <;> simp [fiberRoot]

/-- The root of a fibre point is nonzero (as `G` is a unit). -/
lemma fiberRoot_ne_zero {s : GeometricPoint (Spec (.of A))}
    (p : (finiteEtaleFiberFunctor s).obj (cover G h2 hG)) : fiberRoot h2 hG p ≠ 0 := by
  intro h
  have h1 := fiberRoot_sq h2 hG p
  rw [h] at h1
  have : IsUnit ((fiberRingHom h2 hG p).hom (algebraMap A (Ring G) G)) :=
    hG.map ((fiberRingHom h2 hG p).hom.comp (algebraMap A (Ring G)))
  rw [← h1] at this
  simp at this

/-- `2` is nonzero in the residue field of a geometric point (as `2` is a unit). -/
lemma two_ne_zero_residueField (s : GeometricPoint (Spec (.of A))) (p : (finiteEtaleFiberFunctor s).obj (cover G h2 hG)) :
    (2 : s.residueField) ≠ 0 := by
  have := h2.map ((fiberRingHom h2 hG p).hom.comp (algebraMap A (Ring G)))
  rw [map_ofNat] at this
  exact this.ne_zero

/-- **The Kummer double cover is a `ZMod 2`-torsor.** -/
theorem existsUnique_map_coverSign (s : GeometricPoint (Spec (.of A)))
    (p q : (finiteEtaleFiberFunctor s).obj (cover G h2 hG)) :
    ∃! a : ZMod 2, (finiteEtaleFiberFunctor s).map (coverSign G h2 hG a) p = q := by
  have h2ne := two_ne_zero_residueField h2 hG s p
  have hr := fiberRoot_ne_zero h2 hG p
  have hne : fiberRoot h2 hG p ≠ -fiberRoot h2 hG p := by
    intro h
    apply hr
    have : (2 : s.residueField) * fiberRoot h2 hG p = 0 := by linear_combination h
    exact (mul_eq_zero.1 this).resolve_left h2ne
  have hsq : (fiberRoot h2 hG q - fiberRoot h2 hG p) * (fiberRoot h2 hG q + fiberRoot h2 hG p) = 0 := by
    have := fiberRoot_sq h2 hG q
    have h' := fiberRoot_sq h2 hG p
    rw [fiberRingHom_algebraMap h2 hG q p] at this
    linear_combination this - h'
  have key : ∀ a : ZMod 2, (finiteEtaleFiberFunctor s).map (coverSign G h2 hG a) p = q ↔
      fiberRoot h2 hG q = if a = 0 then fiberRoot h2 hG p else -fiberRoot h2 hG p := by
    intro a
    constructor
    · rintro rfl
      exact fiberRoot_coverSign h2 hG a p
    · intro h
      apply fiber_ext
      apply CommRingCat.hom_ext
      refine AdjoinRoot.ringHom_ext ?_ ?_
      · ext x
        rw [RingHom.comp_apply, RingHom.comp_apply, fiberRingHom_map_coverSign]
        show (fiberRingHom h2 hG p).hom (signAut a (algebraMap A (Ring G) x)) = _
        rw [AlgHom.commutes, fiberRingHom_algebraMap h2 hG p q]
        rfl
      · show fiberRoot h2 hG ((finiteEtaleFiberFunctor s).map (coverSign G h2 hG a) p) =
          fiberRoot h2 hG q
        rw [fiberRoot_coverSign, h]
  rcases mul_eq_zero.1 hsq with h | h
  · refine ⟨0, (key 0).2 (by simpa [sub_eq_zero] using h), fun b hb => ?_⟩
    replace hb := (key b).1 hb
    rcases zmod_two_cases b with rfl | rfl
    · rfl
    · exfalso; simp at hb
      have : fiberRoot h2 hG q = fiberRoot h2 hG p := sub_eq_zero.1 h
      exact hne (this.symm.trans hb)
  · refine ⟨1, (key 1).2 (by simp; linear_combination h), fun b hb => ?_⟩
    replace hb := (key b).1 hb
    rcases zmod_two_cases b with rfl | rfl
    · exfalso; simp at hb
      have : fiberRoot h2 hG q = -fiberRoot h2 hG p := by linear_combination h
      exact hne (hb.symm.trans this)
    · rfl

end Torsor


/-- **The Kummer double cover as a torsor cover** with group `ZMod 2`. -/
def torsorCover {A : Type u} [CommRing A] (G : A) (h2 : IsUnit (2 : A)) (hG : IsUnit G)
    [ConnectedSpace (Spec (.of A))] : TorsorCover (Spec (.of A)) (ZMod 2) where
  cover := cover G h2 hG
  τ := coverSign G h2 hG
  τ_zero := coverSign_zero G h2 hG
  τ_add := coverSign_add G h2 hG
  existsUnique := existsUnique_map_coverSign h2 hG

section Frobenius

open Stacks.ArtinSchreier (residueRingHom)

variable {A : Type u} [CommRing A] {G : A} (h2 : IsUnit (2 : A)) (hG : IsUnit G)

/-- At the geometric point over `y`, the fibre ring homomorphism restricted to `A` is the residue map into the algebraic closure of the residue field. -/
lemma fiberRingHom_algebraMap_geometricPointAt (y : Spec (.of A))
    (p : (finiteEtaleFiberFunctor (geometricPointAt _ y)).obj (cover G h2 hG)) (x : A) :
    (fiberRingHom h2 hG p).hom (algebraMap A (Ring G) x) =
      algebraMap ((Spec (.of A)).residueField y) (AlgebraicClosure ((Spec (.of A)).residueField y))
        (residueRingHom A y x) := by
  have h : CommRingCat.ofHom (algebraMap A (Ring G)) ≫ fiberRingHom h2 hG p =
      Spec.preimage ((Spec (.of A)).fromSpecResidueField y) ≫
        CommRingCat.ofHom (algebraMap ((Spec (.of A)).residueField y)
          (AlgebraicClosure ((Spec (.of A)).residueField y))) := by
    apply Spec.map_injective
    refine (Spec.map_comp _ _).trans (Eq.trans ?_ (Spec.map_comp _ _).symm)
    rw [spec_map_fiberRingHom, Spec.map_preimage]
    exact p.2
  exact congrArg (fun f => f.hom x) h


/-- If `r² = g` in an extension `Ω` of a finite field `κ` of odd characteristic, then `r^|κ| = r` or `-r` according as `g` is a square in `κ` (Euler's criterion via the quadratic character). -/
lemma pow_card_eq_of_sq {κ Ω : Type*} [Field κ] [Fintype κ] [DecidableEq κ] [Field Ω]
    (ι : κ →+* Ω) (hκ : ringChar κ ≠ 2) {g : κ} (hg : g ≠ 0) {r : Ω} (hr : r ^ 2 = ι g) :
    r ^ Fintype.card κ = if quadraticChar κ g = 1 then r else -r := by
  have hodd : Fintype.card κ = 2 * (Fintype.card κ / 2) + 1 := by
    have := FiniteField.odd_card_of_char_ne_two hκ
    omega
  have hχ := quadraticChar_eq_pow_of_char_ne_two' hκ g
  set m := Fintype.card κ / 2 with hm
  have h1 : r ^ Fintype.card κ = r * ι ((quadraticChar κ g : ℤ) : κ) := by
    rw [hχ, map_pow, ← hr]
    conv_lhs => rw [hodd]
    ring
  rcases quadraticChar_dichotomy hg with h | h <;> rw [h1, h] <;> simp

/-- The sign `0 ∈ ZMod 2` if `χ = 1`, and `1` otherwise. -/
def signOfChar (χ : ℤ) : ZMod 2 := if χ = 1 then 0 else 1

/-- **An element of `π₁` acting on the geometric fibres at `y` as the arithmetic Frobenius
sends `Y` to `χ(G(y)) Y`**, `χ` the quadratic character of `κ(y)`. -/
theorem smul_eq_of_arithmeticFrobenius [ConnectedSpace (Spec (.of A))]
    (y : Spec (.of A)) [Fintype ((Spec (.of A)).residueField y)]
    [DecidableEq ((Spec (.of A)).residueField y)]
    (σ : EtaleFundamentalGroup (Spec (.of A)) (geometricPointAt _ y))
    (hσ : ∀ (V : FiniteEtaleOver (Spec (.of A))) (q : finiteEtaleFiber (geometricPointAt _ y) V),
      ((σ.asIso.hom.app V) q).1 =
        Spec.map (CommRingCat.ofHom (residueGeometricFrobenius _ y).symm.toAlgHom.toRingHom) ≫ q.1)
    (p : (finiteEtaleFiberFunctor (geometricPointAt _ y)).obj (cover G h2 hG)) :
    σ • p = (finiteEtaleFiberFunctor _).map (coverSign G h2 hG
        (signOfChar (quadraticChar _ (residueRingHom A y G)))) p := by
  have hσp : fiberRingHom h2 hG (σ • p) = fiberRingHom h2 hG p ≫
      CommRingCat.ofHom (residueGeometricFrobenius _ y).symm.toAlgHom.toRingHom := by
    apply Spec.map_injective
    refine (spec_map_fiberRingHom h2 hG _).trans (Eq.trans ?_ (Spec.map_comp _ _).symm)
    refine (hσ (cover G h2 hG) p).trans ?_
    rw [spec_map_fiberRingHom]
    rfl
  have hunit : IsUnit (residueRingHom A y G) := hG.map _
  have hchar : ringChar ((Spec (.of A)).residueField y) ≠ 2 := by
    intro h
    have := h2.map (residueRingHom A y)
    rw [map_ofNat] at this
    apply this.ne_zero
    have h' := (ringChar.spec ((Spec (.of A)).residueField y) 2).2 (by rw [h])
    exact_mod_cast h'
  apply fiber_ext h2 hG
  apply CommRingCat.hom_ext
  refine AdjoinRoot.ringHom_ext ?_ ?_
  · ext x
    exact (fiberRingHom_algebraMap h2 hG _ p x).trans (fiberRingHom_algebraMap h2 hG p _ x)
  · show fiberRoot h2 hG _ = fiberRoot h2 hG ((finiteEtaleFiberFunctor _).map _ p)
    rw [fiberRoot_coverSign, fiberRoot, hσp]
    show (residueGeometricFrobenius _ y).symm (fiberRoot h2 hG p) = _
    rw [residueGeometricFrobenius_symm_apply, Nat.card_eq_fintype_card]
    have hr : fiberRoot h2 hG p ^ 2 = algebraMap _ _ (residueRingHom A y G) := by
      rw [fiberRoot_sq, fiberRingHom_algebraMap_geometricPointAt]
    rw [pow_card_eq_of_sq (algebraMap _ (AlgebraicClosure ((Spec (.of A)).residueField y)))
      hchar hunit.ne_zero hr]
    by_cases hχ : quadraticChar ((Spec (.of A)).residueField y) (residueRingHom A y G) = 1 <;>
      simp [signOfChar, hχ]

end Frobenius


section Character

variable {A : Type u} [CommRing A] {G : A} (h2 : IsUnit (2 : A)) (hG : IsUnit G)

/-- The fibre of the Kummer double cover at any geometric point is nonempty: `G` has a square
root in an algebraically closed field. -/
lemma nonempty_fiber (x : GeometricPoint (Spec (.of A))) :
    Nonempty ((finiteEtaleFiberFunctor x).obj (cover G h2 hG)) := by
  let φ0 : A →+* x.residueField := (Spec.preimage x.hom).hom
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (φ0 G) (n := 2) (by norm_num)
  let φ : Ring G →+* x.residueField := AdjoinRoot.lift φ0 r (by
    change eval₂ _ _ (Polynomial.X ^ 2 - C G) = 0
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, hr, sub_self])
  refine ⟨⟨Spec.map (CommRingCat.ofHom φ), ?_⟩⟩
  show Spec.map _ ≫ Spec.map _ = x.hom
  rw [← Spec.map_comp]
  conv_rhs => rw [← Spec.map_preimage x.hom]
  congr 1
  ext a
  exact AdjoinRoot.lift_of (f := poly G) (h := by
    change eval₂ _ _ (Polynomial.X ^ 2 - C G) = 0
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, hr, sub_self])

/-- The group homomorphism `Multiplicative (ZMod 2) → ℤˣ`, `0 ↦ 1`, `1 ↦ -1`. -/
def signHom : Multiplicative (ZMod 2) →* ℤˣ where
  toFun m := if Multiplicative.toAdd m = 0 then 1 else -1
  map_one' := by simp
  map_mul' a b := by
    obtain ⟨a⟩ := a
    obtain ⟨b⟩ := b
    revert a b
    decide

/-- The sign homomorphism takes values in `{±1}`: its square is trivial. -/
lemma signHom_sq (m : Multiplicative (ZMod 2)) : signHom m ^ 2 = 1 := by
  obtain ⟨a⟩ := m
  revert a
  decide

/-- The sign homomorphism recovers a sign `χ = ±1` from its encoding `signOfChar χ ∈ ZMod 2`. -/
lemma signHom_signOfChar {χ : ℤ} (h : χ = 1 ∨ χ = -1) :
    ((signHom (Multiplicative.ofAdd (signOfChar χ)) : ℤˣ) : ℤ) = χ := by
  rcases h with rfl | rfl <;> simp [signHom, signOfChar]

end Character


section Main

variable {A : Type u} [CommRing A] {G : A} (h2 : IsUnit (2 : A)) (hG : IsUnit G)
  [ConnectedSpace (Spec (.of A))] (x : GeometricPoint (Spec (.of A)))

/-- The `ℤˣ`-valued quadratic character of `π₁(Spec A, x̄)` attached to the unit `G`: the sign by
which `π₁` acts on the fibre `{±√G}` of the double cover `Y² = G`. -/
def quadraticSign : EtaleFundamentalGroup (Spec (.of A)) x →* ℤˣ :=
  signHom.comp ((torsorCover G h2 hG).character x (nonempty_fiber h2 hG x).some)

/-- **The quadratic (Kummer double cover) character** `π₁(Spec A, x̄) → GL₁(ℚ_ℓ)` attached to the
unit `G`, with values `±1`. -/
def quadraticCoverCharacter (ℓ : ℕ) [Fact ℓ.Prime] :
    EtaleFundamentalGroup (Spec (.of A)) x →* GL (Fin 1) ℚ_[ℓ] :=
  (Units.map ((Matrix.scalar (Fin 1)).comp (Int.castRingHom ℚ_[ℓ])).toMonoidHom).comp
    (quadraticSign h2 hG x)

/-- The quadratic character is continuous (it factors through a finite discrete quotient). -/
theorem continuous_quadraticCoverCharacter (ℓ : ℕ) [Fact ℓ.Prime] :
    Continuous (quadraticCoverCharacter h2 hG x ℓ) := by
  let : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
  have : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
  exact (continuous_of_discreteTopology (f := fun m : Multiplicative (ZMod 2) =>
    Units.map ((Matrix.scalar (Fin 1)).comp (Int.castRingHom ℚ_[ℓ])).toMonoidHom (signHom m))).comp
    ((torsorCover G h2 hG).continuous_character x _)

/-- The values of the quadratic character square to `1`. -/
theorem quadraticSign_sq (σ : EtaleFundamentalGroup (Spec (.of A)) x) :
    quadraticSign h2 hG x σ ^ 2 = 1 := by
  rw [quadraticSign, MonoidHom.comp_apply]
  exact signHom_sq _

/-- The quadratic cover character of the étale fundamental group takes values in `{±1}`: its square is `1`. -/
theorem quadraticCoverCharacter_sq (ℓ : ℕ) [Fact ℓ.Prime]
    (σ : EtaleFundamentalGroup (Spec (.of A)) x) :
    quadraticCoverCharacter h2 hG x ℓ σ ^ 2 = 1 := by
  rw [quadraticCoverCharacter, MonoidHom.comp_apply, ← map_pow, quadraticSign_sq, map_one]

end Main


section FrobeniusCharacter

open Stacks.ArtinSchreier (residueRingHom)

variable {A : Type u} [CommRing A] {G : A} (h2 : IsUnit (2 : A)) (hG : IsUnit G)
  [ConnectedSpace (Spec (.of A))] (x : GeometricPoint (Spec (.of A)))

/-- The quadratic sign of the inverse of the Frobenius element at `y` (for any path `t`) is
the quadratic character of `G(y)`. -/
theorem quadraticSign_frobeniusElement_inv (y : closedPoints (Spec (.of A)))
    [Fintype ((Spec (.of A)).residueField y.1)] [DecidableEq ((Spec (.of A)).residueField y.1)]
    (t : finiteEtaleFiberFunctor (geometricPointAt _ y.1) ≅ finiteEtaleFiberFunctor x) :
    ((quadraticSign h2 hG x ((frobeniusDataOfPath x y t).element⁻¹) : ℤˣ) : ℤ) =
      quadraticChar _ (residueRingHom A y.1 G) := by
  have hunit : IsUnit (residueRingHom A y.1 G) := hG.map _
  have hchar : ringChar ((Spec (.of A)).residueField y.1) ≠ 2 := by
    intro h
    have := h2.map (residueRingHom A y.1)
    rw [map_ofNat] at this
    apply this.ne_zero
    have h' := (ringChar.spec ((Spec (.of A)).residueField y.1) 2).2 (by rw [h])
    exact_mod_cast h'
  set p₀ := (nonempty_fiber h2 hG (geometricPointAt _ y.1)).some
  have hloc : Multiplicative.toAdd ((torsorCover G h2 hG).character (geometricPointAt _ y.1) p₀
      (frobeniusDataOfPath x y t).localElement) =
        signOfChar (quadraticChar _ (residueRingHom A y.1 G)) :=
    (torsorCover G h2 hG).character_eq_of_smul _ p₀ _ p₀
      (smul_eq_of_arithmeticFrobenius h2 hG y.1 _ (localElement_app_coe x y t) p₀)
  have h1 := (torsorCover G h2 hG).character_etaleFundamentalGroupMulEquiv t p₀
    (nonempty_fiber h2 hG x).some (frobeniusDataOfPath x y t).localElement
  have h3 : quadraticSign h2 hG x ((frobeniusDataOfPath x y t).element⁻¹) =
      signHom (Multiplicative.ofAdd (signOfChar (quadraticChar _ (residueRingHom A y.1 G)))) := by
    rw [quadraticSign, MonoidHom.comp_apply, map_inv]
    have : (torsorCover G h2 hG).character x (nonempty_fiber h2 hG x).some
        (frobeniusDataOfPath x y t).element = Multiplicative.ofAdd (signOfChar
          (quadraticChar _ (residueRingHom A y.1 G))) := by
      refine h1.trans ?_
      rw [← hloc]; rfl
    rw [this]
    congr 1
    rw [← ofAdd_neg, CharTwo.neg_eq]
  rw [h3]
  exact signHom_signOfChar (quadraticChar_dichotomy hunit.ne_zero)

end FrobeniusCharacter

section Main2

open Stacks.ArtinSchreier (residueRingHom)

variable {A : Type u} [CommRing A] {G : A} (h2 : IsUnit (2 : A)) (hG : IsUnit G)
  [ConnectedSpace (Spec (.of A))] (x : GeometricPoint (Spec (.of A)))

/-- **Frobenius of the quadratic character.** For a scheme `Spec A` of finite type over a finite
field and a closed point `y` with finite residue field `κ(y)`, the quadratic (Kummer double cover)
character takes the geometric Frobenius element `F_y` to the scalar `χ(G(y)) = ±1`, with `χ` the
quadratic character of `κ(y)` and `G(y)` the image of `G` in `κ(y)`. -/
theorem quadraticCoverCharacter_geometricFrobeniusFamily (ℓ : ℕ) [Fact ℓ.Prime]
    {k : Type u} [Field k] [Finite k] (f : Spec (.of A) ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    (y : closedPoints (Spec (.of A)))
    [Fintype ((Spec (.of A)).residueField y.1)] [DecidableEq ((Spec (.of A)).residueField y.1)] :
    ((quadraticCoverCharacter h2 hG x ℓ (geometricFrobeniusFamily f x y) :
        GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) =
      Matrix.scalar (Fin 1) (((quadraticChar _ (residueRingHom A y.1 G) : ℤ) : ℚ_[ℓ])) := by
  have h := quadraticSign_frobeniusElement_inv h2 hG x y
    (nonempty_finiteEtaleFiberFunctorIso (Spec (.of A)) (geometricPointAt _ y.1) x).some
  rw [quadraticCoverCharacter, MonoidHom.comp_apply]
  show ((Units.map ((Matrix.scalar (Fin 1)).comp (Int.castRingHom ℚ_[ℓ])).toMonoidHom
    (quadraticSign h2 hG x (frobeniusDataOfPath x y _).element⁻¹) : (Matrix (Fin 1) (Fin 1) ℚ_[ℓ])ˣ) :
    Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) = _
  simp only [Units.coe_map, MonoidHom.coe_coe, RingHom.coe_comp, Function.comp_apply,
    eq_intCast, h]
  rfl

end Main2

/-- For a `k`-algebra `A` with `ringChar k ≠ 2` (`k` a field), `2` is a unit in `A`. -/
theorem isUnit_two_of_ringChar {k : Type*} [Field k] (hk : ringChar k ≠ 2) {A : Type*}
    [CommRing A] [Algebra k A] : IsUnit (2 : A) := by
  have h : IsUnit (2 : k) := (Ring.two_ne_zero hk).isUnit
  have := h.map (algebraMap k A)
  rwa [map_ofNat] at this

end ChowlaDraft.QuadraticCover
