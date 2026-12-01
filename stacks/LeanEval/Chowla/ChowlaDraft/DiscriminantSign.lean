module

public import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors

Selected and adapted from TauCetiProject/TauCeti commit
249571eb177ba5bb5e92afa37fdc881190bee194:
RingTheory/Polynomial/Resultant/Discriminant.lean,
RingTheory/Polynomial/Roots.lean, and
FieldTheory/GaloisGroups/Discriminant/Basic.lean.
Exact source hashes and retained line ranges are recorded under
TASKS/derivative_fibers/discriminant-sign/.
-/

/-! The root-difference square root of the discriminant and its automorphism sign. -/

namespace ChowlaAndTwinPrimeOverFqT

open Finset Polynomial

variable {R S : Type*} [CommRing R] [CommRing S]

/-- For a monic polynomial, the resultant of `f` and `f.derivative`, taken at the degree bounds
`f.natDegree` and `f.natDegree - 1` that the Sylvester matrix of the discriminant uses, is the
discriminant up to the sign `(-1) ^ (n * (n - 1) / 2)`.

This is the monic case of `Polynomial.resultant_deriv`: the leading coefficient of that lemma is
`1`, and its positive-degree hypothesis is unnecessary, the constant polynomial `1` being
covered. -/
theorem _root_.Polynomial.Monic.resultant_deriv {f : R[X]} (hf : f.Monic) :
    f.resultant f.derivative f.natDegree (f.natDegree - 1) =
      (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) * f.discr := by
  rcases Nat.eq_zero_or_pos f.natDegree with h | h
  · obtain rfl := eq_one_of_monic_natDegree_zero hf h
    have h1 : (1 : R[X]).discr = 1 := by simpa using discr_C (R := R) 1
    simp [h1]
  · rw [_root_.Polynomial.resultant_deriv (natDegree_pos_iff_degree_pos.mp h), hf.leadingCoeff,
      mul_one]

private noncomputable def DiscriminantAux.sylvesterDerivIndexEquiv {f : R[X]} (φ : R →+* S)
    (hdeg : (f.map φ).natDegree = f.natDegree) :
    Fin ((f.map φ).natDegree - 1 + (f.map φ).natDegree) ≃
      Fin (f.natDegree - 1 + f.natDegree) :=
  finCongr (by rw [hdeg])

@[simp]
private theorem DiscriminantAux.sylvesterDerivIndexEquiv_symm_val {f : R[X]} (φ : R →+* S)
    (hdeg : (f.map φ).natDegree = f.natDegree)
    (i : Fin (f.natDegree - 1 + f.natDegree)) :
    ((sylvesterDerivIndexEquiv φ hdeg).symm i : ℕ) = i := rfl

private theorem DiscriminantAux.sylvesterDerivIndexEquiv_symm_castAdd {f : R[X]} (φ : R →+* S)
    (hdeg : (f.map φ).natDegree = f.natDegree) (j : Fin (f.natDegree - 1)) :
    (sylvesterDerivIndexEquiv φ hdeg).symm (Fin.castAdd f.natDegree j) =
      Fin.castAdd (f.map φ).natDegree (Fin.cast (congrArg (· - 1) hdeg.symm) j) := by
  apply Fin.ext
  rfl

private theorem DiscriminantAux.sylvesterDerivIndexEquiv_symm_natAdd {f : R[X]} (φ : R →+* S)
    (hdeg : (f.map φ).natDegree = f.natDegree) (j : Fin f.natDegree) :
    (sylvesterDerivIndexEquiv φ hdeg).symm (Fin.natAdd (f.natDegree - 1) j) =
      Fin.natAdd ((f.map φ).natDegree - 1) (Fin.cast hdeg.symm j) := by
  apply Fin.ext
  simp [sylvesterDerivIndexEquiv, hdeg]

/-- Mapping coefficients preserves `sylvesterDeriv` after transporting its degree-dependent
indices. The definition must be unfolded here because Mathlib supplies `sylvester_map_map`, but
no corresponding map lemma for the modified bottom row of `sylvesterDeriv`. -/
private theorem DiscriminantAux.sylvesterDeriv_map_reindex {f : R[X]} (φ : R →+* S)
    (hdeg : (f.map φ).natDegree = f.natDegree) :
    Matrix.reindex (sylvesterDerivIndexEquiv φ hdeg) (sylvesterDerivIndexEquiv φ hdeg)
      (f.map φ).sylvesterDeriv = φ.mapMatrix f.sylvesterDeriv := by
  classical
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, RingHom.mapMatrix_apply,
    Matrix.map_apply, sylvesterDeriv, hdeg]
  by_cases hzero : f.natDegree = 0
  · simp [hzero]
  · simp only [hzero, ↓reduceDIte]
    by_cases hi : (i : ℕ) = 2 * f.natDegree - 2
    · by_cases hj₁ : (j : ℕ) = f.natDegree - 2
      · simp [Matrix.updateRow_apply, Fin.ext_iff, hi, hj₁]
      · by_cases hj₂ : (j : ℕ) = 2 * f.natDegree - 2
        · simp [Matrix.updateRow_apply, Fin.ext_iff, hi, hj₂]
          split_ifs <;> simp
        · simp [Matrix.updateRow_apply, Fin.ext_iff, hi, hj₁, hj₂]
    · simp only [Matrix.updateRow_apply, Fin.ext_iff, hi, ite_false]
      induction j using Fin.addCases with
      | left j =>
          rw [sylvesterDerivIndexEquiv_symm_castAdd φ hdeg j]
          simp [sylvesterDerivIndexEquiv, hdeg, hi, sylvester, derivative_map]
          split_ifs <;> simp
      | right j =>
          rw [sylvesterDerivIndexEquiv_symm_natAdd φ hdeg j]
          simp [sylvesterDerivIndexEquiv, hdeg, hi, sylvester, derivative_map]
          split_ifs <;> simp

/-- Base change of the discriminant along a ring morphism that preserves the degree. -/
theorem _root_.Polynomial.discr_map_of_natDegree_eq {f : R[X]} (φ : R →+* S)
    (hdeg : (f.map φ).natDegree = f.natDegree) :
    (f.map φ).discr = φ f.discr := by
  classical
  simp only [discr, hdeg, map_mul, map_pow, map_neg, map_one]
  congr 1
  rw [RingHom.map_det]
  let e := DiscriminantAux.sylvesterDerivIndexEquiv φ hdeg
  rw [← Matrix.det_reindex_self e]
  congr 1
  exact DiscriminantAux.sylvesterDeriv_map_reindex φ hdeg

/-- Base change of the discriminant along a ring morphism, for a monic polynomial. Monicity
ensures that the degree is preserved. -/
@[simp]
theorem _root_.Polynomial.Monic.discr_map {f : R[X]} (hf : f.Monic) (φ : R →+* S) :
    (f.map φ).discr = φ f.discr := by
  nontriviality S
  exact Polynomial.discr_map_of_natDegree_eq φ (hf.natDegree_map φ)

/-- For a monic polynomial that splits, the product of the derivative over the root multiset is
the discriminant, up to the sign `(-1) ^ (n * (n - 1) / 2)`. After base change and identification
of the roots with conjugates, this yields the corresponding norm formula. -/
theorem _root_.Polynomial.Monic.prod_roots_eval_derivative [IsDomain R] {f : R[X]} (hf : f.Monic)
    (hs : f.Splits) : (f.roots.map fun a ↦ eval a f.derivative).prod =
      (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) * f.discr := by
  have key := resultant_eq_prod_eval f f.derivative (f.natDegree - 1)
    (natDegree_derivative_le f) hs
  rwa [hf.resultant_deriv, hf.leadingCoeff, one_pow, one_mul, eq_comm] at key

/-- The root-product formula over an integral domain, where the resultant of `f` and its
derivative may be evaluated over the roots of `f`. -/
private theorem discr_prod_X_sub_C_of_isDomain [IsDomain R] {n : ℕ} (r : Fin n → R) :
    (∏ i, (X - C (r i))).discr = ∏ i, ∏ j ∈ Ioi i, (r i - r j) ^ 2 := by
  classical
  set f : R[X] := ∏ i, (X - C (r i)) with hfdef
  have hmon : f.Monic := monic_prod_X_sub_C r univ
  have hdeg : f.natDegree = n := by simp [hfdef]
  have hsplits : f.Splits := Splits.prod fun i _ ↦ Splits.X_sub_C (r i)
  -- Rewrite `f` as a product over the multiset of roots, the shape Mathlib's root lemmas take.
  have hfms : f = (Multiset.map (fun a ↦ X - C a) (univ.val.map r)).prod := by
    rw [hfdef, Finset.prod_eq_multiset_prod, Multiset.map_map]
    rfl
  have hroots : f.roots = univ.val.map r := by
    rw [hfms, roots_multiset_prod_X_sub_C]
  -- The derivative of `f` at the root `r i` is the product of the other root differences; this
  -- is `Polynomial.eval_multiset_prod_X_sub_C_derivative`, after erasing the index `i` rather
  -- than one occurrence of the value `r i`.
  have hderiv : ∀ i, eval (r i) f.derivative = ∏ j ∈ univ.erase i, (r i - r j) := by
    intro i
    have hmem : r i ∈ univ.val.map r :=
      Multiset.mem_map_of_mem r (Finset.mem_val.mpr (mem_univ i))
    have herase : (univ.val.map r).erase (r i) = (univ.erase i).val.map r := by
      rw [Finset.erase_val]
      conv_lhs => rw [← Multiset.cons_erase (Finset.mem_val.mpr (mem_univ i))]
      rw [Multiset.map_cons, Multiset.erase_cons_head]
    rw [hfms, eval_multiset_prod_X_sub_C_derivative hmem, herase, Finset.prod_eq_multiset_prod,
      Multiset.map_map]
    rfl
  -- Evaluate the derivative of `f` over the roots of `f`.
  have key := hmon.prod_roots_eval_derivative hsplits
  rw [hroots, Multiset.map_map, ← Finset.prod_eq_multiset_prod, eq_comm] at key
  simp only [Function.comp_apply, hderiv, ← Finset.compl_singleton] at key
  -- Fold the off-diagonal product into a product over unordered pairs.
  rw [← Finset.prod_prod_Ioi_mul_eq_prod_prod_off_diag fun a b ↦ r b - r a] at key
  have hsign : ∀ i : Fin n, ∀ j ∈ Ioi i, (r i - r j) * (r j - r i) = -1 * (r i - r j) ^ 2 :=
    fun i j _ ↦ by ring
  rw [Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl (hsign i), hdeg] at key
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum] at key
  have hcard : ∑ i : Fin n, #(Ioi i) = n * (n - 1) / 2 := by
    simp only [Fin.card_Ioi, Fin.sum_univ_eq_sum_range fun i ↦ n - 1 - i]
    rw [Finset.sum_range_reflect (fun i ↦ i) n, Finset.sum_range_id]
  rw [hcard] at key
  exact ((isUnit_one.neg.pow (n * (n - 1) / 2)).mul_right_injective key)

/-- **The root-product formula for the discriminant.** The discriminant of a product of linear
factors is the square of the Vandermonde-like product of the differences of the roots. This is a
universal polynomial identity, so it holds over any commutative ring, with the roots repeated
according to multiplicity. -/
theorem _root_.Polynomial.discr_prod_X_sub_C {n : ℕ} (r : Fin n → R) :
    (∏ i, (X - C (r i))).discr = ∏ i, ∏ j ∈ Ioi i, (r i - r j) ^ 2 := by
  set φ : MvPolynomial (Fin n) ℤ →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) r with hφ
  have hmon : (∏ i, (X - C (MvPolynomial.X i : MvPolynomial (Fin n) ℤ))).Monic :=
    monic_prod_X_sub_C _ _
  have hmap : (∏ i, (X - C (MvPolynomial.X i : MvPolynomial (Fin n) ℤ))).map φ =
      ∏ i, (X - C (r i)) := by
    simp [Polynomial.map_prod, hφ]
  have key := hmon.discr_map φ
  rw [hmap] at key
  rw [key, discr_prod_X_sub_C_of_isDomain]
  simp only [map_prod, map_pow, map_sub, hφ, MvPolynomial.eval₂Hom_X']

/-- The root-product formula, in the form `discr f = δ ^ 2` for the product `δ` of the differences
of the roots taken over pairs `i < j`. This is the form the discriminant test for containment in
the alternating group reads: a permutation of the roots multiplies `δ` by its sign. -/
theorem _root_.Polynomial.discr_prod_X_sub_C_eq_sq {n : ℕ} (r : Fin n → R) :
    (∏ i, (X - C (r i))).discr = (∏ i, ∏ j ∈ Ioi i, (r i - r j)) ^ 2 := by
  rw [Polynomial.discr_prod_X_sub_C, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_pow _ 2 _

/-- The root-product formula for a monic polynomial that splits after base change, written against
a numbering `r : Fin n → L` of the root multiset with arbitrary cardinality `n`. The complete
numbering, by `Fin f.natDegree`, is `Polynomial.Monic.discr_eq_prod_roots_sub_sq`. -/
private theorem _root_.Polynomial.Monic.discr_eq_prod_roots_sub_sq_of_splits {L : Type*}
    [CommRing L] [IsDomain L] [Algebra R L] {f : R[X]} (hf : f.Monic)
    (hs : (f.map (algebraMap R L)).Splits) {n : ℕ} {r : Fin n → L}
    (hr : (f.map (algebraMap R L)).roots = univ.val.map r) :
    algebraMap R L f.discr = ∏ i, ∏ j ∈ Ioi i, (r i - r j) ^ 2 := by
  have hfeq : f.map (algebraMap R L) = ∏ i, (X - C (r i)) := by
    rw [hs.eq_prod_roots_of_monic (hf.map _), hr, Finset.prod_eq_multiset_prod, Multiset.map_map]
    rfl
  rw [← hf.discr_map, hfeq, Polynomial.discr_prod_X_sub_C]

/-- **The root-product formula for a monic polynomial.** Number the roots of a monic `f` over an
extension `L`, with multiplicity, as `r : Fin f.natDegree → L`. Then the discriminant of `f` is
the square of the Vandermonde-like product of the differences of the roots. Numbering the whole
root multiset by `Fin f.natDegree` already says that `f` splits over `L`, so no splitting
hypothesis appears. -/
theorem _root_.Polynomial.Monic.discr_eq_prod_roots_sub_sq {L : Type*} [CommRing L] [IsDomain L]
    [Algebra R L] {f : R[X]} (hf : f.Monic) {r : Fin f.natDegree → L}
    (hr : (f.map (algebraMap R L)).roots = univ.val.map r) :
    algebraMap R L f.discr = ∏ i, ∏ j ∈ Ioi i, (r i - r j) ^ 2 := by
  have hcard : (f.map (algebraMap R L)).roots.card = (f.map (algebraMap R L)).natDegree := by
    rw [hr, hf.natDegree_map]
    simp
  exact hf.discr_eq_prod_roots_sub_sq_of_splits (splits_iff_card_roots.mpr hcard) hr

section Numbering

variable {F : Type*} [CommRing F] {E : Type*} [CommRing E] [IsDomain E] [Algebra F E] {f : F[X]}

/-- A numbering of the root set of a separable polynomial enumerates the whole root multiset:
separability makes the roots simple, so the multiset is the image of the numbering. -/
theorem _root_.Polynomial.Separable.roots_map_eq_map_numbering (hsep : f.Separable)
    (e : Fin f.natDegree ≃ f.rootSet E) :
    (f.map (algebraMap F E)).roots = Multiset.map (fun i ↦ ((e i : E))) univ.val := by
  have hmem : ∀ {a : E}, a ∈ (f.map (algebraMap F E)).roots ↔ a ∈ f.rootSet E := fun {_} ↦
    Polynomial.mem_aroots'.trans Polynomial.mem_rootSet'.symm
  refine (Multiset.Nodup.ext (nodup_roots hsep.map) ?_).mpr ?_
  · exact univ.nodup.map fun i j h ↦ e.injective (Subtype.ext h)
  · intro a
    simp only [Multiset.mem_map, Finset.mem_val, mem_univ, true_and]
    exact ⟨fun ha ↦ ⟨e.symm ⟨a, hmem.mp ha⟩, by simp⟩, fun ⟨i, hi⟩ ↦ hi ▸ hmem.mpr (e i).2⟩

end Numbering

/-! ### The square root of the discriminant -/

section DiscrSqrt

section Domain

variable {F : Type*} [CommRing F] {E : Type*} [CommRing E] [IsDomain E] [Algebra F E] {f : F[X]}

/-- The product `∏_{i < j} (rᵢ - rⱼ)` of the differences of the roots of `f` in `E`, taken along a
numbering `e` of the root set.

For monic separable `f` this is a square root of the discriminant, by
`Polynomial.Monic.discrSqrt_sq`. It is only *a* square root: `ChowlaAndTwinPrimeOverFqT.discrSqrt_trans` shows that
changing the numbering by an odd permutation changes the sign. The root set carries no order, so
the numbering is an explicit argument and is never fixed globally. -/
def discrSqrt (e : Fin f.natDegree ≃ f.rootSet E) : E :=
  ∏ i, ∏ j ∈ Ioi i, ((e i : E) - (e j : E))

/-- The unfolding equation for the square root of the discriminant. -/
theorem discrSqrt_def (e : Fin f.natDegree ≃ f.rootSet E) :
    discrSqrt e = ∏ i, ∏ j ∈ Ioi i, ((e i : E) - (e j : E)) := (rfl)

/-- The defining property: the square of the product of the root differences is the discriminant.
-/
@[simp]
theorem _root_.Polynomial.Monic.discrSqrt_sq (hf : f.Monic) (hsep : f.Separable)
    (e : Fin f.natDegree ≃ f.rootSet E) :
    discrSqrt e ^ 2 = algebraMap F E f.discr := by
  rw [hf.discr_eq_prod_roots_sub_sq (hsep.roots_map_eq_map_numbering e), discrSqrt_def,
    ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun i _ ↦ (Finset.prod_pow _ _ _).symm

/-- Renumbering the roots by a permutation `π` multiplies the product of the root differences by
the sign of `π`. This is the alternating behaviour that makes the discriminant test work. -/
@[simp]
theorem discrSqrt_trans (e : Fin f.natDegree ≃ f.rootSet E) (π : Equiv.Perm (Fin f.natDegree)) :
    discrSqrt (π.trans e) = Equiv.Perm.sign π • discrSqrt e := by
  have h := π.prod_Ioi_comp_eq_sign_mul_prod
    (f := fun i j ↦ ((e i : E) - (e j : E))) fun i j ↦ (neg_sub _ _).symm
  simp only [discrSqrt_def, Equiv.trans_apply, h, Units.smul_def, zsmul_eq_mul]

end Domain

end DiscrSqrt

/-- The product of the differences of a numbering of distinct roots is nonzero. -/
theorem discrSqrt_ne_zero {F E : Type*} [CommRing F] [CommRing E] [IsDomain E]
    [Algebra F E] {f : F[X]} (e : Fin f.natDegree ≃ f.rootSet E) :
    discrSqrt e ≠ 0 := by
  rw [discrSqrt_def]
  refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
  rw [sub_ne_zero]
  intro hij
  have : e i = e j := Subtype.ext hij
  exact (Finset.mem_Ioi.mp hj).ne (e.injective this)

section Galois

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {f : F[X]}
variable [Fact ((f.map (algebraMap F E)).Splits)]

open scoped Classical in
/-- **The transformation law for the square root of the discriminant.** An automorphism `ϕ` of a
splitting extension `E` over `F` multiplies the product of the root differences by the sign of the
permutation that `ϕ` induces on the roots of `f`. -/
@[simp]
theorem _root_.AlgEquiv.map_discrSqrt (ϕ : E ≃ₐ[F] E) (e : Fin f.natDegree ≃ f.rootSet E) :
    ϕ (discrSqrt e) =
      Equiv.Perm.sign (Gal.galActionHom f E (Gal.restrict f E ϕ)) • discrSqrt e := by
  -- Transport the induced permutation of the root set to a permutation of `Fin f.natDegree`
  -- along the numbering; the sign is unchanged, and `ChowlaAndTwinPrimeOverFqT.discrSqrt_trans` applies.
  obtain ⟨ρ, hcongr⟩ : ∃ ρ : Equiv.Perm (Fin f.natDegree),
      e.permCongr ρ = Gal.galActionHom f E (Gal.restrict f E ϕ) :=
    ⟨e.permCongr.symm _, Equiv.apply_symm_apply _ _⟩
  have key : ∀ i, ϕ ((e i : E)) = ((e (ρ i) : E)) := fun i ↦ by
    have h : Gal.galActionHom f E (Gal.restrict f E ϕ) (e i) = e (ρ i) := by
      rw [← hcongr]; simp
    rw [← Gal.restrict_smul ϕ (e i)]
    exact congrArg Subtype.val h
  have himage : ϕ (discrSqrt e)
      = ∏ i, ∏ j ∈ Finset.Ioi i, ((e (ρ i) : E) - (e (ρ j) : E)) := by
    simp only [discrSqrt_def, map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact Finset.prod_congr rfl fun j _ ↦ by rw [map_sub, key, key]
  have hrenumber : discrSqrt (ρ.trans e)
      = ∏ i, ∏ j ∈ Finset.Ioi i, ((e (ρ i) : E) - (e (ρ j) : E)) := by
    simp only [discrSqrt_def, Equiv.trans_apply]
  rw [himage, ← hrenumber, discrSqrt_trans, ← Equiv.Perm.sign_permCongr e ρ, hcongr]

end Galois

end ChowlaAndTwinPrimeOverFqT
