module

public import Mathlib.Algebra.Algebra.IsSimpleRing
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Localization.InvSubmonoid
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.AbhyankarProof.GeometricInj

set_option maxSynthPendingDepth 3

/-!
# Spreading out: homomorphisms to finite Galois extensions

Level 1 of the specialisation ("spreading out") argument in the conic rationality proof. A
finitely generated algebra `B` over a field `k` with `D ≠ 0` admits a `k`-algebra map to a finite
field extension not killing `D`; in characteristic zero this can be taken to a finite Galois
extension `k'`.

## Main results
* `KLOS.Conic.exists_field_quot_aux0` : a finite-type nontrivial `k`-algebra maps to a finite field extension
  sending units to nonzero elements.
* `KLOS.Conic.exists_field_quot_aux` : the same for `B ⊆ E` finitely generated with `D ≠ 0 ↦ φ D ≠ 0`.
* `KLOS.Conic.exists_hom_to_finite_galois_proof` : characteristic zero gives a finite Galois target.
-/

@[expose] public noncomputable section

universe u v w

namespace KLOS.Conic

theorem exists_field_quot_aux0 {k : Type u} [Field k] {R : Type w} [CommRing R] [Algebra k R]
    [Algebra.FiniteType k R] [Nontrivial R] :
    ∃ (Q : Type w) (_ : Field Q) (_ : Algebra k Q) (_ : Module.Finite k Q) (ψ : R →ₐ[k] Q),
      ∀ x : R, IsUnit x → ψ x ≠ 0 := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  letI : Field (R ⧸ m) := Ideal.Quotient.field m
  haveI : Module.Finite k (R ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (R ⧸ m)
  refine ⟨R ⧸ m, inferInstance, inferInstance, inferInstance, Ideal.Quotient.mkₐ k m, ?_⟩
  intro x hx
  exact (hx.map (Ideal.Quotient.mk m)).ne_zero

theorem exists_field_quot_aux {k : Type u} [Field k] {E : Type w} [Field E]
    [Algebra k E] (B : Subalgebra k E) (hB : B.FG) (D : B) (hD : D ≠ 0) :
    ∃ (Q : Type w) (_ : Field Q) (_ : Algebra k Q) (_ : Module.Finite k Q) (φ : B →ₐ[k] Q),
      φ D ≠ 0 := by
  classical
  haveI : Algebra.FiniteType k B := Subalgebra.fg_iff_finiteType _ |>.mp hB
  let BD := Localization.Away D
  haveI : Algebra.FiniteType k BD := by
    haveI : Algebra.FiniteType B BD := IsLocalization.finiteType_of_monoid_fg (Submonoid.powers D) BD
    exact Algebra.FiniteType.trans (S := B) inferInstance inferInstance
  haveI : Nontrivial BD := (IsLocalization.injective BD (M := Submonoid.powers D) (powers_le_nonZeroDivisors_of_noZeroDivisors hD)).nontrivial
  obtain ⟨Q, _, _, _, ψ, hψ⟩ := exists_field_quot_aux0 (k := k) (R := BD)
  refine ⟨Q, inferInstance, inferInstance, inferInstance, ψ.comp (IsScalarTower.toAlgHom k B BD), ?_⟩
  exact hψ _ (IsLocalization.Away.algebraMap_isUnit D)

theorem exists_hom_to_finite_galois_proof {k : Type u} [Field k] [CharZero k] {E : Type w} [Field E]
    [Algebra k E] (B : Subalgebra k E) (hB : B.FG) (D : B) (hD : D ≠ 0) :
    ∃ (k' : Type u) (_ : Field k') (_ : Algebra k k') (_ : FiniteDimensional k k')
      (_ : IsGalois k k') (ρ : B →ₐ[k] k'), ρ D ≠ 0 := by
  obtain ⟨Q, _, _, _, φ, hφ⟩ := exists_field_quot_aux B hB D hD
  haveI : Algebra.IsAlgebraic k Q := Algebra.IsAlgebraic.of_finite k Q
  let f : Q →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
  let K0 : IntermediateField k (AlgebraicClosure k) := f.fieldRange
  haveI : FiniteDimensional k K0 :=
    Module.Finite.equiv (AlgEquiv.ofInjectiveField f).toLinearEquiv
  let k' := IntermediateField.normalClosure k K0 (AlgebraicClosure k)
  let g : B →ₐ[k] AlgebraicClosure k := f.comp φ
  have hg : ∀ b, g b ∈ k' := fun b =>
    IntermediateField.le_normalClosure K0 ⟨φ b, rfl⟩
  refine ⟨k', inferInstance, inferInstance, inferInstance, inferInstance,
    g.codRestrict k'.toSubalgebra hg, ?_⟩
  intro h
  have h2 : g D = 0 := congrArg Subtype.val h
  have h3 : φ D = 0 := by
    apply f.injective
    simpa [g] using h2
  exact hφ h3

end KLOS.Conic

end
