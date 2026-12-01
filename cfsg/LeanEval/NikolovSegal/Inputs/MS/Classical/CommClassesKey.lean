module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-!
# Conjugating field subalgebras of endomorphism algebras

If `D ≤ End_K T` and `D' ≤ End_K T'` are subalgebras that are finite fields of the same degree over
the finite field `K`, and `dim T = dim T'`, then `T ≃ T'` can be chosen conjugating `D` onto `D'`.
-/

@[expose] public section

namespace NikolovSegal.MS.PSL.CommClasses

open Module

/-- Two finite fields that are finite-dimensional `K`-algebras of the same dimension over a finite
field `K` are `K`-isomorphic. -/
theorem nonempty_algEquiv_of_finrank_eq (K : Type) [Field K] [Finite K] (D D' : Type)
    [Field D] [Field D'] [Algebra K D] [Algebra K D'] [Module.Finite K D] [Module.Finite K D']
    (h : finrank K D = finrank K D') : Nonempty (D ≃ₐ[K] D') := by
  classical
  haveI := Fintype.ofFinite K
  haveI : Finite D := Module.finite_of_finite K
  haveI : Finite D' := Module.finite_of_finite K
  haveI := Fintype.ofFinite D
  haveI := Fintype.ofFinite D'
  have h1 : Fintype.card D = Fintype.card K ^ finrank K D := by
    rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, Module.natCard_eq_pow_finrank (K := K)]
  have h2 : Fintype.card D' = Fintype.card K ^ finrank K D' := by
    rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, Module.natCard_eq_pow_finrank (K := K)]
  have hc : Fintype.card D = Fintype.card D' := by rw [h1, h2, h]
  haveI : Polynomial.IsSplittingField K D (Polynomial.X ^ Fintype.card D - Polynomial.X) :=
    FiniteField.isSplittingField_sub D K
  haveI : Polynomial.IsSplittingField K D' (Polynomial.X ^ Fintype.card D - Polynomial.X) := by
    rw [hc]; exact FiniteField.isSplittingField_sub D' K
  exact ⟨(Polynomial.IsSplittingField.algEquiv D
    (Polynomial.X ^ Fintype.card D - Polynomial.X : Polynomial K)).trans
    (Polynomial.IsSplittingField.algEquiv D'
      (Polynomial.X ^ Fintype.card D - Polynomial.X : Polynomial K)).symm⟩


/-- **Key lemma.**  Let `D ≤ End_K T`, `D' ≤ End_K T'` be subalgebras which are fields, of equal
finite dimension over the finite field `K`, with `dim T = dim T'`.  Then there is a `K`-linear
isomorphism `ψ : T ≃ T'` conjugating `D` onto `D'`. -/
theorem exists_conj_field_subalgebra (K : Type) [Field K] [Finite K] (T T' : Type)
    [AddCommGroup T] [Module K T] [Module.Finite K T]
    [AddCommGroup T'] [Module K T'] [Module.Finite K T']
    (D : Subalgebra K (Module.End K T)) (D' : Subalgebra K (Module.End K T'))
    (hD : IsField D) (hD' : IsField D') (hdim : finrank K D = finrank K D')
    (hT : finrank K T = finrank K T') :
    ∃ ψ : T ≃ₗ[K] T', ∀ h : Module.End K T, h ∈ D ↔ ψ.conj h ∈ D' := by
  classical
  letI : Field D := hD.toField
  letI : Field D' := hD'.toField
  haveI : Module.Finite K D := Module.Finite.of_injective
    (Subalgebra.val D).toLinearMap Subtype.val_injective
  haveI : Module.Finite K D' := Module.Finite.of_injective
    (Subalgebra.val D').toLinearMap Subtype.val_injective
  obtain ⟨σ⟩ := nonempty_algEquiv_of_finrank_eq K D D' hdim
  haveI : IsScalarTower K D T := inferInstance
  haveI : Module.Finite D T := Module.Finite.of_restrictScalars_finite K D T
  haveI : Module.Finite D' T' := Module.Finite.of_restrictScalars_finite K D' T'
  have h1 := Module.finrank_mul_finrank K D T
  have h2 := Module.finrank_mul_finrank K D' T'
  have hpos : 0 < finrank K D' := Module.finrank_pos
  have hr : finrank D T = finrank D' T' := by
    rw [← hdim, ← hT] at h2
    exact Nat.eq_of_mul_eq_mul_left (hdim ▸ hpos) (h1.trans h2.symm)
  let b := Module.finBasis D T
  let b' := Module.finBasis D' T'
  let e1 : T ≃ₗ[K] (Fin (finrank D T) → D) := (b.equivFun).restrictScalars K
  let e2 : T' ≃ₗ[K] (Fin (finrank D' T') → D') := (b'.equivFun).restrictScalars K
  let e3 : (Fin (finrank D T) → D) ≃ₗ[K] (Fin (finrank D' T') → D') :=
    (LinearEquiv.piCongrRight fun _ => σ.toLinearEquiv).trans
      (LinearEquiv.funCongrLeft K D' (finCongr hr).symm)
  let ψ : T ≃ₗ[K] T' := e1.trans (e3.trans e2.symm)
  have hψ : ∀ (δ : D) (t : T), ψ (δ • t) = σ δ • ψ t := by
    intro δ t
    have a1 : e1 (δ • t) = δ • e1 t := by
      ext i; simp [e1, b]
    have a2 : e3 (δ • e1 t) = σ δ • e3 (e1 t) := by
      ext i; simp [e3]
    have a3 : e2.symm (σ δ • e3 (e1 t)) = σ δ • e2.symm (e3 (e1 t)) := by
      simp [e2, b']
    simp only [ψ, LinearEquiv.trans_apply]
    rw [a1, a2, a3]
  have hconj : ∀ δ : D, ψ.conj (δ : Module.End K T) = ((σ δ : D') : Module.End K T') := by
    intro δ
    ext t'
    rw [LinearEquiv.conj_apply_apply]
    have := hψ δ (ψ.symm t')
    simp only [LinearEquiv.apply_symm_apply] at this
    exact this
  refine ⟨ψ, fun h => ⟨fun hh => ?_, fun hh => ?_⟩⟩
  · rw [← show ((⟨h, hh⟩ : D) : Module.End K T) = h from rfl, hconj]
    exact (σ _).2
  · obtain ⟨δ, hδ⟩ := σ.surjective ⟨_, hh⟩
    have := hconj δ
    rw [hδ] at this
    have h2 : ψ.conj (δ : Module.End K T) = ψ.conj h := this
    have := ψ.conj.injective h2
    rw [← this]; exact δ.2

end NikolovSegal.MS.PSL.CommClasses
