module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.FiniteCharacterExponents
public import LeanEval.Chowla.ChowlaDraft.NormCharacterOrder
public import LeanEval.Chowla.ChowlaDraft.SquarefreeCharacterExponent
public import LeanEval.Chowla.ChowlaDraft.SquarefreeNormProductCharacter
public import LeanEval.Chowla.ChowlaDraft.SquarefreeTensorNormSurjective

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-!
# Realization of squarefree norm characters

For a monic squarefree modulus, the norm character on a split product has the original order, and a common exact-order field character with jointly primitive bounded exponents realizes all root data.
-/

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial
open scoped TensorProduct BigOperators
noncomputable section

variable (F E : Type*) [Field F] [Field E] [Algebra F E] [Finite F] [Finite E]

/-- The actual squarefree norm character on a split product has precisely the original order. -/
theorem exists_squarefree_norm_product_character_order (P : F[X]) (hP : P.Monic)
    (hsq : Squarefree P) (hsplit : (P.map (algebraMap F E)).Splits)
    (χ : MulChar (AdjoinRoot P) ℂ) :
    ∃ α : Fin P.natDegree → E, Function.Injective α ∧
      P.map (algebraMap F E) = ∏ i, (X - C (α i)) ∧
      ∃ η : MulChar (Fin P.natDegree → E) ℂ,
        orderOf η = orderOf χ ∧
        (∀ x : E, χ (AdjoinRoot.mk P (normLinearPolynomial F E x)) =
          η (fun i => α i - x)) ∧
        (∀ x : E, χ (AdjoinRoot.mk P (normLinearPolynomial F E x)) ≠ 0 ↔
          ∀ i, x ≠ α i) := by
  obtain ⟨α, hα, hfact, e, heroot, heconst⟩ := exists_split_adjoinRoot_tensor F E P hP
    (PerfectField.separable_iff_squarefree.mpr hsq) hsplit
  let A := AdjoinRoot P
  let B := A ⊗[F] E
  let c := Algebra.TensorProduct.comm F A E
  let e' : B ≃* (Fin P.natDegree → E) := c.toMulEquiv.trans e.toMulEquiv
  let ν := mulCharNormPullback A B χ
  let η := mulCharDomainEquiv e' ν
  have horder : orderOf η = orderOf χ := by
    change orderOf (mulCharDomainEquiv e' ν) = _
    rw [MulEquiv.orderOf_eq]
    exact orderOf_mulCharNormPullback A B (squarefree_tensor_unitsMap_norm_surjective F E P hP hsq) χ
  have hrep (x : E) : χ (AdjoinRoot.mk P (normLinearPolynomial F E x)) =
      η (fun i => α i - x) := by
    let y : B := algebraMap A B (AdjoinRoot.root P) - 1 ⊗ₜ[F] x
    have he : e' y = fun i => α i - x := by
      change e (c y) = _
      dsimp only [y]
      rw [map_sub, map_sub]
      change e (1 ⊗ₜ[F] AdjoinRoot.root P) - e (x ⊗ₜ[F] (1 : A)) = _
      rw [heroot, heconst]
      rfl
    rw [normLinearPolynomial_mk_tensor F E]
    change ν y = η (fun i => α i - x)
    rw [← he]
    exact (mulCharDomainEquiv_apply_image e' ν y).symm
  refine ⟨α, hα, hfact, η, horder, hrep, ?_⟩
  intro x
  rw [hrep]
  exact mulChar_linear_coordinates_ne_zero_iff E α η x

/-- Actual norm-character realization with a common exact-order field character and jointly
primitive bounded exponents. All roots, including inactive factors, remain excluded. -/
theorem exists_squarefree_norm_character_realization (P : F[X]) (hP : P.Monic)
    (hsq : Squarefree P) (hsplit : (P.map (algebraMap F E)).Splits)
    (χ : MulChar (AdjoinRoot P) ℂ) (hχ : χ ≠ 1)
    (hcard : orderOf χ ∣ Nat.card E - 1) :
    1 < orderOf χ ∧
    ∃ α : Fin P.natDegree → E, Function.Injective α ∧
      P.map (algebraMap F E) = ∏ i, (X - C (α i)) ∧
      ∃ θ : MulChar E ℂ, ∃ e : Fin P.natDegree → ℕ,
        orderOf θ = orderOf χ ∧ (∀ i, e i < orderOf χ) ∧
        (∀ d : ℕ, 0 < d → (∀ i, orderOf χ ∣ d * e i) → orderOf χ ∣ d) ∧
        (∑ i, e i) ≤ orderOf χ * P.natDegree ∧
        (∀ x : E, (∀ i, x ≠ α i) →
          χ (AdjoinRoot.mk P (normLinearPolynomial F E x)) =
            θ (∏ i, (α i - x) ^ e i)) ∧
        (∀ x : E, χ (AdjoinRoot.mk P (normLinearPolynomial F E x)) ≠ 0 ↔
          ∀ i, x ≠ α i) := by
  classical
  let := Fintype.ofFinite E
  have hm := polynomial_mulChar_orderOf_pos hP χ
  refine ⟨by have hn : orderOf χ ≠ 1 := mt orderOf_eq_one_iff.mp hχ; omega, ?_⟩
  obtain ⟨α, hα, hfact, η, hηorder, hrep, hsupport⟩ :=
    exists_squarefree_norm_product_character_order F E P hP hsq hsplit χ
  obtain ⟨θ, e, hθ, he, hpow, hprim, hsum⟩ :=
    finiteField_product_character_exponents E (Fin P.natDegree) η hm hηorder
      (by simpa only [Nat.card_eq_fintype_card] using hcard)
  refine ⟨α, hα, hfact, θ, e, hθ, he, hprim, ?_, ?_, hsupport⟩
  · simpa only [Fintype.card_fin] using hsum
  · intro x hx
    rw [hrep]
    exact hpow _ (fun i => sub_ne_zero.mpr (hx i).symm)

end
end ChowlaAndTwinPrimeOverFqT
